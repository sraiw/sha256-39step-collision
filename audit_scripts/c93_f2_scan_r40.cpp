#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <array>
#include <algorithm>
#include <set>
#include <map>

// 512-bit vector stored as 8 uint64_t words
struct Vec512 {
    uint64_t w[8] = {0,0,0,0,0,0,0,0};
    void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    void xor_with(const Vec512& o) {
        for (int i = 0; i < 8; ++i) w[i] ^= o.w[i];
    }
    bool is_zero() const {
        return (w[0]|w[1]|w[2]|w[3]|w[4]|w[5]|w[6]|w[7]) == 0;
    }
    int msb() const {
        for (int i = 7; i >= 0; --i) {
            if (w[i]) return (i << 6) + 63 - __builtin_clzll(w[i]);
        }
        return -1;
    }
    int lsb() const {
        for (int i = 0; i < 8; ++i) {
            if (w[i]) return (i << 6) + __builtin_ctzll(w[i]);
        }
        return -1;
    }
};

static inline uint32_t rotr(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
static inline uint32_t s0(uint32_t x) { return rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3); }
static inline uint32_t s1(uint32_t x) { return rotr(x, 17) ^ rotr(x, 19) ^ (x >> 10); }

// W_mat[r][b] = 512-bit row expressing bit b of W[r] in terms of W[0..15]
Vec512 W_mat[40][32];

// Also store forward expansion of each basis vector e_j (0..511) -> 40 uint32_t words
uint32_t basis_exp[512][40];

void init_matrices() {
    for (int r = 0; r < 16; ++r) {
        for (int b = 0; b < 32; ++b) {
            W_mat[r][b] = Vec512();
            W_mat[r][b].set(r * 32 + b);
        }
    }
    for (int r = 16; r < 40; ++r) {
        for (int b = 0; b < 32; ++b) {
            Vec512 v;
            // s1(W[r-2]): rotr 17, rotr 19, shr 10
            v.xor_with(W_mat[r - 2][(b + 17) & 31]);
            v.xor_with(W_mat[r - 2][(b + 19) & 31]);
            if (b + 10 < 32) v.xor_with(W_mat[r - 2][b + 10]);
            // W[r-7]
            v.xor_with(W_mat[r - 7][b]);
            // s0(W[r-15]): rotr 7, rotr 18, shr 3
            v.xor_with(W_mat[r - 15][(b + 7) & 31]);
            v.xor_with(W_mat[r - 15][(b + 18) & 31]);
            if (b + 3 < 32) v.xor_with(W_mat[r - 15][b + 3]);
            // W[r-16]
            v.xor_with(W_mat[r - 16][b]);
            W_mat[r][b] = v;
        }
    }
    for (int j = 0; j < 512; ++j) {
        uint32_t W[40] = {0};
        W[j >> 5] = (1U << (j & 31));
        for (int r = 16; r < 40; ++r) {
            W[r] = s1(W[r - 2]) ^ W[r - 7] ^ s0(W[r - 15]) ^ W[r - 16];
        }
        for (int r = 0; r < 40; ++r) basis_exp[j][r] = W[r];
    }
}

struct Basis512 {
    Vec512 piv[512];
    bool has[512] = {false};
    int rank = 0;

    bool insert(Vec512 v) {
        while (true) {
            int p = v.lsb();
            if (p < 0) return false;
            if (has[p]) {
                v.xor_with(piv[p]);
            } else {
                piv[p] = v;
                has[p] = true;
                rank++;
                return true;
            }
        }
    }

    void add_word_zero(int r) {
        for (int b = 0; b < 32; ++b) insert(W_mat[r][b]);
    }

    // Extract nullspace basis vectors (each is a 40-word schedule)
    std::vector<std::array<uint32_t, 40>> nullspace_schedules() const {
        // Reduced row echelon form
        Vec512 rref[512];
        for (int i = 0; i < 512; ++i) rref[i] = piv[i];
        for (int i = 511; i >= 0; --i) {
            if (!has[i]) continue;
            for (int j = i + 1; j < 512; ++j) {
                if (has[j] && rref[i].get(j)) {
                    rref[i].xor_with(rref[j]);
                }
            }
        }
        std::vector<std::array<uint32_t, 40>> res;
        for (int f = 0; f < 512; ++f) {
            if (has[f]) continue;
            // Free variable f = 1, all other free vars = 0
            std::array<uint32_t, 40> sched{};
            for (int r = 0; r < 40; ++r) sched[r] = basis_exp[f][r];
            for (int p = 0; p < 512; ++p) {
                if (has[p] && rref[p].get(f)) {
                    for (int r = 0; r < 40; ++r) sched[r] ^= basis_exp[p][r];
                }
            }
            res.push_back(sched);
        }
        return res;
    }
};

int popcnt32(uint32_t x) { return __builtin_popcount(x); }

struct CodewordStats {
    int total_hw;
    int r16_hw;
    int active_words;
    int active_r16;
    std::array<uint32_t, 40> sched;
};

CodewordStats eval_sched(const std::array<uint32_t, 40>& s) {
    CodewordStats st{0, 0, 0, 0, s};
    for (int r = 0; r < 40; ++r) {
        if (s[r]) {
            int pc = popcnt32(s[r]);
            st.total_hw += pc;
            st.active_words++;
            if (r >= 16) {
                st.r16_hw += pc;
                st.active_r16++;
            }
        }
    }
    return st;
}

void print_sched(const CodewordStats& st) {
    printf("    total_hw=%d, r16_hw=%d, active_words=%d (r>=16: %d)\n    words: ",
           st.total_hw, st.r16_hw, st.active_words, st.active_r16);
    for (int r = 0; r < 40; ++r) {
        if (st.sched[r]) {
            printf("W[%d]=%08x(w%d) ", r, st.sched[r], popcnt32(st.sched[r]));
        }
    }
    printf("\n");
}

// DFS to find maximum number of middle zero words in [s, e-1] keeping nullity >= 1
struct MaxZeroResult {
    int max_zeros = 0;
    std::vector<std::vector<int>> best_mid_zeros; // list of middle zero sets
    std::vector<std::pair<int, std::vector<int>>> all_high; // (total_zeros, mid_zeros)
};

void dfs_zeros(int idx, const std::vector<int>& cand, const Basis512& cur,
               std::vector<int>& chosen, int base_zeros, MaxZeroResult& res, int& nodes) {
    nodes++;
    int total_z = base_zeros + (int)chosen.size();
    if (total_z + ((int)cand.size() - idx) < res.max_zeros) return;

    if (total_z > res.max_zeros) {
        res.max_zeros = total_z;
        res.best_mid_zeros.clear();
        res.best_mid_zeros.push_back(chosen);
    } else if (total_z == res.max_zeros && res.best_mid_zeros.size() < 20) {
        res.best_mid_zeros.push_back(chosen);
    }

    if (idx == (int)cand.size()) return;
    if (nodes > 500000) return;

    // Try adding cand[idx] as zero
    Basis512 nxt = cur;
    nxt.add_word_zero(cand[idx]);
    if (nxt.rank < 512) {
        chosen.push_back(cand[idx]);
        dfs_zeros(idx + 1, cand, nxt, chosen, base_zeros, res, nodes);
        chosen.pop_back();
    }
    // Try skipping cand[idx]
    dfs_zeros(idx + 1, cand, cur, chosen, base_zeros, res, nodes);
}

CodewordStats find_min_weight_in_nullspace(const std::vector<std::array<uint32_t, 40>>& ns, bool by_r16) {
    int k = (int)ns.size();
    CodewordStats best;
    best.total_hw = 1e9;
    best.r16_hw = 1e9;
    if (k == 0) return best;

    if (k <= 20) {
        // Exact enumeration using Gray code
        std::array<uint32_t, 40> cur{};
        uint32_t total = (1U << k);
        for (uint32_t g = 1; g < total; ++g) {
            int bit = __builtin_ctz(g);
            for (int r = 0; r < 40; ++r) cur[r] ^= ns[bit][r];
            int r16_hw = 0, tot_hw = 0;
            for (int r = 0; r < 40; ++r) {
                if (cur[r]) {
                    int pc = popcnt32(cur[r]);
                    tot_hw += pc;
                    if (r >= 16) r16_hw += pc;
                }
            }
            bool better = by_r16 ? (r16_hw < best.r16_hw || (r16_hw == best.r16_hw && tot_hw < best.total_hw))
                                 : (tot_hw < best.total_hw || (tot_hw == best.total_hw && r16_hw < best.r16_hw));
            if (better) {
                best = eval_sched(cur);
            }
        }
    } else {
        // Check basis vectors and pairwise/triple XORs + greedy descent
        for (int i = 0; i < k; ++i) {
            auto st = eval_sched(ns[i]);
            bool better = by_r16 ? (st.r16_hw < best.r16_hw || (st.r16_hw == best.r16_hw && st.total_hw < best.total_hw))
                                 : (st.total_hw < best.total_hw || (st.total_hw == best.total_hw && st.r16_hw < best.r16_hw));
            if (better) best = st;
        }
        for (int i = 0; i < k; ++i) {
            for (int j = i + 1; j < k; ++j) {
                std::array<uint32_t, 40> cur{};
                for (int r = 0; r < 40; ++r) cur[r] = ns[i][r] ^ ns[j][r];
                auto st = eval_sched(cur);
                bool better = by_r16 ? (st.r16_hw < best.r16_hw || (st.r16_hw == best.r16_hw && st.total_hw < best.total_hw))
                                     : (st.total_hw < best.total_hw || (st.total_hw == best.total_hw && st.r16_hw < best.r16_hw));
                if (better) best = st;
            }
        }
        // Greedy 1-flip descent from each basis vector
        for (int start = 0; start < k; ++start) {
            auto cur = ns[start];
            auto cur_st = eval_sched(cur);
            bool improved = true;
            while (improved) {
                improved = false;
                for (int j = 0; j < k; ++j) {
                    std::array<uint32_t, 40> nxt{};
                    bool nz = false;
                    for (int r = 0; r < 40; ++r) {
                        nxt[r] = cur[r] ^ ns[j][r];
                        if (nxt[r]) nz = true;
                    }
                    if (!nz) continue;
                    auto st = eval_sched(nxt);
                    bool better = by_r16 ? (st.r16_hw < cur_st.r16_hw || (st.r16_hw == cur_st.r16_hw && st.total_hw < cur_st.total_hw))
                                         : (st.total_hw < cur_st.total_hw || (st.total_hw == cur_st.total_hw && st.r16_hw < cur_st.r16_hw));
                    if (better) {
                        cur = nxt;
                        cur_st = st;
                        improved = true;
                    }
                }
            }
            bool better = by_r16 ? (cur_st.r16_hw < best.r16_hw || (cur_st.r16_hw == best.r16_hw && cur_st.total_hw < best.total_hw))
                                 : (cur_st.total_hw < best.total_hw || (cur_st.total_hw == best.total_hw && cur_st.r16_hw < best.r16_hw));
            if (better) best = cur_st;
        }
    }
    return best;
}

int main() {
    init_matrices();

    // 0. Sanity checks
    {
        // Table 23 (R=39): active [8,9,10,11,12,16,17,24,26], rest of 0..38 are zero
        std::set<int> act = {8,9,10,11,12,16,17,24,26};
        Basis512 b;
        for (int r = 0; r < 39; ++r) {
            if (!act.count(r)) b.add_word_zero(r);
        }
        printf("=== SANITY CHECKS ===\n");
        printf("Table 23 (R=39, 30 zero words): rank=%d/512, nullity=%d\n", b.rank, 512 - b.rank);
        auto ns = b.nullspace_schedules();
        for (size_t i = 0; i < ns.size(); ++i) {
            auto st = eval_sched(ns[i]);
            printf("  Basis %zu (note W[39]=%08x):\n", i, ns[i][39]);
            print_sched(st);
        }

        Basis512 b40;
        for (int r = 0; r <= 6; ++r) b40.add_word_zero(r);
        for (int r = 26; r <= 39; ++r) b40.add_word_zero(r);
        printf("R=40 W[0..6]=0, W[26..39]=0 (21 zero words): rank=%d/512, nullity=%d\n\n", b40.rank, 512 - b40.rank);
    }

    // 1. Scan ALL (s, e) with s in 5..9 and e in 28..35
    printf("=== OBJECTIVE 1A: (s, e) SCAN FOR R=40 (W[0..s-1]=0, W[e..39]=0) ===\n");
    printf(" s |  e | zeros | rank/512 | nullity\n");
    printf("---+----+-------+----------+--------\n");
    struct SEPair { int s, e, zeros, nullity; };
    std::vector<SEPair> nonzero_pairs;
    for (int s = 5; s <= 9; ++s) {
        for (int e = 28; e <= 35; ++e) {
            Basis512 b;
            for (int r = 0; r < s; ++r) b.add_word_zero(r);
            for (int r = e; r < 40; ++r) b.add_word_zero(r);
            int nullity = 512 - b.rank;
            int zeros = s + (40 - e);
            printf(" %d | %2d |  %2d   | %3d/512  | %3d\n", s, e, zeros, b.rank, nullity);
            if (nullity > 0) nonzero_pairs.push_back({s, e, zeros, nullity});
        }
    }

    // 2. For key (s, e) pairs (especially s >= 7 and e <= 33, plus boundary cases), find max middle zeros & min-weight codewords
    printf("\n=== OBJECTIVE 1B: MAX MIDDLE ZEROS & MIN-WEIGHT CODEWORDS ===\n");
    for (auto& p : nonzero_pairs) {
        // Focus on s >= 7 and e <= 33, plus (s=6, e<=32) and (s=7..9, e=34)
        bool interesting = (p.s >= 7 && p.e <= 33) || (p.s == 6 && p.e <= 31) || (p.s == 5 && p.e <= 30) || (p.s >= 8 && p.e == 34);
        if (!interesting) continue;

        Basis512 b;
        for (int r = 0; r < p.s; ++r) b.add_word_zero(r);
        for (int r = p.e; r < 40; ++r) b.add_word_zero(r);
        printf("\n--- (s=%d, e=%d): base_zeros=%d, nullity=%d ---\n", p.s, p.e, p.zeros, p.nullity);

        // If nullity <= 20, directly find exact min-weight codeword in full nullspace first!
        if (p.nullity <= 20) {
            auto ns = b.nullspace_schedules();
            auto best_tot = find_min_weight_in_nullspace(ns, false);
            auto best_r16 = find_min_weight_in_nullspace(ns, true);
            printf("  [EXACT full nullspace] min total_hw=%d (r16_hw=%d):\n", best_tot.total_hw, best_tot.r16_hw);
            print_sched(best_tot);
            if (best_r16.r16_hw < best_tot.r16_hw) {
                printf("  [EXACT full nullspace] min r16_hw=%d (total_hw=%d):\n", best_r16.r16_hw, best_r16.total_hw);
                print_sched(best_r16);
            }
        }

        // Now find max additional middle zero words
        std::vector<int> cand;
        for (int r = p.s; r < p.e; ++r) cand.push_back(r);
        MaxZeroResult res;
        res.max_zeros = p.zeros;
        std::vector<int> chosen;
        int nodes = 0;
        dfs_zeros(0, cand, b, chosen, p.zeros, res, nodes);
        printf("  Max total zero words = %d (added %d middle zeros, active=%d, dfs_nodes=%d, found %zu patterns)\n",
               res.max_zeros, res.max_zeros - p.zeros, 40 - res.max_zeros, nodes, res.best_mid_zeros.size());

        // Inspect up to 5 best maximal-zero patterns
        int shown = 0;
        for (const auto& mz : res.best_mid_zeros) {
            Basis512 bm = b;
            for (int r : mz) bm.add_word_zero(r);
            int nul = 512 - bm.rank;
            auto ns = bm.nullspace_schedules();
            auto best_r16 = find_min_weight_in_nullspace(ns, true);
            printf("  Pattern #%d (nullity=%d) mid_zeros=[", ++shown, nul);
            for (size_t i = 0; i < mz.size(); ++i) printf("%s%d", i?",":"", mz[i]);
            printf("]:\n");
            print_sched(best_r16);
            if (shown >= 5) break;
        }
    }

    return 0;
}
