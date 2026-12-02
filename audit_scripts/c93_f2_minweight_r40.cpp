#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <array>
#include <algorithm>
#include <random>

struct Vec512 {
    uint64_t w[8] = {0,0,0,0,0,0,0,0};
    void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    void xor_with(const Vec512& o) { for (int i = 0; i < 8; ++i) w[i] ^= o.w[i]; }
    int lsb() const {
        for (int i = 0; i < 8; ++i) if (w[i]) return (i << 6) + __builtin_ctzll(w[i]);
        return -1;
    }
};

static inline uint32_t rotr(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
static inline uint32_t s0(uint32_t x) { return rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3); }
static inline uint32_t s1(uint32_t x) { return rotr(x, 17) ^ rotr(x, 19) ^ (x >> 10); }

Vec512 W_mat[40][32];
uint32_t basis_exp[512][40];

void init_matrices() {
    for (int r = 0; r < 16; ++r)
        for (int b = 0; b < 32; ++b) { W_mat[r][b] = Vec512(); W_mat[r][b].set(r * 32 + b); }
    for (int r = 16; r < 40; ++r) {
        for (int b = 0; b < 32; ++b) {
            Vec512 v;
            v.xor_with(W_mat[r - 2][(b + 17) & 31]);
            v.xor_with(W_mat[r - 2][(b + 19) & 31]);
            if (b + 10 < 32) v.xor_with(W_mat[r - 2][b + 10]);
            v.xor_with(W_mat[r - 7][b]);
            v.xor_with(W_mat[r - 15][(b + 7) & 31]);
            v.xor_with(W_mat[r - 15][(b + 18) & 31]);
            if (b + 3 < 32) v.xor_with(W_mat[r - 15][b + 3]);
            v.xor_with(W_mat[r - 16][b]);
            W_mat[r][b] = v;
        }
    }
    for (int j = 0; j < 512; ++j) {
        uint32_t W[40] = {0};
        W[j >> 5] = (1U << (j & 31));
        for (int r = 16; r < 40; ++r)
            W[r] = s1(W[r - 2]) ^ W[r - 7] ^ s0(W[r - 15]) ^ W[r - 16];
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
            if (has[p]) v.xor_with(piv[p]);
            else { piv[p] = v; has[p] = true; rank++; return true; }
        }
    }
    void add_word_zero(int r) { for (int b = 0; b < 32; ++b) insert(W_mat[r][b]); }
    std::vector<std::array<uint32_t, 40>> nullspace_schedules() const {
        Vec512 rref[512];
        for (int i = 0; i < 512; ++i) rref[i] = piv[i];
        for (int i = 511; i >= 0; --i) {
            if (!has[i]) continue;
            for (int j = i + 1; j < 512; ++j)
                if (has[j] && rref[i].get(j)) rref[i].xor_with(rref[j]);
        }
        std::vector<std::array<uint32_t, 40>> res;
        for (int f = 0; f < 512; ++f) {
            if (has[f]) continue;
            std::array<uint32_t, 40> sched{};
            for (int r = 0; r < 40; ++r) sched[r] = basis_exp[f][r];
            for (int p = 0; p < 512; ++p)
                if (has[p] && rref[p].get(f))
                    for (int r = 0; r < 40; ++r) sched[r] ^= basis_exp[p][r];
            res.push_back(sched);
        }
        return res;
    }
};

// 1280-bit codeword (40 * 32 bits = 20 uint64_t words)
struct CW {
    uint64_t w[20] = {0};
    bool get(int bit) const { return (w[bit >> 6] >> (bit & 63)) & 1ULL; }
    void xor_with(const CW& o) { for (int i = 0; i < 20; ++i) w[i] ^= o.w[i]; }
    int hw_all() const {
        int s = 0;
        for (int i = 0; i < 20; ++i) s += __builtin_popcountll(w[i]);
        return s;
    }
    int hw_r16() const {
        // r >= 16 corresponds to bits 512..1279 => words 8..19
        int s = 0;
        for (int i = 8; i < 20; ++i) s += __builtin_popcountll(w[i]);
        return s;
    }
    int active_words_r16() const {
        int cnt = 0;
        for (int r = 16; r < 40; ++r) {
            uint32_t val = (uint32_t)((w[r >> 1] >> ((r & 1) * 32)) & 0xFFFFFFFFULL);
            if (val) cnt++;
        }
        return cnt;
    }
    void print() const {
        printf("    total_hw=%d, r16_hw=%d, active_r16=%d\n    ", hw_all(), hw_r16(), active_words_r16());
        for (int r = 0; r < 40; ++r) {
            uint32_t val = (uint32_t)((w[r >> 1] >> ((r & 1) * 32)) & 0xFFFFFFFFULL);
            if (val) printf("W[%d]=%08x(w%d) ", r, val, __builtin_popcount(val));
        }
        printf("\n");
    }
};

CW to_cw(const std::array<uint32_t, 40>& a) {
    CW c;
    for (int r = 0; r < 40; ++r) c.w[r >> 1] |= ((uint64_t)a[r]) << ((r & 1) * 32);
    return c;
}

// Lee-Brickell ISD on generator matrix G (k x 1280) to find min hw_r16 (or hw_all)
CW isd_min_weight(const std::vector<CW>& G_in, bool by_r16, int iters, uint64_t seed) {
    int k = (int)G_in.size();
    std::mt19937_64 rng(seed);

    // Collect non-zero columns in target range
    std::vector<int> cols;
    int col_start = by_r16 ? 512 : 0;
    for (int c = col_start; c < 1280; ++c) {
        bool nz = false;
        for (int i = 0; i < k; ++i) if (G_in[i].get(c)) { nz = true; break; }
        if (nz) cols.push_back(c);
    }

    CW best = G_in[0];
    int best_score = by_r16 ? best.hw_r16() : best.hw_all();
    auto score = [&](const CW& x) { return by_r16 ? x.hw_r16() : x.hw_all(); };

    std::vector<CW> G = G_in;
    for (int it = 0; it < iters; ++it) {
        // Shuffle columns and put G into systematic form on first k independent columns
        std::shuffle(cols.begin(), cols.end(), rng);
        int row = 0;
        for (int col : cols) {
            int piv = -1;
            for (int r = row; r < k; ++r) {
                if (G[r].get(col)) { piv = r; break; }
            }
            if (piv < 0) continue;
            if (piv != row) std::swap(G[row], G[piv]);
            for (int r = 0; r < k; ++r) {
                if (r != row && G[r].get(col)) G[r].xor_with(G[row]);
            }
            row++;
            if (row == k) break;
        }
        // Check weight-1 and weight-2 combinations of rows (and weight-3 if k <= 32)
        for (int i = 0; i < k; ++i) {
            int s = score(G[i]);
            if (s > 0 && s < best_score) { best_score = s; best = G[i]; }
        }
        for (int i = 0; i < k; ++i) {
            for (int j = i + 1; j < k; ++j) {
                CW tmp = G[i];
                tmp.xor_with(G[j]);
                int s = score(tmp);
                if (s > 0 && s < best_score) { best_score = s; best = tmp; }
            }
        }
        if (k <= 32 && (it % 4 == 0)) {
            for (int i = 0; i < k; ++i) {
                for (int j = i + 1; j < k; ++j) {
                    CW tmp = G[i];
                    tmp.xor_with(G[j]);
                    for (int l = j + 1; l < k; ++l) {
                        CW tmp2 = tmp;
                        tmp2.xor_with(G[l]);
                        int s = score(tmp2);
                        if (s > 0 && s < best_score) { best_score = s; best = tmp2; }
                    }
                }
            }
        }
    }
    return best;
}

int main() {
    init_matrices();
    std::vector<std::pair<int,int>> targets = {
        {7, 32}, {7, 33}, {7, 34},
        {8, 33}, {8, 34}, {8, 35},
        {6, 31}, {6, 32},
        {9, 34}, {9, 35}
    };

    printf("=== ISD MINIMUM-WEIGHT SEARCH IN FULL R=40 NULLSPACES ===\n");
    for (auto [s, e] : targets) {
        Basis512 b;
        for (int r = 0; r < s; ++r) b.add_word_zero(r);
        for (int r = e; r < 40; ++r) b.add_word_zero(r);
        int nul = 512 - b.rank;
        auto ns = b.nullspace_schedules();
        std::vector<CW> G;
        for (auto& a : ns) G.push_back(to_cw(a));

        int iters = (nul <= 32) ? 2000 : 1500;
        CW best_r16 = isd_min_weight(G, true, iters, 1000 + s*100 + e);
        CW best_all = isd_min_weight(G, false, iters / 2, 2000 + s*100 + e);

        printf("\n(s=%d, e=%d) base_zeros=%d nullity=%d:\n", s, e, s + (40 - e), nul);
        printf("  Best r16_hw (from %d ISD iters):\n", iters);
        best_r16.print();
        if (best_all.hw_all() < best_r16.hw_all()) {
            printf("  Best total_hw (from %d ISD iters):\n", iters / 2);
            best_all.print();
        }
    }
    return 0;
}
