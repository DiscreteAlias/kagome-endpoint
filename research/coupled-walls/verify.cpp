// Strict diagonal dominance of the integer residual 12288 B - G G^T.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using std::int32_t;
using std::int64_t;

static int64_t dot(const int32_t* a, const int32_t* b, int len) {
    int64_t value = 0;
    for (int k=0; k<len; ++k) value += int64_t(a[k])*b[k];
    return value;
}

int main() {
    int n;
    if (!(std::cin >> n) || n < 1 || n > 2600 || std::cin.get() != '\n') return 1;
    std::vector<int64_t> B(n*n);
    std::vector<int32_t> G(n*n);
    if (!std::cin.read(reinterpret_cast<char*>(B.data()), n*n*sizeof(int64_t))) return 2;
    if (!std::cin.read(reinterpret_cast<char*>(G.data()), n*n*sizeof(int32_t))) return 3;
    for (int i=0; i<n; ++i) {
        int64_t norm = 0;
        for (int j=0; j<n; ++j) {
            int64_t g=G[i*n+j], b=B[i*n+j];
            if (j>i && g) return 4;
            if ((norm += g*g) >= (int64_t(1)<<61)) return 5;
            if (b != B[j*n+i] || b <= -(int64_t(1)<<47) || b >= (int64_t(1)<<47)) return 6;
        }
    }
    std::vector<int64_t> margins(n);
    for (int i=0; i<n; ++i) {
        for (int j=0; j<=i; ++j) {
            int64_t r = 12288*B[i*n+j] - dot(&G[i*n],&G[j*n],j+1);
            if (std::abs(r) >= (int64_t(1)<<49)) return 7;
            if (i==j) margins[i] += r;
            else {
                margins[i] -= std::abs(r);
                margins[j] -= std::abs(r);
            }
        }
    }
    return *std::min_element(margins.begin(),margins.end()) <= 0 ? 8 : 0;
}
