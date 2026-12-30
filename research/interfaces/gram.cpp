// Integer residual check for a triangular matrix proposed in walls.py.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using std::int32_t;
using std::int64_t;

[[gnu::noinline]] static int64_t dot(const int32_t* a, const int32_t* b, int len) {
    int64_t s=0;
    for (int k=0; k<len; ++k) s += int64_t(a[k])*b[k];
    return s;
}

int main() {
    int n;
    if (!(std::cin >> n) || n <= 0 || n > 6188 || std::cin.get() != '\n') return 1;
    std::vector<int32_t> B(n*n), G(n*n);
    for (auto *v : {&B, &G}) {
        if (!std::cin.read(reinterpret_cast<char*>(v->data()), n*n*sizeof(int32_t))) return 2;
    }
    for (int i=0; i<n; ++i) {
        int64_t r=0;
        for (int j=0; j<n; ++j) {
            int64_t v=G[i*n+j];
            if ((j>i && v) || std::abs(v) > 1000000000) return 3;
            if ((r += v*v) >= (int64_t(1)<<60)) return 4;
            if (B[i*n+j] != B[j*n+i] || std::abs(int64_t(B[i*n+j])) > 20000000) return 5;
        }
    }
    std::vector<int64_t> margin(n);
    for (int i=0; i<n; ++i) {
        // Cauchy bounds every partial dot product by 2^60 in absolute value.
        const auto *a=&G[i*n];
        for (int j=0; j<=i; ++j) {
            const auto *b=&G[j*n];
            const int64_t s=dot(a,b,j+1);
            const int64_t diff=30000000000LL*B[i*n+j]-s;
            if (std::abs(diff) >= (int64_t(1)<<49)) return 6;
            if (i == j) margin[i] += diff;
            else {
                margin[i] -= std::abs(diff);
                margin[j] -= std::abs(diff);
            }
        }
    }
    const auto minimum=*std::min_element(margin.begin(),margin.end());
    if (minimum <= 0) return 7;
    return 0;
}
