/* SPDX-License-Identifier: MIT
   Copyright (c) 2026 dIHlHIb
   Developed with AI assistance. */
/* Print cr_rootnf for lines "x n" in the order near, up, down, zero. */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "rootnf.h"

int main(void) {
    static const int mode[4] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    unsigned x;
    long long n;
    while (scanf("%x %lld", &x, &n) == 2) {
        uint32_t r[4];
        for (int i = 0; i < 4; i++) {
            float a, b;
            uint32_t u = x;
            memcpy(&a, &u, 4);
            fesetround(mode[i]);
            b = cr_rootnf(a, n);
            fesetround(FE_TONEAREST);
            memcpy(&r[i], &b, 4);
        }
        printf("%u %u %u %u\n", r[0], r[1], r[2], r[3]);
    }
    return 0;
}
