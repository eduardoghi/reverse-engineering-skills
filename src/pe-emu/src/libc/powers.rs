//! Powers of ten with 80 bits of mantissa, rounded to nearest, for the conversions of the old CRT. A value is
//! `mantissa / 2^80 * 2^(exponent - 0x3FFE)`. Each table has the powers `k`, `8 * k` and `64 * k` for `k` from 1 to 7.

pub(super) const POSITIVE: [[(u128, i32); 7]; 3] = [
    [
        (0xa0000000000000000000, 0x4002), // 10^1
        (0xc8000000000000000000, 0x4005), // 10^2
        (0xfa000000000000000000, 0x4008), // 10^3
        (0x9c400000000000000000, 0x400c), // 10^4
        (0xc3500000000000000000, 0x400f), // 10^5
        (0xf4240000000000000000, 0x4012), // 10^6
        (0x98968000000000000000, 0x4016), // 10^7
    ],
    [
        (0xbebc2000000000000000, 0x4019), // 10^8
        (0x8e1bc9bf040000000000, 0x4034), // 10^16
        (0xd3c21bcecceda1000000, 0x404e), // 10^24
        (0x9dc5ada82b70b59df020, 0x4069), // 10^32
        (0xeb194f8e1ae525fd5dd0, 0x4083), // 10^40
        (0xaf298d050e4395d69671, 0x409e), // 10^48
        (0x82818f1281ed449fbff9, 0x40b9), // 10^56
    ],
    [
        (0xc2781f49ffcfa6d53cbf, 0x40d3), // 10^64
        (0x93ba47c980e98cdfc66f, 0x41a8), // 10^128
        (0xe070f78d3927556a85bc, 0x427c), // 10^192
        (0xaa7eebfb9df9de8dddbc, 0x4351), // 10^256
        (0x81842f29f2cce375e6a1, 0x4426), // 10^320
        (0xc4c5e310aef8aa171028, 0x44fa), // 10^384
        (0x957a4ae1ebf7f3d3a7eb, 0x45cf), // 10^448
    ],
];

pub(super) const NEGATIVE: [[(u128, i32); 7]; 3] = [
    [
        (0xcccccccccccccccccccd, 0x3ffb), // 10^-1
        (0xa3d70a3d70a3d70a3d71, 0x3ff8), // 10^-2
        (0x83126e978d4fdf3b645a, 0x3ff5), // 10^-3
        (0xd1b71758e219652bd3c3, 0x3ff1), // 10^-4
        (0xa7c5ac471b4784230fd0, 0x3fee), // 10^-5
        (0x8637bd05af6c69b5a640, 0x3feb), // 10^-6
        (0xd6bf94d5e57a42bc3d33, 0x3fe7), // 10^-7
    ],
    [
        (0xabcc77118461cefcfdc2, 0x3fe4), // 10^-8
        (0xe69594bec44de15b4c2f, 0x3fc9), // 10^-16
        (0x9abe14cd44753b52c492, 0x3faf), // 10^-24
        (0xcfb11ead453994ba67de, 0x3f94), // 10^-32
        (0x8b61313bbabce2c62324, 0x3f7a), // 10^-40
        (0xbb127c53b17ec1595561, 0x3f5f), // 10^-48
        (0xfb158592be068d2eeed7, 0x3f44), // 10^-56
    ],
    [
        (0xa87fea27a539e9a53f24, 0x3f2a), // 10^-64
        (0xddd0467c64bce4a0ac7d, 0x3e55), // 10^-128
        (0x91ff83775423cc067b63, 0x3d81), // 10^-192
        (0xc0314325637a1939fa91, 0x3cac), // 10^-256
        (0xfd00b897478238d08921, 0x3bd7), // 10^-320
        (0xa686e3e8b11b085788dc, 0x3b03), // 10^-384
        (0xdb377599b607424484c6, 0x3a2e), // 10^-448
    ],
];
