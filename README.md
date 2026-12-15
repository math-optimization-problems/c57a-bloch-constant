# A Lower Bound for Bloch's Constant (`C_{57a}`)

We prove in Lean 4 that the classical Bloch constant (`teorth/optimizationproblems` entry [`57a`](https://teorth.github.io/optimizationproblems/constants/57a.html)) satisfies

$$C_{57a} \ge \frac{452015}{1000000} = 0.452015 > \frac{\sqrt{3}}{4} + \frac{19}{1000}.$$

In [`lower-bound-lean/Solution.lean`](lower-bound-lean/Solution.lean), `C57a.c57a_bloch_lower_bound` proves that for every holomorphic function $F : \mathbb{D} \to \mathbb{C}$ with $F'(0) = 1$ and every $0 < R < 452015/1000000$, there exists an open set $U \subseteq \mathbb{D}$ on which $F$ is injective with an open disk of radius $R$ contained in $F(U)$ (equivalent to mapping a subdomain univalently onto that disk; see `lower-bound-lean/formalization.yaml` `fidelity`).

## Prior Work and Method

- **Analytic framework**: Landau's reduction to Bloch-normalized functions $G$ (satisfying $G(0) = 0$, $G'(0) = 1$, and $(1-|z|^2)|G'(z)| \le 1$), Bonk's (1990) argument ([doi:10.1090/s0002-9939-1990-0979048-8](https://doi.org/10.1090/s0002-9939-1990-0979048-8)) giving $\operatorname{Re} G'(z) > 0$ on $|z| < 1/\sqrt{3}$, and Noshiro–Warschawski univalence.
- **Selected prior lower bounds**: Chen and Gauthier (1996, [doi:10.1007/bf02787110](https://doi.org/10.1007/bf02787110)), Wikström (2026, [arXiv:2608.17660](https://arxiv.org/abs/2608.17660), $\sqrt{3}/4 + 0.0153 = 0.448312701892\ldots^*$), and the December 2026 multi-radius Lean report `iis:2612.01256` ($0.44841271$, unreviewed). See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) for verification-status conventions and links.
- **Certificate**: As in Wikström (2026), we use affine minorants over coefficient boxes; here a fixed-radius ($1/\sqrt{3}$) integer certificate at scales $Q = 2^{36}$ and $S = 2^{52}$ is checked in the Lean 4.36.0 kernel via `decide +kernel`, `decide`, and `rfl`. See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) for the proof outline, certificate summary, and verification scope.

## Building

Toolchain: Lean 4.36.0 (`Mathlib v4.36.0`).

```bash
cd lower-bound-lean
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
