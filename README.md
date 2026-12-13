# Classical Bloch Constant Lower Bound (`C_57a`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving `C57a.c57a_bloch_lower_bound`: the classical Bloch constant satisfies

$$C_{57a} \ge \frac{452015}{1000000} = 0.452015 > \frac{\sqrt{3}}{4} + \frac{19}{1000},$$

and every holomorphic function $F : \mathbb{D} \to \mathbb{C}$ normalized by $F'(0) = 1$ contains a schlicht open disk of every radius $R < 452015 / 1000000$ ([`teorth/optimizationproblems` constant `57a`](https://teorth.github.io/optimizationproblems/constants/57a.html)), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` in proofs and zero `native_decide`.

## Provenance & Comparison Benchmarks

- **Adapted mathematical framework**: Adapts the Ahlfors–Landau normalization and Bonk (1990) ([doi:10.1090/s0002-9939-1990-0979048-8](https://doi.org/10.1090/s0002-9939-1990-0979048-8)) distortion theorem. Prior lower-bound benchmarks include Chen and Gauthier (1996, `[CG1996]`, [doi:10.1007/bf02787110](https://doi.org/10.1007/bf02787110)) and Wikström (2026, `[W2026a]`, [arXiv:2608.17660](https://arxiv.org/abs/2608.17660), candidate bound $0.448312701^*$).
- **Newly certified contribution**: Formalizes the complex-analytic reduction and a 13-shard fixed-point kernel certificate (`10` dual coefficient caps, `14` cap-pruned boxes, `223` tilted radial minorants, `137` circle-arc leaves) at scales `Q = 2^36` and `S = 2^52` inside Lean 4.36.0 + Mathlib, certifying $C_{57a} \ge 0.452015$.

## Repository Layout

- [`lower-bound-lean/`](lower-bound-lean/) — Complete Lean 4.36.0 formalization (`Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`, `Bloch/*.lean`, `Bloch/Shards/*.lean`, `formalization.yaml`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `SHA256SUMS.txt`). See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) for the full proof architecture, verification tactics, and scope/limitations.
- `LICENSE` — Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International (`CC-BY-NC-SA-4.0`).

## Building

```bash
cd lower-bound-lean
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
