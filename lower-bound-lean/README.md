# BlochConstantC57a: Unconditional Lower Bound `C_{57a} >= 452015 / 1000000`

This directory contains a self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving `C57a.c57a_bloch_lower_bound`: the classical Bloch constant satisfies

$$C_{57a} \ge \frac{452015}{1000000} = 0.452015 > \frac{\sqrt{3}}{4} + \frac{19}{1000},$$

and every holomorphic function $F : \mathbb{D} \to \mathbb{C}$ normalized by $F'(0) = 1$ contains a schlicht open disk of every radius $R < 452015 / 1000000$, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Mathematical Background & Comparison with Prior Literature

Let $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$. For any holomorphic function $F : \mathbb{D} \to \mathbb{C}$ with $F'(0) = 1$, its Bloch radius $\beta(F)$ is the supremum of radii $R > 0$ for which $F(\mathbb{D})$ contains an open disk of radius $R$ mapped univalently from some open subset $U \subset \mathbb{D}$. Constant `57a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/57a.html) is the classical Bloch constant $C_{57a} = \inf_{F} \beta(F)$.

- **Lower bounds**:
  - **Bonk (1990)** ([doi:10.1090/s0002-9939-1990-0979048-8](https://doi.org/10.1090/s0002-9939-1990-0979048-8)) established the sharp distortion theorem for normalized Bloch functions and proved $C_{57a} > \sqrt{3}/4 + 10^{-14}$.
  - **Chen and Gauthier (1996)** (`[CG1996]`, [doi:10.1007/bf02787110](https://doi.org/10.1007/bf02787110)) proved $C_{57a} > \sqrt{3}/4 + 2 \times 10^{-4}$ (quoted as the classical benchmark in Bhowmik and Sen 2023, `[BS2023]`, [doi:10.4153/s0008439523000346](https://doi.org/10.4153/s0008439523000346)).
  - **Wikström (2026)** (`[W2026a]`, [arXiv:2608.17660](https://arxiv.org/abs/2608.17660)) reported the interval-arithmetic candidate lower bound $\sqrt{3}/4 + 0.0153 \approx 0.448312701^*$ (an asterisk `*` denotes an unrefereed candidate entry on `teorth/optimizationproblems`).
- **Upper bounds**:
  - **Ahlfors and Grunsky (1937)** (`[AG1937]`, [doi:10.1007/bf01160101](https://doi.org/10.1007/bf01160101)) established the classical upper bound $\frac{1}{\sqrt{1+\sqrt{3}}}\frac{\Gamma(1/3)\Gamma(11/12)}{\Gamma(1/4)} \approx 0.47186165345\ldots$.
  - **Zhang (2026)** (`[Zha2026]`, [arXiv:2610.16808](https://arxiv.org/abs/2610.16808)) and **Feng (2026)** (`[Feng2026a57]`) reported upper bounds $< 0.471861652113^*$ and $< 0.4718616518592^*$, respectively.

Adapting the Ahlfors–Landau normalization and Bonk's (1990) distortion framework to a kernel-verified fixed-point dual-cap and tilted-minorant circle-covering certificate, this formalization proves $C_{57a} \ge 452015 / 1000000 = 0.452015 > \sqrt{3}/4 + 19/1000$.

## Proof Architecture

The main theorem in `Solution.lean` imports `Bloch.MainProof` (without importing `Challenge.lean`) and combines four self-contained components over Mathlib:

1. **Complex Analysis & Distortion Bounds (`Bloch.Analysis`)**:
   - Proves the Ahlfors–Landau normalization reduction to normalized Bloch-class functions (`InBlochClass F`), Bonk's (1990) distortion theorem on the disk $|z| < r_0 = 1/\sqrt{3}$, Noshiro–Warschawski univalence, and the circle-arc schlicht-disk covering criterion.
2. **Fixed-Point Arithmetic & Soundness (`Bloch.Arithmetic`, `Bloch.DualSoundness`, `Bloch.GeometrySoundness`)**:
   - Implements plain-`List` block-8 baby-step/giant-step power accumulation and integer fixed-point interval verifiers at scales `Q = 2^36` (`68,719,476,736`) and `S = 2^52` (`4,503,599,627,370,496`) with zero `Float` and zero Mathlib imports in `Bloch.Arithmetic`.
   - Uses certified rational/dyadic enclosures `r0Lo52 = 2600154457184654` / `r0Hi52 = 2600154457184655` for $r_0 = 1/\sqrt{3}$, $e/2 < 1359140915/10^9$, `C3 = 331/100`, and `rhoOrigin = 4268/10000`.
   - `Bloch.DualSoundness` proves soundness of the dual coefficient cap checker (`checkCap`) and tilted radial minorant checker (`checkMinorant`); `Bloch.GeometrySoundness` proves soundness of box infeasibility pruning (`checkPrunedBox`) and circle-arc schlicht-disk covering (`checkLeafBox`).
3. **Sharded Kernel Certificates & Cover Assembly (`Bloch.Tables`, `Bloch.Shards.*`, `Bloch.Cover`)**:
   - Stores the precomputed power-series table `bkTable`, the 10-page tangent lookup `tanLookup`, and all rational witnesses in `Bloch.Tables`.
   - Distributes kernel certificate verification across `13` balanced shards:
     - `CapShard_0001`: `10` dual coefficient caps (`capValid_0`–`capValid_9`) and `14` cap-pruned boxes (`prunedValid_0`–`prunedValid_13`);
     - `MinShard_0001`–`MinShard_0008`: `223` tilted radial minorants (`minValid_0`–`minValid_222`, 28 per shard in shards 1–7 and 27 in shard 8);
     - `LeafShard_0001`–`LeafShard_0004`: `137` arc-covered leaves (`leafValid_0`–`leafValid_136`, 35+35+35+32).
   - `Bloch.Cover` verifies the complete partition cover of the reduced parameter box $[-1, 0] \times [0, 331/100]^2$.
4. **Main Theorem & Axiom Audit (`Bloch.MainProof`, `Solution.lean`, `AxiomAudit.lean`)**:
   - Proves `blochClass_hasSchlichtDisk` and `C57a.c57a_bloch_lower_bound`, and audits axioms via `#print axioms`.

### Arithmetic and Tactics

All 13 certificate shards (`capValid_*`, `prunedValid_*`, `minValid_*`, `leafValid_*`) and the finite box-cover checks are verified inside the Lean 4.36.0 kernel using `decide +kernel` and `decide` (without `native_decide`); analytic, geometric, and fixed-point soundness proofs use `norm_num`, `ring`, `positivity`, `linarith`, `nlinarith`, `field_simp`, `simp`, and `omega`.

## Scope & Limitations

- The Lean proof certifies `452015 / 1000000 <= blochConst`, `sqrt(3)/4 + 19/1000 < blochConst`, and `HasSchlichtDisk F R` for every holomorphic $F : \mathbb{D} \to \mathbb{C}$ with $F'(0) = 1$ and every $R < 452015 / 1000000$ unconditionally under standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Offline numerical search for the cap, minorant, and box-cover witnesses lies outside Lean; every cap, minorant, pruning, arc-covering, and partition-completeness inequality is checked inside Lean 4.36.0.
- The lower bound $C_{57a} \ge 0.452015$ does not determine the exact value of the Bloch constant (bounded above by $< 0.471862$).

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This repository is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
