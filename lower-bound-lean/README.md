# A Lower Bound for Bloch's Constant

We prove `C57a.c57a_bloch_lower_bound` in Lean 4.36.0 (`Mathlib v4.36.0`): the classical Bloch constant satisfies

$$C_{57a} \ge \frac{452015}{1000000} = 0.452015 > \frac{\sqrt{3}}{4} + \frac{19}{1000},$$

and for every holomorphic function $F : \mathbb{D} \to \mathbb{C}$ with $F'(0) = 1$ and every $0 < R < 452015 / 1000000$, there exists an open set $U \subseteq \mathbb{D}$ on which $F$ is injective and $F(U)$ contains an open disk of radius $R$ (equivalent to mapping the subdomain $V = U \cap F^{-1}(D(c, R))$ univalently onto $D(c, R)$; see `formalization.yaml` `fidelity`).

## Definition and Selected Previous Bounds

Let $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$. For any holomorphic function $F : \mathbb{D} \to \mathbb{C}$ with $|F'(0)| = 1$ (equivalently $F'(0) = 1$ up to range rotation, as used in `Challenge.lean`), its Bloch radius $\beta(F)$ is the supremum of radii $R > 0$ for which $F$ is injective on an open set $U \subseteq \mathbb{D}$ with $F(U)$ containing a disk of radius $R$. Constant `57a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/57a.html) is $C_{57a} = \inf_{F} \beta(F)$. An asterisk `*` marks a bound with minimal verification according to the catalogue (consulted December 2026).

- **Selected lower bounds**:
  - **Bonk (1990)** ([doi:10.1090/s0002-9939-1990-0979048-8](https://doi.org/10.1090/s0002-9939-1990-0979048-8)): $C_{57a} > \sqrt{3}/4 + 10^{-14}$.
  - **Chen and Gauthier (1996)** (`[CG1996]`, [doi:10.1007/bf02787110](https://doi.org/10.1007/bf02787110)): Bhowmik and Sen (2023, §1, `[BS2023]`, [doi:10.4153/s0008439523000346](https://doi.org/10.4153/s0008439523000346)) attribute $C_{57a} > \sqrt{3}/4 + 2 \times 10^{-4}$ to Chen and Gauthier (1996); Wikström (2026, p. 1) records the corresponding non-strict inequality $\ge$ (the Springer abstract prints $2 \times 10^{-14}$).
  - **Wikström (2026)** (`[W2026a]`, [arXiv:2608.17660](https://arxiv.org/abs/2608.17660)): $C_{57a} \ge \sqrt{3}/4 + 0.0153 = 0.448312701892\ldots^*$.
  - **December 2026 report** ([`iis:2612.01256`](https://isitsolved.com/journal/2612.01256/certified-multi-radius-lower-bound-b-44841271-100000000), unreviewed; bibliographic listing: `truth-mines`, `tomato414941`, Toru Tanaka): multi-radius lower bound $C_{57a} \ge 0.44841271$; its Lean formalization ([repository](https://github.com/truth-mines/bloch-constant-lower-bound/tree/24658abb7fa1845a88efe8856f1c9f7f659114b5)) passed the public build check ([receipt `eae18fface02`](https://isitsolved.com/lean/receipts/eae18fface02)).
- **Selected upper bounds** (see [`teorth/optimizationproblems` `57a`](https://teorth.github.io/optimizationproblems/constants/57a.html) for recent additions):
  - **Ahlfors and Grunsky (1937)** (`[AG1937]`, [doi:10.1007/bf01160101](https://doi.org/10.1007/bf01160101)): $\frac{1}{\sqrt{1+\sqrt{3}}}\frac{\Gamma(1/3)\Gamma(11/12)}{\Gamma(1/4)} = 0.47186165345\ldots$.
  - **Zhang (2026)** (`[Zha2026]`, [arXiv:2610.16808](https://arxiv.org/abs/2610.16808)) and **Feng (2026)** (`[Feng2026a57]`, [pinned repository](https://github.com/kelvinfkr/tao-57a-certificate-20261207/tree/778cca2aed9bf6e9cf890b4246af1eea817cfc6e)): reported upper bounds $< 0.471861652113^*$ and $< 0.4718616518592^*$, respectively.

As in Wikström (2026), we use affine minorants over coefficient boxes; $0.452015$ improves Wikström's bound by $\approx 0.00370$ and the `iis:2612.01256` bound by $0.00360229$. Here the certificate uses tilted projections, dual coefficient caps, and a finite circle-arc cover at the single radius $r_0 = 1/\sqrt{3}$. Across all 25,740 checked arcs at scale $Q = 2^{36}$, the minimum value exceeds the integer threshold $\lceil 0.452015 \cdot Q \rceil$ by $4{,}198{,}439$ units of $Q^{-1}$ (an offline statistic, not a separate Lean statement).

## Proof Architecture

`Solution.lean` imports `Bloch.MainProof`. The proof proceeds in four stages:

1. **Complex Analysis (`Bloch.Analysis`)**:
   - Proves Landau's reduction to Bloch-normalized functions (`InBlochClass F`), symmetry normalization (`bloch_symmetry_normalize`) producing a reduced function $G$ with $G(0) = 0$ and derivative Taylor series $G'(z) = 1 + \sum_{k \ge 1} c_k z^k$ (where $c_1 = 0$ by Bloch normalization at $0$, and $-1 \le \operatorname{Re} c_2 \le 0$, $\operatorname{Im} c_2 = 0$, $\operatorname{Re} c_3 \ge 0$, $\operatorname{Im} c_3 \ge 0$), Bonk's (1990) consequence $\operatorname{Re} G'(z) > 0$ on $|z| < r_0 = 1/\sqrt{3}$ (`bonk_re_deriv_pos`), Noshiro–Warschawski univalence, and the circle-arc schlicht-disk covering criterion.
2. **Fixed-Point Arithmetic and Soundness (`Bloch.Arithmetic`, `Bloch.DualSoundness`, `Bloch.GeometrySoundness`)**:
   - `Bloch.Arithmetic` implements integer fixed-point arithmetic at scales $Q = 2^{36}$ and $S = 2^{52}$ (powers of $r_0$ computed in blocks of 8), with enclosures `r0Lo52 = 2600154457184654` / `r0Hi52 = 2600154457184655` for $1/\sqrt{3}$, $e/2 < 1359140915/10^9$, certified bound $|c_3| \le 331/100$ (`a3Cap_valid`), and auxiliary origin-disk bound `rhoOriginScaled` ($4268/10000$; the final radius $0.452015$ comes from non-origin centers certified by the circle-arc cover).
   - `Bloch.DualSoundness` proves soundness of the dual coefficient cap checker (`checkCap`) and affine radial minorant checker (`checkMinorant`); `Bloch.GeometrySoundness` proves soundness of box infeasibility pruning (`checkPrunedBox`) and circle-arc covering (`checkLeafBox`).
3. **Certificate Data, Shards, and Box Cover (`Bloch.Tables`, `Bloch.Shards.*`, `Bloch.Cover`)**:
   - `Bloch.Tables` stores `bkTable`, `tanLookup` (10 pages), and coefficient/minorant parameters; `Bloch.Cover` defines the splitting tree over the reduced parameter box $[-1, 0] \times [0, 331/100]^2$ in coordinates $(\operatorname{Re} c_2, \operatorname{Re} c_3, \operatorname{Im} c_3)$ of $G'$.
   - The 13 shard modules store 11,140 dual samples and 25,740 arc assignments:

     | Module(s) | Certified items | Proof mechanism |
     | :--- | :--- | :--- |
     | `CapShard_0001` | 10 dual coefficient caps (`capValid_0..9`) | `decide +kernel` |
     | `CapShard_0001` | 14 cap-pruned boxes (`prunedValid_0..13`) | `rfl` |
     | `MinShard_0001`–`MinShard_0008` | 223 affine radial minorants (213 nonzero tilt, 10 untilted) | `decide +kernel` |
     | `LeafShard_0001`–`LeafShard_0004` | 137 arc-covered leaves (`leafValid_0..136`) | `decide +kernel` |

4. **Main Theorem and Axiom Audit (`Bloch.MainProof`, `Solution.lean`, `AxiomAudit.lean`)**:
   - Proves `blochClass_hasSchlichtDisk` at endpoint radius $0.452015$ for Bloch-normalized functions, transfers via Landau rescaling (`hasSchlichtDisk_of_blochClass`) to every radius $R < 0.452015$ for general holomorphic $F$ with $F'(0) = 1$, and establishes `C57a.c57a_bloch_lower_bound`. `AxiomAudit.lean` checks `#print axioms` via `#guard_msgs`.

## Scope and Limitations

- **Verification boundary**: Finite certificate checks use `decide +kernel` (`capValid_*`, `minValid_*`, `leafValid_*`, `blochPartition_valid`, `bkTable_valid`), `decide` (`r0_bracket_nat`), and definitional reduction `rfl` (`prunedValid_*`, `tanLookup_valid`, `a3Cap_valid`, `origRadius_valid`), without `native_decide`. The proof depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- **Witness generation**: Numerical witnesses were found offline outside Lean and are checked inside Lean 4.36.0; offline search scripts are not included.
- **Placeholders and external checking**: `Challenge.lean` contains the single intentional Comparator `sorry` placeholder and is not imported by `Solution.lean`. `comparator.json` configures external checking via Comparator (not executed by `lake build`).
- **Review status**: This repository has not undergone independent human review (`formalization.yaml` `review.status: unreviewed`). The exact value of $C_{57a}$ remains open.

## Building

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
```

Running `lake build` compiles `Challenge`, `Solution`, and `AxiomAudit` (one expected `sorry` warning from `Challenge.lean`).

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This repository is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
