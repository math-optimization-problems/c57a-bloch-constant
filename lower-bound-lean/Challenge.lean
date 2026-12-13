module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.ENNReal.Real

/-!
# Certified Lower Bound for the Classical Bloch Constant (`C_57a`)

Challenge specification for Terence Tao's `teorth/optimizationproblems` constant `57a`
(classical Bloch constant `B`). Defines the schlicht disk predicate `HasSchlichtDisk`,
the Bloch radius `blochRadius`, and the Bloch constant `blochConst`, and states the
unconditional lower bound `B ≥ 452015 / 1000000 > √3 / 4 + 19 / 1000` for every
holomorphic function `F : ℂ → ℂ` on `Metric.ball 0 1` with `deriv F 0 = 1`.
-/

@[expose] public section

namespace C57a

/-- A function `F : ℂ → ℂ` admits a schlicht (univalent) open disk of radius `R` inside `F(𝔻)`
if there exist a center `c : ℂ` and an open set `U ⊆ Metric.ball 0 1` on which `F` is injective
and whose image `F '' U` contains `Metric.ball c R`. -/
def HasSchlichtDisk (F : ℂ → ℂ) (R : ℝ) : Prop :=
  ∃ (c : ℂ) (U : Set ℂ), IsOpen U ∧ U ⊆ Metric.ball 0 1 ∧ Set.InjOn F U ∧
    Metric.ball c R ⊆ F '' U

/-- The Bloch radius `β(F) ∈ [0, ∞]` of `F : ℂ → ℂ` is the supremum of all radii `R` for which
`F(𝔻)` contains a schlicht open disk of radius `R`. -/
noncomputable def blochRadius (F : ℂ → ℂ) : ENNReal :=
  ⨆ (R : ℝ) (_ : HasSchlichtDisk F R), ENNReal.ofReal R

/-- The classical Bloch constant `B = inf { β(F) : F holomorphic on 𝔻, F'(0) = 1 }`. -/
noncomputable def blochConst : ℝ :=
  (⨅ (F : ℂ → ℂ) (_ : DifferentiableOn ℂ F (Metric.ball 0 1)) (_ : deriv F 0 = 1),
    blochRadius F).toReal

/-- Certified lower bound for the classical Bloch constant `C_{57a}`:
`B ≥ 452015 / 1000000 = 0.452015 > √3 / 4 + 19 / 1000`, and every normalized
holomorphic function `F` on the unit disk admits a schlicht open disk of every
radius `R < 452015 / 1000000`. -/
theorem c57a_bloch_lower_bound :
    (452015 : ℝ) / 1000000 ≤ blochConst ∧
    Real.sqrt 3 / 4 + (19 : ℝ) / 1000 < blochConst ∧
    ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F (Metric.ball 0 1) → deriv F 0 = 1 →
      ∀ R : ℝ, R < (452015 : ℝ) / 1000000 → HasSchlichtDisk F R := by
  sorry

end C57a
