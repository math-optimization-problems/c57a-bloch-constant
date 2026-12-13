module

public import Bloch.MainProof

@[expose] public section

namespace C57a

theorem c57a_bloch_lower_bound :
    (452015 : ℝ) / 1000000 ≤ blochConst ∧
    Real.sqrt 3 / 4 + (19 : ℝ) / 1000 < blochConst ∧
    ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F (Metric.ball 0 1) → deriv F 0 = 1 →
      ∀ R : ℝ, R < (452015 : ℝ) / 1000000 → HasSchlichtDisk F R :=
  c57a_bloch_lower_bound_proof

end C57a
