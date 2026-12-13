module

public import Bloch.Cover

@[expose] public section

namespace C57a

open C57a.Bloch

theorem blochClass_hasSchlichtDisk (F : ℂ → ℂ) (hF : InBlochClass F) :
    HasSchlichtDisk F ((452015 : ℝ) / 1000000) := by
  obtain ⟨G, hG, hlift, ha2im, ha2L, ha2H, hu3L, hv3L⟩ := bloch_symmetry_normalize hF
  have ha3le : ‖taylorCoeff (deriv G) 3‖ ≤ 331 / 100 :=
    checkA3Cap_sound bkTable_valid allCapsValid a3Cap_valid hG
  have hOrig : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / Real.sqrt 3),
      (rhoOriginScaled : ℝ) / (cDen : ℝ) ≤ ‖G z‖ :=
    checkOriginRadius_sound bkTable_valid allMinsValid origRadius_valid hG ha3le
  have hu3H : (taylorCoeff (deriv G) 3).re ≤ 331 / 100 :=
    le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) ha3le
  have hv3H : (taylorCoeff (deriv G) 3).im ≤ 331 / 100 :=
    le_trans (le_trans (le_abs_self _) (Complex.abs_im_le_norm _)) ha3le
  have hGdisk := cover_root_box hG ha2im ha3le hOrig ha2L ha2H hu3L hu3H hv3L hv3H
  have htarg : ((targetNum : ℝ) / (targetDen : ℝ)) = (452015 : ℝ) / 1000000 := by
    unfold targetNum targetDen; norm_num
  rw [htarg] at hGdisk
  exact hlift _ hGdisk

theorem c57a_bloch_lower_bound_proof :
    (452015 : ℝ) / 1000000 ≤ blochConst ∧
    Real.sqrt 3 / 4 + (19 : ℝ) / 1000 < blochConst ∧
    ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F (Metric.ball 0 1) → deriv F 0 = 1 →
      ∀ R : ℝ, R < (452015 : ℝ) / 1000000 → HasSchlichtDisk F R := by
  have hAll : ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F (Metric.ball 0 1) → deriv F 0 = 1 →
      ∀ R : ℝ, R < (452015 : ℝ) / 1000000 → HasSchlichtDisk F R := by
    intro F hF hF0 R hR
    exact hasSchlichtDisk_of_blochClass (by norm_num) blochClass_hasSchlichtDisk hF hF0 hR
  have hge : (452015 : ℝ) / 1000000 ≤ blochConst :=
    blochConst_ge_of_forall_hasSchlichtDisk (by norm_num) hAll
  have hstrict : Real.sqrt 3 / 4 + (19 : ℝ) / 1000 < (452015 : ℝ) / 1000000 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  exact ⟨hge, lt_of_lt_of_le hstrict hge, hAll⟩

end C57a
