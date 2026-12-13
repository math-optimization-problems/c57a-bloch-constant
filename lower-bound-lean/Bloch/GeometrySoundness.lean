module

public import Bloch.DualSoundness
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

namespace C57a.Bloch

open Complex Metric Set Filter Topology Real


lemma linMinQ_spec (c : Int) (xL xH : BoxRat) (hden : xL.den = xH.den) (hpos : 0 < xL.den)
    {x : ℝ} (hL : boxRatVal xL ≤ x) (hH : x ≤ boxRatVal xH) :
    qVal (linMinQ c xL xH) ≤ qVal c * x := by
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  have hd_r : (0 : ℝ) < (xL.den : ℝ) := by exact_mod_cast hpos
  have hd_i : (0 : Int) < Int.ofNat xL.den := Int.natCast_pos.mpr hpos
  have hcx : (min (c * xL.num) (c * xH.num) : ℝ) / (xL.den : ℝ) ≤ (c : ℝ) * x := by
    by_cases hc : 0 ≤ (c : ℝ)
    · have h1 : (c : ℝ) * boxRatVal xL ≤ (c : ℝ) * x := mul_le_mul_of_nonneg_left hL hc
      have h2 : (min (c * xL.num) (c * xH.num) : ℝ) ≤ (c : ℝ) * (xL.num : ℝ) := by
        have : min (c * xL.num) (c * xH.num) ≤ c * xL.num := min_le_left _ _
        exact_mod_cast this
      have h3 : (min (c * xL.num) (c * xH.num) : ℝ) / (xL.den : ℝ) ≤ (c : ℝ) * boxRatVal xL := by
        simp only [boxRatVal]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h2 hd_r.le
      exact le_trans h3 h1
    · push Not at hc
      have h1 : (c : ℝ) * boxRatVal xH ≤ (c : ℝ) * x := mul_le_mul_of_nonpos_left hH hc.le
      have h2 : (min (c * xL.num) (c * xH.num) : ℝ) ≤ (c : ℝ) * (xH.num : ℝ) := by
        have : min (c * xL.num) (c * xH.num) ≤ c * xH.num := min_le_right _ _
        exact_mod_cast this
      have h3 : (min (c * xL.num) (c * xH.num) : ℝ) / (xL.den : ℝ) ≤ (c : ℝ) * boxRatVal xH := by
        simp only [boxRatVal, ← hden]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h2 hd_r.le
      exact le_trans h3 h1
  set mn : Int := if c * xL.num ≤ c * xH.num then c * xL.num else c * xH.num
  have hmn_eq : (mn : ℝ) = (min (c * xL.num) (c * xH.num) : ℝ) := by
    by_cases h : c * xL.num ≤ c * xH.num
    · have hm : mn = c * xL.num := by simp [mn, h]
      have hr : (c : ℝ) * (xL.num : ℝ) ≤ (c : ℝ) * (xH.num : ℝ) := by exact_mod_cast h
      rw [hm, Int.cast_mul, min_eq_left hr]
    · have hm : mn = c * xH.num := by simp [mn, h]
      have hr : (c : ℝ) * (xH.num : ℝ) ≤ (c : ℝ) * (xL.num : ℝ) := by exact_mod_cast (le_of_not_ge h)
      rw [hm, Int.cast_mul, min_eq_right hr]
  have hfloor : (linMinQ c xL xH : ℝ) ≤ (mn : ℝ) / (xL.den : ℝ) := by
    unfold linMinQ; dsimp only
    change ((if mn ≥ 0 then mn / Int.ofNat xL.den
        else -((-mn + Int.ofNat xL.den - 1) / Int.ofNat xL.den) : Int) : ℝ) ≤ (mn : ℝ) / (xL.den : ℝ)
    by_cases h0 : mn ≥ 0
    · simp only [h0, ↓reduceIte]
      have hed := Int.ediv_mul_add_emod mn (Int.ofNat xL.den)
      have hmod := Int.emod_nonneg mn (ne_of_gt hd_i)
      have hmul : ((mn / Int.ofNat xL.den : Int) : ℝ) * (xL.den : ℝ) ≤ (mn : ℝ) := by
        have h1 : (mn / Int.ofNat xL.den) * Int.ofNat xL.den ≤ mn := by
          have : Int.ofNat xL.den * (mn / Int.ofNat xL.den) = (mn / Int.ofNat xL.den) * Int.ofNat xL.den := mul_comm _ _
          linarith
        exact_mod_cast h1
      exact (le_div_iff₀ hd_r).mpr hmul
    · simp only [h0, ↓reduceIte, Int.cast_neg]
      set a := -mn + Int.ofNat xL.den - 1
      have hed := Int.ediv_mul_add_emod a (Int.ofNat xL.den)
      have hmod := Int.emod_lt_of_pos a hd_i
      have hmul : -mn ≤ (a / Int.ofNat xL.den) * Int.ofNat xL.den := by
        have : Int.ofNat xL.den * (a / Int.ofNat xL.den) = (a / Int.ofNat xL.den) * Int.ofNat xL.den := mul_comm _ _
        linarith
      have hr : -((a / Int.ofNat xL.den : Int) : ℝ) * (xL.den : ℝ) ≤ (mn : ℝ) := by
        have h1 : (-mn : ℝ) ≤ ((a / Int.ofNat xL.den : Int) : ℝ) * (xL.den : ℝ) := by exact_mod_cast hmul
        linarith
      exact (le_div_iff₀ hd_r).mpr hr
  unfold qVal
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_trans hfloor (hmn_eq ▸ hcx)) hQ.le

lemma boxMaxAbsQ_spec (xL xH : BoxRat) (hden : xL.den = xH.den) (hpos : 0 < xL.den)
    {x : ℝ} (hL : boxRatVal xL ≤ x) (hH : x ≤ boxRatVal xH) :
    |x| ≤ (boxMaxAbsQ xL xH : ℝ) / (Q_NAT : ℝ) := by
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  have hd_r : (0 : ℝ) < (xL.den : ℝ) := by exact_mod_cast hpos
  set m := max xL.num.natAbs xH.num.natAbs
  have hmL : |(xL.num : ℝ)| ≤ (m : ℝ) := by
    rw [← natAbs_cast_real]; exact_mod_cast le_max_left xL.num.natAbs xH.num.natAbs
  have hmH : |(xH.num : ℝ)| ≤ (m : ℝ) := by
    rw [← natAbs_cast_real]; exact_mod_cast le_max_right xL.num.natAbs xH.num.natAbs
  have hx_abs : |x| ≤ (m : ℝ) / (xL.den : ℝ) := by
    rw [abs_le]
    have hL' : -(m : ℝ) / (xL.den : ℝ) ≤ boxRatVal xL := by
      simp only [boxRatVal]
      exact div_le_div_of_nonneg_right (abs_le.mp hmL).1 hd_r.le
    have hH' : boxRatVal xH ≤ (m : ℝ) / (xL.den : ℝ) := by
      simp only [boxRatVal, ← hden]
      exact div_le_div_of_nonneg_right (abs_le.mp hmH).2 hd_r.le
    have hneg : -(m : ℝ) / (xL.den : ℝ) = -((m : ℝ) / (xL.den : ℝ)) := neg_div _ _
    constructor <;> linarith
  have hceil := divCeilNat_spec (m * Q_NAT) xL.den hpos
  have hbound : (m : ℝ) / (xL.den : ℝ) ≤ (boxMaxAbsQ xL xH : ℝ) / (Q_NAT : ℝ) := by
    unfold boxMaxAbsQ
    rw [div_le_div_iff₀ hd_r hQ]
    simpa [m, Nat.cast_mul] using hceil
  exact le_trans hx_abs hbound

theorem checkPrunedBox_sound {bkList : List Nat} (hbk : checkCauchyList bkList = true)
    {capFn : Nat → CapBound} {nCaps capIdx : Nat} {su sv : Int}
    (hCaps : ∀ i, i < nCaps → ∃ K ptsBlks, checkCap bkList K ptsBlks (capFn i) = true)
    {a2L a2H u3L u3H v3L v3H : BoxRat}
    (hPrune : checkPrunedBox capFn nCaps capIdx su sv a2L a2H u3L u3H v3L v3H = true)
    (hdA2 : a2L.den = a2H.den ∧ 0 < a2L.den)
    (hdU3 : u3L.den = u3H.den ∧ 0 < u3L.den)
    (hdV3 : v3L.den = v3H.den ∧ 0 < v3L.den)
    {F : ℂ → ℂ} (hF : InBlochClass F)
    (ha2im : (taylorCoeff (deriv F) 2).im = 0)
    (ha3le : ‖taylorCoeff (deriv F) 3‖ ≤ 331 / 100)
    (ha2L : boxRatVal a2L ≤ (taylorCoeff (deriv F) 2).re)
    (ha2H : (taylorCoeff (deriv F) 2).re ≤ boxRatVal a2H)
    (hu3L : boxRatVal u3L ≤ (taylorCoeff (deriv F) 3).re)
    (hu3H : (taylorCoeff (deriv F) 3).re ≤ boxRatVal u3H)
    (hv3L : boxRatVal v3L ≤ (taylorCoeff (deriv F) 3).im)
    (hv3H : (taylorCoeff (deriv F) 3).im ≤ boxRatVal v3H) : False := by
  unfold checkPrunedBox at hPrune
  by_cases hbad : (capIdx ≥ nCaps || !((su == 1 || su == -1) && (sv == 1 || sv == -1))) = true
  · simp only [hbad, ↓reduceIte] at hPrune; exact Bool.false_ne_true hPrune
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hPrune
    have hlt : capIdx < nCaps := by
      have : ¬(capIdx ≥ nCaps) := by
        intro hge; exact hbad (by simp [hge])
      omega
    have hsigns : (su = 1 ∨ su = -1) ∧ (sv = 1 ∨ sv = -1) := by
      have hok : ((su == 1 || su == -1) && (sv == 1 || sv == -1)) = true := by
        by_contra hne
        have hf : ((su == 1 || su == -1) && (sv == 1 || sv == -1)) = false := by
          cases hc : ((su == 1 || su == -1) && (sv == 1 || sv == -1)) <;> simp_all
        exact hbad (by simp [hf])
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
      exact hok
    obtain ⟨K, ptsBlks, hchk⟩ := hCaps capIdx hlt
    have hexistsG : ∃ G : ℂ → ℂ, InBlochClass G ∧
        (taylorCoeff (deriv G) 2).im = 0 ∧
        (taylorCoeff (deriv G) 2).re = (taylorCoeff (deriv F) 2).re ∧
        ‖taylorCoeff (deriv G) 3‖ ≤ 331 / 100 ∧
        (taylorCoeff (deriv G) 3).re = (if su == 1 then (taylorCoeff (deriv F) 3).re else -(taylorCoeff (deriv F) 3).re) ∧
        (taylorCoeff (deriv G) 3).im = (if sv == 1 then (taylorCoeff (deriv F) 3).im else -(taylorCoeff (deriv F) 3).im) := by
      rcases hsigns with ⟨hsu | hsu, hsv | hsv⟩
      ·
        refine ⟨F, hF, ha2im, rfl, ha3le, by simp [hsu], by simp [hsv]⟩
      ·
        obtain ⟨hG, _, hc⟩ := bloch_conjugate hF
        refine ⟨_, hG, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hc 2]; simp [ha2im]
        · rw [hc 2]; simp
        · rw [hc 3, Complex.norm_conj]; exact ha3le
        · rw [hc 3]; simp [hsu]
        · rw [hc 3]; simp [hsv]
      ·
        obtain ⟨hG1, _, hc1⟩ := bloch_rotate hF Real.pi
        obtain ⟨hG2, _, hc2⟩ := bloch_conjugate hG1
        have hepi : Complex.exp ((Real.pi : ℂ) * I) = -1 := Complex.exp_pi_mul_I
        have hm1 : (-1 : ℂ) ^ 3 = -1 := by norm_num
        refine ⟨_, hG2, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hc2 2, hc1 2, hepi]; simp [ha2im]
        · rw [hc2 2, hc1 2, hepi]; simp
        · rw [hc2 3, hc1 3, hepi, Complex.norm_conj]; simpa using ha3le
        · rw [hc2 3, hc1 3, hepi, hm1]; simp [hsu]
        · rw [hc2 3, hc1 3, hepi, hm1]; simp [hsv]
      ·
        obtain ⟨hG1, _, hc1⟩ := bloch_rotate hF Real.pi
        have hepi : Complex.exp ((Real.pi : ℂ) * I) = -1 := Complex.exp_pi_mul_I
        have hm1 : (-1 : ℂ) ^ 3 = -1 := by norm_num
        refine ⟨_, hG1, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hc1 2, hepi]; simp [ha2im]
        · rw [hc1 2, hepi]; simp
        · rw [hc1 3, hepi]; simpa using ha3le
        · rw [hc1 3, hepi, hm1]; simp [hsu]
        · rw [hc1 3, hepi, hm1]; simp [hsv]
    obtain ⟨G, hG, hGa2im, hGa2re, hGa3le, hGu3, hGv3⟩ := hexistsG
    have hcap := (checkCap_sound hbk hchk hG).1 hGa2im hGa3le
    set cap := capFn capIdx
    set c3r := if su == 1 then cap.c3r else -cap.c3r
    set c3i := if sv == 1 then cap.c3i else -cap.c3i
    have hl1 := linMinQ_spec cap.c2 a2L a2H hdA2.1 hdA2.2 ha2L ha2H
    have hl2 := linMinQ_spec c3r u3L u3H hdU3.1 hdU3.2 hu3L hu3H
    have hl3 := linMinQ_spec c3i v3L v3H hdV3.1 hdV3.2 hv3L hv3H
    have hq_u3 : qVal c3r * (taylorCoeff (deriv F) 3).re = qVal cap.c3r * (taylorCoeff (deriv G) 3).re := by
      rw [hGu3]; by_cases h : su == 1
      · simp [c3r, h]
      · simp [c3r, qVal, h]; ring
    have hq_v3 : qVal c3i * (taylorCoeff (deriv F) 3).im = qVal cap.c3i * (taylorCoeff (deriv G) 3).im := by
      rw [hGv3]; by_cases h : sv == 1
      · simp [c3i, h]
      · simp [c3i, qVal, h]; ring
    have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
    have hlt_r : qVal cap.rhsV20 < qVal (linMinQ cap.c2 a2L a2H) + qVal (linMinQ c3r u3L u3H) + qVal (linMinQ c3i v3L v3H) := by
      unfold qVal
      rw [← add_div, ← add_div, div_lt_div_iff_of_pos_right hQ]
      have h1 : (cap.rhsV20 : ℝ) < ((linMinQ cap.c2 a2L a2H + linMinQ c3r u3L u3H + linMinQ c3i v3L v3H : Int) : ℝ) := by
        exact_mod_cast hPrune
      simpa [Int.cast_add] using h1
    rw [hGa2re] at hcap
    linarith


lemma checkTanFnAux_spec (tanFn : Nat → Nat) : ∀ n,
    checkTanFnAux tanFn n = true →
    tanFn 0 = 0 ∧ ∀ i, i < n → tanFn i < tanFn (i + 1)
  | 0, h => by
    unfold checkTanFnAux at h
    simp only [decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨h, fun i hi => by omega⟩
  | n + 1, h => by
    unfold checkTanFnAux at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := checkTanFnAux_spec tanFn n h.2
    refine ⟨ih.1, fun i hi => ?_⟩
    by_cases heq : i = n
    · subst heq; exact h.1
    · exact ih.2 i (by omega)

lemma checkTanFn_spec {tanFn : Nat → Nat} (ht : checkTanFn tanFn = true) :
    tanFn 0 = 0 ∧ tanFn 90 = 10000 ∧
    (∀ i, i < 90 → tanFn i < tanFn (i + 1)) ∧
    (∀ i, i ≤ 90 → tanFn i ≤ 10000) := by
  unfold checkTanFn at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  have haux := checkTanFnAux_spec tanFn 90 ht.2
  have hmono : ∀ i j, i ≤ j → j ≤ 90 → tanFn i ≤ tanFn j := by
    intro i j hij hj
    induction j with
    | zero => simp [Nat.le_zero.mp hij]
    | succ m ih =>
      by_cases heq : i = m + 1
      · subst heq; exact le_rfl
      · exact le_trans (ih (by omega) (by omega)) (le_of_lt (haux.2 m (by omega)))
  exact ⟨haux.1, ht.1, haux.2, fun i hi => ht.1 ▸ hmono i 90 hi le_rfl⟩

noncomputable def gridAngle (tanFn : Nat → Nat) (j : Nat) : ℝ :=
  ((j / 90 : Nat) : ℝ) * (Real.pi / 2) + 2 * Real.arctan ((tanFn (j % 90) : ℝ) / 10000)

lemma gridAngle_zero {tanFn : Nat → Nat} (ht : checkTanFn tanFn = true) :
    gridAngle tanFn 0 = 0 := by
  have h0 := (checkTanFn_spec ht).1
  simp [gridAngle, h0]

lemma gridAngle_360 {tanFn : Nat → Nat} (ht : checkTanFn tanFn = true) :
    gridAngle tanFn 360 = 2 * Real.pi := by
  have h0 := (checkTanFn_spec ht).1
  simp only [gridAngle, show (360 : Nat) / 90 = 4 by decide, show (360 : Nat) % 90 = 0 by decide, h0]
  norm_num; ring

lemma gridAngle_step_lt {tanFn : Nat → Nat} (ht : checkTanFn tanFn = true) (j : Nat) :
    gridAngle tanFn j < gridAngle tanFn (j + 1) := by
  obtain ⟨h0, h90, hinc, hle⟩ := checkTanFn_spec ht
  set r := j % 90
  set q := j / 90
  by_cases hr : r < 89
  · have hq1 : (j + 1) / 90 = q := by omega
    have hr1 : (j + 1) % 90 = r + 1 := by omega
    simp only [gridAngle, hq1, hr1]
    have hlt : (tanFn r : ℝ) / 10000 < (tanFn (r + 1) : ℝ) / 10000 := by
      have : (tanFn r : ℝ) < (tanFn (r + 1) : ℝ) := by exact_mod_cast hinc r (by omega)
      linarith
    have ha := Real.arctan_strictMono hlt
    linarith
  · have hr89 : r = 89 := by omega
    have hq1 : (j + 1) / 90 = q + 1 := by omega
    have hr1 : (j + 1) % 90 = 0 := by omega
    simp only [gridAngle, hq1, hr1, h0]
    have hlt : (tanFn 89 : ℝ) / 10000 < 1 := by
      have : tanFn 89 < 10000 := h90 ▸ hinc 89 (by omega)
      have hr' : (tanFn 89 : ℝ) < 10000 := by exact_mod_cast this
      linarith
    have ha : Real.arctan ((tanFn 89 : ℝ) / 10000) < Real.pi / 4 := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono hlt
    have hq1_r : ((q + 1 : ℕ) : ℝ) * (Real.pi / 2) = (q : ℝ) * (Real.pi / 2) + Real.pi / 2 := by
      push_cast; ring
    have hjmod : j % 90 = 89 := hr89
    simp only [hjmod, Nat.cast_zero, zero_div, Real.arctan_zero, mul_zero, add_zero]
    linarith

lemma gridAngle_mono {tanFn : Nat → Nat} (ht : checkTanFn tanFn = true) {i j : Nat}
    (hij : i ≤ j) : gridAngle tanFn i ≤ gridAngle tanFn j := by
  induction j with
  | zero => simp [Nat.le_zero.mp hij]
  | succ m ih =>
    by_cases heq : i = m + 1
    · subst heq; exact le_rfl
    · exact le_trans (ih (by omega)) (le_of_lt (gridAngle_step_lt ht m))

lemma gridAngle_strictMono {tanFn : Nat → Nat} (ht : checkTanFn tanFn = true) {i j : Nat}
    (hij : i < j) : gridAngle tanFn i < gridAngle tanFn j :=
  lt_of_lt_of_le (gridAngle_step_lt ht i) (gridAngle_mono ht (by omega))

lemma gridAngle_add_90 (tanFn : Nat → Nat) (j : Nat) :
    gridAngle tanFn (j + 90) = gridAngle tanFn j + Real.pi / 2 := by
  simp only [gridAngle, show (j + 90) / 90 = j / 90 + 1 by omega,
    show (j + 90) % 90 = j % 90 by omega, Nat.cast_add, Nat.cast_one]
  ring

lemma circlePoint_cos_sin (q t : Nat) :
    let (ux, uy, den) := circlePoint q t
    let θ := (q : ℝ) * (Real.pi / 2) + 2 * Real.arctan ((t : ℝ) / 10000)
    (0 : ℝ) < (den : ℝ) ∧
    (ux : ℝ) / (den : ℝ) = Real.cos θ ∧
    (uy : ℝ) / (den : ℝ) = Real.sin θ := by
  set α := Real.arctan ((t : ℝ) / 10000)
  set x : ℝ := (t : ℝ) / 10000
  have h1x : 0 < 1 + x ^ 2 := by positivity
  have hcos_a : Real.cos α = 1 / Real.sqrt (1 + x ^ 2) := Real.cos_arctan x
  have hsin_a : Real.sin α = x / Real.sqrt (1 + x ^ 2) := Real.sin_arctan x
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt h1x.le
  have hcos2 : Real.cos (2 * α) = (1 - x ^ 2) / (1 + x ^ 2) := by
    rw [Real.cos_two_mul, hcos_a, div_pow, one_pow, hsq]; field_simp [h1x.ne']; ring
  have hsin2 : Real.sin (2 * α) = (2 * x) / (1 + x ^ 2) := by
    rw [Real.sin_two_mul, hsin_a, hcos_a]
    have hmul : Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) = 1 + x ^ 2 := by rw [← sq, hsq]
    rw [show 2 * (x / Real.sqrt (1 + x ^ 2)) * (1 / Real.sqrt (1 + x ^ 2)) =
        (2 * x) / (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) by ring, hmul]
  have hden_pos : (0 : ℝ) < ((100000000 + t * t : Nat) : ℝ) := by positivity
  have hc0 : (((pythDen * pythDen - Int.ofNat t * Int.ofNat t : Int) : ℝ) / ((100000000 + t * t : Nat) : ℝ)) = Real.cos (2 * α) := by
    rw [hcos2]; unfold pythDen; simp only [x, Int.ofNat_eq_natCast]; push_cast; field_simp [h1x.ne']; ring
  have hs0 : (((2 * pythDen * Int.ofNat t : Int) : ℝ) / ((100000000 + t * t : Nat) : ℝ)) = Real.sin (2 * α) := by
    rw [hsin2]; unfold pythDen; simp only [x, Int.ofNat_eq_natCast]; push_cast; field_simp [h1x.ne']; ring
  have hq_mod : ∃ k : Nat, q = 4 * k + q % 4 := ⟨q / 4, by omega⟩
  rcases hq_mod with ⟨k, hqk⟩
  have hper : ∀ φ : ℝ,
      Real.cos ((q : ℝ) * (Real.pi / 2) + φ) = Real.cos (((q % 4 : Nat) : ℝ) * (Real.pi / 2) + φ) ∧
      Real.sin ((q : ℝ) * (Real.pi / 2) + φ) = Real.sin (((q % 4 : Nat) : ℝ) * (Real.pi / 2) + φ) := by
    intro φ
    have harg : (q : ℝ) * (Real.pi / 2) + φ = (((q % 4 : Nat) : ℝ) * (Real.pi / 2) + φ) + (k : ℕ) * (2 * Real.pi) := by
      conv_lhs => rw [hqk]
      push_cast; ring
    rw [harg]
    exact ⟨Real.cos_add_nat_mul_two_pi _ k, Real.sin_add_nat_mul_two_pi _ k⟩
  have h4 : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  unfold circlePoint
  dsimp only
  rcases h4 with hm | hm | hm | hm <;> simp only [hm]
  · refine ⟨hden_pos, ?_, ?_⟩
    · rw [(hper (2 * α)).1, hm]; simpa [zero_mul, zero_add] using hc0
    · rw [(hper (2 * α)).2, hm]; simpa [zero_mul, zero_add] using hs0
  · refine ⟨hden_pos, ?_, ?_⟩
    · rw [(hper (2 * α)).1, hm]; simp only [Nat.cast_one, one_mul, add_comm (Real.pi / 2), Real.cos_add_pi_div_two]
      rw [Int.cast_neg, neg_div, hs0]
    · rw [(hper (2 * α)).2, hm]; simp only [Nat.cast_one, one_mul, add_comm (Real.pi / 2), Real.sin_add_pi_div_two]
      exact hc0
  · refine ⟨hden_pos, ?_, ?_⟩
    · rw [(hper (2 * α)).1, hm]
      rw [show ((2 : Nat) : ℝ) * (Real.pi / 2) + 2 * α = 2 * α + Real.pi by push_cast; ring, Real.cos_add_pi]
      rw [Int.cast_neg, neg_div, hc0]
    · rw [(hper (2 * α)).2, hm]
      rw [show ((2 : Nat) : ℝ) * (Real.pi / 2) + 2 * α = 2 * α + Real.pi by push_cast; ring, Real.sin_add_pi]
      rw [Int.cast_neg, neg_div, hs0]
  · refine ⟨hden_pos, ?_, ?_⟩
    · rw [(hper (2 * α)).1, hm]
      rw [show ((3 : Nat) : ℝ) * (Real.pi / 2) + 2 * α = (2 * α + Real.pi) + Real.pi / 2 by push_cast; ring,
        Real.cos_add_pi_div_two, Real.sin_add_pi, neg_neg]
      exact hs0
    · rw [(hper (2 * α)).2, hm]
      rw [show ((3 : Nat) : ℝ) * (Real.pi / 2) + 2 * α = (2 * α + Real.pi) + Real.pi / 2 by push_cast; ring,
        Real.sin_add_pi_div_two, Real.cos_add_pi]
      rw [Int.cast_neg, neg_div, hc0]

lemma gridPoint_cos_sin {tanFn : Nat → Nat} (j : Nat) :
    let (ux, uy, den) := gridPoint tanFn j
    (0 : ℝ) < (den : ℝ) ∧
    (ux : ℝ) / (den : ℝ) = Real.cos (gridAngle tanFn j) ∧
    (uy : ℝ) / (den : ℝ) = Real.sin (gridAngle tanFn j) := by
  unfold gridPoint
  have h := circlePoint_cos_sin ((j % 360) / 90) (tanFn ((j % 360) % 90))
  have hmod90 : (j % 360) % 90 = j % 90 := by omega
  have hq : ∃ k : Nat, j / 90 = 4 * k + (j % 360) / 90 := ⟨j / 360, by omega⟩
  rcases hq with ⟨k, hqk⟩
  have harg : gridAngle tanFn j =
      ((((j % 360) / 90 : Nat) : ℝ) * (Real.pi / 2) + 2 * Real.arctan ((tanFn ((j % 360) % 90) : ℝ) / 10000)) +
      (k : ℕ) * (2 * Real.pi) := by
    unfold gridAngle; rw [hqk, hmod90]; push_cast; ring
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  exact h


noncomputable def arcMinorantFn (m : MinorantBound) (conj : Bool) (cx cy : Int)
    (a2 u3 v3 : ℝ) (θ : ℝ) : ℝ :=
  let sd := if conj then -m.sd else m.sd
  let q2 := if conj then -m.q2 else m.q2
  let q3 := if conj then -m.q3 else m.q3
  qVal m.e0 +
  (qVal m.p2 * Real.cos (2 * θ) + qVal q2 * Real.sin (2 * θ)) * a2 +
  (qVal m.p3 * Real.cos (3 * θ) + qVal q3 * Real.sin (3 * θ)) * u3 +
  (-qVal m.p3 * Real.sin (3 * θ) + qVal q3 * Real.cos (3 * θ)) * v3 -
  ((cx : ℝ) / (cDen : ℝ) * (qVal m.cd * Real.cos θ - qVal sd * Real.sin θ) +
   (cy : ℝ) / (cDen : ℝ) * (qVal m.cd * Real.sin θ + qVal sd * Real.cos θ))

lemma arcMinorantFn_le_norm {bkList : List Nat} (hbk : checkCauchyList bkList = true)
    {K : Nat} {cd sd0 : Int} {ptsBlks : List (List DualSample)} {m : MinorantBound}
    (hmin : checkMinorant bkList K cd sd0 ptsBlks m = true)
    (conj : Bool) (cx cy : Int)
    {F : ℂ → ℂ} (hF : InBlochClass F)
    (ha2im : (taylorCoeff (deriv F) 2).im = 0)
    (ha3le : ‖taylorCoeff (deriv F) 3‖ ≤ 331 / 100) (θ : ℝ) :
    let c : ℂ := ((cx : ℝ) / (cDen : ℝ)) + ((cy : ℝ) / (cDen : ℝ)) * I
    arcMinorantFn m conj cx cy (taylorCoeff (deriv F) 2).re
      (taylorCoeff (deriv F) 3).re (taylorCoeff (deriv F) 3).im θ ≤
      ‖F (((1 / Real.sqrt 3 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) - c‖ := by
  intro c
  set uθ : ℂ := Complex.exp ((θ : ℂ) * I)
  have huθ_norm : ‖uθ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  set dir0 : ℂ := ⟨qVal m.cd, -qVal m.sd⟩
  have hexp2 : uθ ^ 2 = (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * I := by
    simp only [uθ, ← Complex.exp_nat_mul]
    rw [show (2 : ℕ) * ((θ : ℂ) * I) = (((2 * θ : ℝ) : ℂ) * I) by push_cast; ring]
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I ((2 * θ : ℝ) : ℂ)
  have hexp3 : uθ ^ 3 = (Real.cos (3 * θ) : ℂ) + (Real.sin (3 * θ) : ℂ) * I := by
    simp only [uθ, ← Complex.exp_nat_mul]
    rw [show (3 : ℕ) * ((θ : ℂ) * I) = (((3 * θ : ℝ) : ℂ) * I) by push_cast; ring]
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I ((3 * θ : ℝ) : ℂ)
  have hexp1 : uθ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (θ : ℂ)
  cases conj with
  | false =>
    obtain ⟨hG_B, _, hG_c⟩ := bloch_rotate hF θ
    set G : ℂ → ℂ := fun w => starRingEnd ℂ uθ * F (uθ * w)
    have hGa3 : ‖taylorCoeff (deriv G) 3‖ ≤ 331 / 100 := by
      rw [hG_c 3, norm_mul, norm_pow, huθ_norm, one_pow, one_mul]; exact ha3le
    obtain ⟨_, _, hdir_le, _, _, hms⟩ := checkMinorant_sound hbk hmin hG_B hGa3
    have hdir0_norm : ‖dir0‖ ≤ 1 := by
      have heq : ‖dir0‖ = ‖(⟨qVal m.cd, qVal m.sd⟩ : ℂ)‖ := by
        have hsq : ‖dir0‖ ^ 2 = ‖(⟨qVal m.cd, qVal m.sd⟩ : ℂ)‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; ring
        nlinarith [norm_nonneg dir0, norm_nonneg (⟨qVal m.cd, qVal m.sd⟩ : ℂ)]
      rw [heq]; exact hdir_le
    have hnorm : (dir0 * (starRingEnd ℂ uθ * (F (uθ * ((1 / Real.sqrt 3 : ℝ) : ℂ)) - c))).re ≤
        ‖F (((1 / Real.sqrt 3 : ℝ) : ℂ) * uθ) - c‖ := by
      rw [mul_comm uθ]
      calc _ ≤ ‖dir0 * (starRingEnd ℂ uθ * (F (((1 / Real.sqrt 3 : ℝ) : ℂ) * uθ) - c))‖ := Complex.re_le_norm _
        _ = ‖dir0‖ * (‖starRingEnd ℂ uθ‖ * ‖F (((1 / Real.sqrt 3 : ℝ) : ℂ) * uθ) - c‖) := by rw [norm_mul, norm_mul]
        _ ≤ 1 * (1 * ‖F (((1 / Real.sqrt 3 : ℝ) : ℂ) * uθ) - c‖) := by
            rw [Complex.norm_conj, huθ_norm]
            exact mul_le_mul_of_nonneg_right hdir0_norm (by positivity)
        _ = _ := by ring
    have hsub : (dir0 * (starRingEnd ℂ uθ * (F (uθ * ((1 / Real.sqrt 3 : ℝ) : ℂ)) - c))).re =
        (dir0 * G ((1 / Real.sqrt 3 : ℝ) : ℂ)).re - (dir0 * (starRingEnd ℂ uθ * c)).re := by
      simp only [G]; rw [← Complex.sub_re]; congr 1; ring
    have hcterm : (dir0 * (starRingEnd ℂ uθ * c)).re =
        (cx : ℝ) / (cDen : ℝ) * (qVal m.cd * Real.cos θ - qVal m.sd * Real.sin θ) +
        (cy : ℝ) / (cDen : ℝ) * (qVal m.cd * Real.sin θ + qVal m.sd * Real.cos θ) := by
      have hc_eq : c = ⟨(cx : ℝ) / (cDen : ℝ), (cy : ℝ) / (cDen : ℝ)⟩ := by apply Complex.ext <;> simp [c]
      rw [hc_eq]
      simp only [dir0, hexp1, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
      ring
    have ha2eq : qVal m.p2 * (taylorCoeff (deriv G) 2).re + qVal m.q2 * (taylorCoeff (deriv G) 2).im =
        (qVal m.p2 * Real.cos (2 * θ) + qVal m.q2 * Real.sin (2 * θ)) * (taylorCoeff (deriv F) 2).re := by
      rw [hG_c 2, hexp2]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, ha2im]
      ring
    have ha3eq : qVal m.p3 * (taylorCoeff (deriv G) 3).re + qVal m.q3 * (taylorCoeff (deriv G) 3).im =
        (qVal m.p3 * Real.cos (3 * θ) + qVal m.q3 * Real.sin (3 * θ)) * (taylorCoeff (deriv F) 3).re +
        (-qVal m.p3 * Real.sin (3 * θ) + qVal m.q3 * Real.cos (3 * θ)) * (taylorCoeff (deriv F) 3).im := by
      rw [hG_c 3, hexp3]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    simp only [arcMinorantFn, Bool.false_eq_true, ↓reduceIte]
    have hr0_c : ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / Real.sqrt 3 : ℂ) := by simp
    have hms' : qVal m.e0 + (qVal m.p2 * (taylorCoeff (deriv G) 2).re + qVal m.q2 * (taylorCoeff (deriv G) 2).im) +
        (qVal m.p3 * (taylorCoeff (deriv G) 3).re + qVal m.q3 * (taylorCoeff (deriv G) 3).im) ≤
        (dir0 * G ((1 / Real.sqrt 3 : ℝ) : ℂ)).re := by
      rw [hr0_c]; exact hms
    linarith
  | true =>
    obtain ⟨hG1_B, _, hG1_c⟩ := bloch_rotate hF θ
    set G1 : ℂ → ℂ := fun w => starRingEnd ℂ uθ * F (uθ * w)
    obtain ⟨hG2_B, _, hG2_c⟩ := bloch_conjugate hG1_B
    set G2 : ℂ → ℂ := fun w => starRingEnd ℂ (G1 (starRingEnd ℂ w))
    have hG2a3 : ‖taylorCoeff (deriv G2) 3‖ ≤ 331 / 100 := by
      rw [hG2_c 3, hG1_c 3, Complex.norm_conj, norm_mul, norm_pow, huθ_norm, one_pow, one_mul]; exact ha3le
    obtain ⟨_, _, hdir_le, _, _, hms⟩ := checkMinorant_sound hbk hmin hG2_B hG2a3
    have hdir0_norm : ‖dir0‖ ≤ 1 := by
      have heq : ‖dir0‖ = ‖(⟨qVal m.cd, qVal m.sd⟩ : ℂ)‖ := by
        have hsq : ‖dir0‖ ^ 2 = ‖(⟨qVal m.cd, qVal m.sd⟩ : ℂ)‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; ring
        nlinarith [norm_nonneg dir0, norm_nonneg (⟨qVal m.cd, qVal m.sd⟩ : ℂ)]
      rw [heq]; exact hdir_le
    have hG2_val : G2 ((1 / Real.sqrt 3 : ℝ) : ℂ) =
        uθ * starRingEnd ℂ (F (((1 / Real.sqrt 3 : ℝ) : ℂ) * uθ)) := by
      simp only [G2, G1, Complex.conj_ofReal, map_mul, starRingEnd_self_apply, mul_comm uθ]
    have hnorm : (dir0 * (uθ * starRingEnd ℂ (F (((1 / Real.sqrt 3 : ℝ) : ℂ) * uθ) - c))).re ≤
        ‖F (((1 / Real.sqrt 3 : ℝ) : ℂ) * uθ) - c‖ := by
      calc _ ≤ ‖dir0 * (uθ * starRingEnd ℂ (F (((1 / Real.sqrt 3 : ℝ) : ℂ) * uθ) - c))‖ := Complex.re_le_norm _
        _ = ‖dir0‖ * (‖uθ‖ * ‖starRingEnd ℂ (F (((1 / Real.sqrt 3 : ℝ) : ℂ) * uθ) - c)‖) := by rw [norm_mul, norm_mul]
        _ ≤ 1 * (1 * ‖F (((1 / Real.sqrt 3 : ℝ) : ℂ) * uθ) - c‖) := by
            rw [huθ_norm, Complex.norm_conj]
            exact mul_le_mul_of_nonneg_right hdir0_norm (by positivity)
        _ = _ := by ring
    have hsub : (dir0 * (uθ * starRingEnd ℂ (F (((1 / Real.sqrt 3 : ℝ) : ℂ) * uθ) - c))).re =
        (dir0 * G2 ((1 / Real.sqrt 3 : ℝ) : ℂ)).re - (dir0 * (uθ * starRingEnd ℂ c)).re := by
      rw [hG2_val, ← Complex.sub_re]; congr 1; simp only [map_sub]; ring
    have hcterm : (dir0 * (uθ * starRingEnd ℂ c)).re =
        (cx : ℝ) / (cDen : ℝ) * (qVal m.cd * Real.cos θ - qVal (-m.sd) * Real.sin θ) +
        (cy : ℝ) / (cDen : ℝ) * (qVal m.cd * Real.sin θ + qVal (-m.sd) * Real.cos θ) := by
      have hc_eq : c = ⟨(cx : ℝ) / (cDen : ℝ), (cy : ℝ) / (cDen : ℝ)⟩ := by apply Complex.ext <;> simp [c]
      rw [hc_eq]
      simp only [dir0, hexp1, qVal, Complex.conj_re, Complex.conj_im,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Int.cast_neg]
      ring
    have ha2eq : qVal m.p2 * (taylorCoeff (deriv G2) 2).re + qVal m.q2 * (taylorCoeff (deriv G2) 2).im =
        (qVal m.p2 * Real.cos (2 * θ) + qVal (-m.q2) * Real.sin (2 * θ)) * (taylorCoeff (deriv F) 2).re := by
      rw [hG2_c 2, hG1_c 2, hexp2]
      simp only [qVal, Int.cast_neg, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, ha2im]
      ring
    have ha3eq : qVal m.p3 * (taylorCoeff (deriv G2) 3).re + qVal m.q3 * (taylorCoeff (deriv G2) 3).im =
        (qVal m.p3 * Real.cos (3 * θ) + qVal (-m.q3) * Real.sin (3 * θ)) * (taylorCoeff (deriv F) 3).re +
        (-qVal m.p3 * Real.sin (3 * θ) + qVal (-m.q3) * Real.cos (3 * θ)) * (taylorCoeff (deriv F) 3).im := by
      rw [hG2_c 3, hG1_c 3, hexp3]
      simp only [qVal, Int.cast_neg, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    simp only [arcMinorantFn, ↓reduceIte]
    have hr0_c : ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / Real.sqrt 3 : ℂ) := by simp
    have hms' : qVal m.e0 + (qVal m.p2 * (taylorCoeff (deriv G2) 2).re + qVal m.q2 * (taylorCoeff (deriv G2) 2).im) +
        (qVal m.p3 * (taylorCoeff (deriv G2) 3).re + qVal m.q3 * (taylorCoeff (deriv G2) 3).im) ≤
        (dir0 * G2 ((1 / Real.sqrt 3 : ℝ) : ℂ)).re := by
      rw [hr0_c]; exact hms
    linarith

private lemma trig_ab_hasDerivAt (k A B θ : ℝ) :
    HasDerivAt (fun t : ℝ => A * Real.cos (k * t) + B * Real.sin (k * t))
      (k * (-A * Real.sin (k * θ) + B * Real.cos (k * θ))) θ := by
  have hk : HasDerivAt (fun t : ℝ => k * t) k θ := by simpa using (hasDerivAt_id θ).const_mul k
  have hc := (Real.hasDerivAt_cos (k * θ)).comp θ hk
  have hs := (Real.hasDerivAt_sin (k * θ)).comp θ hk
  have hval : A * (-Real.sin (k * θ) * k) + B * (Real.cos (k * θ) * k) =
      k * (-A * Real.sin (k * θ) + B * Real.cos (k * θ)) := by ring
  exact hval ▸ (hc.const_mul A).fun_add (hs.const_mul B)

private lemma trig_cs_abs_le (A B φ : ℝ) :
    |A * Real.cos φ + B * Real.sin φ| ≤ Real.sqrt (A ^ 2 + B ^ 2) := by
  have hsq : (A * Real.cos φ + B * Real.sin φ) ^ 2 ≤ A ^ 2 + B ^ 2 := by
    have h1 : (A * Real.cos φ + B * Real.sin φ) ^ 2 + (A * Real.sin φ - B * Real.cos φ) ^ 2 =
        (A ^ 2 + B ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    rw [Real.cos_sq_add_sin_sq, mul_one] at h1
    nlinarith [sq_nonneg (A * Real.sin φ - B * Real.cos φ)]
  have hrt : Real.sqrt (A ^ 2 + B ^ 2) ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
  rw [abs_le]; constructor <;> nlinarith [Real.sqrt_nonneg (A ^ 2 + B ^ 2)]

private lemma trig_harmonic_contDiff_and_dd (e0 A1 B1 A2 B2 A3 B3 : ℝ) :
    let f : ℝ → ℝ := fun θ => e0 + (A2 * Real.cos (2 * θ) + B2 * Real.sin (2 * θ)) +
      (A3 * Real.cos (3 * θ) + B3 * Real.sin (3 * θ)) - (A1 * Real.cos θ + B1 * Real.sin θ)
    ContDiff ℝ 2 f ∧
    ∀ θ : ℝ, deriv (deriv f) θ =
      -4 * (A2 * Real.cos (2 * θ) + B2 * Real.sin (2 * θ)) +
      -9 * (A3 * Real.cos (3 * θ) + B3 * Real.sin (3 * θ)) +
      (A1 * Real.cos θ + B1 * Real.sin θ) := by
  intro f
  have htrig_cd : ∀ (k : ℝ), ContDiff ℝ 2 (fun θ : ℝ => Real.cos (k * θ)) ∧
      ContDiff ℝ 2 (fun θ : ℝ => Real.sin (k * θ)) := fun k =>
    ⟨Real.contDiff_cos.comp (contDiff_const.mul contDiff_id),
     Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)⟩
  have hcd : ContDiff ℝ 2 f :=
    (((contDiff_const.add ((contDiff_const.mul (htrig_cd 2).1).add (contDiff_const.mul (htrig_cd 2).2))).add
      ((contDiff_const.mul (htrig_cd 3).1).add (contDiff_const.mul (htrig_cd 3).2))).sub
      ((contDiff_const.mul Real.contDiff_cos).add (contDiff_const.mul Real.contDiff_sin)))
  have hd1 : ∀ θ : ℝ, deriv f θ =
      (2 * (-A2 * Real.sin (2 * θ) + B2 * Real.cos (2 * θ))) +
      (3 * (-A3 * Real.sin (3 * θ) + B3 * Real.cos (3 * θ))) -
      (-A1 * Real.sin θ + B1 * Real.cos θ) := by
    intro θ
    have h1 := trig_ab_hasDerivAt 1 A1 B1 θ; simp only [one_mul] at h1
    have h2 := trig_ab_hasDerivAt 2 A2 B2 θ
    have h3 := trig_ab_hasDerivAt 3 A3 B3 θ
    simpa [f, zero_add] using ((((hasDerivAt_const θ e0).fun_add h2).fun_add h3).fun_sub h1).deriv
  refine ⟨hcd, fun θ => ?_⟩
  have heq : deriv f = fun t : ℝ =>
      (2 * B2 * Real.cos (2 * t) + (-2 * A2) * Real.sin (2 * t)) +
      (3 * B3 * Real.cos (3 * t) + (-3 * A3) * Real.sin (3 * t)) -
      (B1 * Real.cos (1 * t) + (-A1) * Real.sin (1 * t)) := by
    ext t; rw [hd1 t]; simp only [one_mul]; ring
  rw [heq]
  have h1 := trig_ab_hasDerivAt 1 B1 (-A1) θ
  have h2 := trig_ab_hasDerivAt 2 (2 * B2) (-2 * A2) θ
  have h3 := trig_ab_hasDerivAt 3 (3 * B3) (-3 * A3) θ
  convert ((h2.fun_add h3).fun_sub h1).deriv using 1; simp only [one_mul]; ring

private lemma scaled_coeff_dd_bound (k : Nat) (p q : Int) (conj : Bool) (pn aMaxQ : Nat) (u v : ℝ)
    (hp : ‖(⟨qVal p, qVal q⟩ : ℂ)‖ ≤ (pn : ℝ) / (Q_NAT : ℝ))
    (ha : Real.sqrt (u ^ 2 + v ^ 2) ≤ (aMaxQ : ℝ) / (Q_NAT : ℝ)) :
    let q' := if conj then -q else q
    (k : ℝ) * Real.sqrt ((qVal p * u + qVal q' * v) ^ 2 + (qVal q' * u - qVal p * v) ^ 2) ≤
      (divCeilNat (k * aMaxQ * pn) Q_NAT : ℝ) / (Q_NAT : ℝ) := by
  intro q'
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  have hq_sq : qVal q' ^ 2 = qVal q ^ 2 := by
    cases conj
    · simp [q']
    · simp [q', qVal]; ring
  have hpn : qVal p ^ 2 + qVal q' ^ 2 ≤ ((pn : ℝ) / (Q_NAT : ℝ)) ^ 2 := by
    rw [hq_sq]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hp 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h1; linarith
  have hsq : (qVal p * u + qVal q' * v) ^ 2 + (qVal q' * u - qVal p * v) ^ 2 ≤
      (((aMaxQ : ℝ) / (Q_NAT : ℝ)) * ((pn : ℝ) / (Q_NAT : ℝ))) ^ 2 := by
    have h1 : (qVal p * u + qVal q' * v) ^ 2 + (qVal q' * u - qVal p * v) ^ 2 =
        (qVal p ^ 2 + qVal q' ^ 2) * (u ^ 2 + v ^ 2) := by ring
    have hau : u ^ 2 + v ^ 2 ≤ ((aMaxQ : ℝ) / (Q_NAT : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [h1, mul_pow, mul_comm (((aMaxQ : ℝ) / (Q_NAT : ℝ)) ^ 2)]
    exact mul_le_mul hpn hau (by positivity) (sq_nonneg _)
  have hrt : Real.sqrt ((qVal p * u + qVal q' * v) ^ 2 + (qVal q' * u - qVal p * v) ^ 2) ≤
      ((aMaxQ : ℝ) / (Q_NAT : ℝ)) * ((pn : ℝ) / (Q_NAT : ℝ)) := by
    calc _ ≤ Real.sqrt ((((aMaxQ : ℝ) / (Q_NAT : ℝ)) * ((pn : ℝ) / (Q_NAT : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = _ := Real.sqrt_sq (by positivity)
  have hceil := divCeilNat_spec (k * aMaxQ * pn) Q_NAT (by unfold Q_NAT; decide)
  have h2 : (k : ℝ) * (((aMaxQ : ℝ) / (Q_NAT : ℝ)) * ((pn : ℝ) / (Q_NAT : ℝ))) ≤
      (divCeilNat (k * aMaxQ * pn) Q_NAT : ℝ) / (Q_NAT : ℝ) := by
    rw [show (k : ℝ) * (((aMaxQ : ℝ) / (Q_NAT : ℝ)) * ((pn : ℝ) / (Q_NAT : ℝ))) =
        ((k : ℝ) * (aMaxQ : ℝ) * (pn : ℝ)) / ((Q_NAT : ℝ) * (Q_NAT : ℝ)) by ring]
    rw [div_le_div_iff₀ (mul_pos hQ hQ) hQ]
    have hcr : (k : ℝ) * (aMaxQ : ℝ) * (pn : ℝ) ≤ (divCeilNat (k * aMaxQ * pn) Q_NAT : ℝ) * (Q_NAT : ℝ) := by
      simpa [Nat.cast_mul] using hceil
    linarith only [mul_le_mul_of_nonneg_right hcr hQ.le]
  have hmul := mul_le_mul_of_nonneg_left hrt (Nat.cast_nonneg (α := ℝ) k)
  exact le_trans hmul h2

lemma arcMinorantFn_contDiff_and_dd (m : MinorantBound) (conj : Bool) (cx cy : Int) (a2 u3 v3 : ℝ)
    (hdir : ‖(⟨qVal m.cd, qVal m.sd⟩ : ℂ)‖ ≤ 1)
    (hp2n : ‖(⟨qVal m.p2, qVal m.q2⟩ : ℂ)‖ ≤ (m.p2n : ℝ) / (Q_NAT : ℝ))
    (hp3n : ‖(⟨qVal m.p3, qVal m.q3⟩ : ℂ)‖ ≤ (m.p3n : ℝ) / (Q_NAT : ℝ))
    {a2MaxQ a3MaxQ cNormQ : Nat}
    (ha2b : |a2| ≤ (a2MaxQ : ℝ) / (Q_NAT : ℝ))
    (ha3b : Real.sqrt (u3 ^ 2 + v3 ^ 2) ≤ (a3MaxQ : ℝ) / (Q_NAT : ℝ))
    (hcb : Real.sqrt (((cx : ℝ) / (cDen : ℝ)) ^ 2 + ((cy : ℝ) / (cDen : ℝ)) ^ 2) ≤ (cNormQ : ℝ) / (Q_NAT : ℝ)) :
    ContDiff ℝ 2 (arcMinorantFn m conj cx cy a2 u3 v3) ∧
    ∀ θ : ℝ, |deriv (deriv (arcMinorantFn m conj cx cy a2 u3 v3)) θ| ≤
      ((cNormQ + divCeilNat (4 * a2MaxQ * m.p2n) Q_NAT + divCeilNat (9 * a3MaxQ * m.p3n) Q_NAT : Nat) : ℝ) /
        (Q_NAT : ℝ) := by
  set sd := if conj then -m.sd else m.sd
  set q2 := if conj then -m.q2 else m.q2
  set q3 := if conj then -m.q3 else m.q3
  set A1 : ℝ := (cx : ℝ) / (cDen : ℝ) * qVal m.cd + (cy : ℝ) / (cDen : ℝ) * qVal sd
  set B1 : ℝ := -(cx : ℝ) / (cDen : ℝ) * qVal sd + (cy : ℝ) / (cDen : ℝ) * qVal m.cd
  set A2 : ℝ := qVal m.p2 * a2
  set B2 : ℝ := qVal q2 * a2
  set A3 : ℝ := qVal m.p3 * u3 + qVal q3 * v3
  set B3 : ℝ := qVal q3 * u3 - qVal m.p3 * v3
  have hfn_eq : arcMinorantFn m conj cx cy a2 u3 v3 =
      fun θ : ℝ => qVal m.e0 + (A2 * Real.cos (2 * θ) + B2 * Real.sin (2 * θ)) +
        (A3 * Real.cos (3 * θ) + B3 * Real.sin (3 * θ)) -
        (A1 * Real.cos θ + B1 * Real.sin θ) := by
    ext θ; simp only [arcMinorantFn, A1, B1, A2, B2, A3, B3, sd, q2, q3]; ring
  obtain ⟨hcd, hd2⟩ := trig_harmonic_contDiff_and_dd (qVal m.e0) A1 B1 A2 B2 A3 B3
  have hAB1 : Real.sqrt (A1 ^ 2 + B1 ^ 2) ≤ (cNormQ : ℝ) / (Q_NAT : ℝ) := by
    have hsq : A1 ^ 2 + B1 ^ 2 =
        (((cx : ℝ) / (cDen : ℝ)) ^ 2 + ((cy : ℝ) / (cDen : ℝ)) ^ 2) * (qVal m.cd ^ 2 + qVal sd ^ 2) := by
      simp only [A1, B1]; ring
    have hdir1 : qVal m.cd ^ 2 + qVal sd ^ 2 ≤ 1 := by
      have hsd_sq : qVal sd ^ 2 = qVal m.sd ^ 2 := by
        cases conj
        · simp [sd]
        · simp [sd, qVal]; ring
      rw [hsd_sq]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hdir 2
      rw [Complex.sq_norm, Complex.normSq_apply] at h1; linarith
    have hle : A1 ^ 2 + B1 ^ 2 ≤ ((cx : ℝ) / (cDen : ℝ)) ^ 2 + ((cy : ℝ) / (cDen : ℝ)) ^ 2 := by
      rw [hsq]; nlinarith [sq_nonneg ((cx : ℝ) / (cDen : ℝ)), sq_nonneg ((cy : ℝ) / (cDen : ℝ))]
    exact le_trans (Real.sqrt_le_sqrt hle) hcb
  have hAB2 : 4 * Real.sqrt (A2 ^ 2 + B2 ^ 2) ≤ (divCeilNat (4 * a2MaxQ * m.p2n) Q_NAT : ℝ) / (Q_NAT : ℝ) := by
    have h := scaled_coeff_dd_bound 4 m.p2 m.q2 conj m.p2n a2MaxQ a2 0 hp2n
      (by simpa [Real.sqrt_sq_eq_abs] using ha2b)
    simpa [A2, B2, q2] using h
  have hAB3 : 9 * Real.sqrt (A3 ^ 2 + B3 ^ 2) ≤ (divCeilNat (9 * a3MaxQ * m.p3n) Q_NAT : ℝ) / (Q_NAT : ℝ) := by
    have h := scaled_coeff_dd_bound 9 m.p3 m.q3 conj m.p3n a3MaxQ u3 v3 hp3n ha3b
    simpa [A3, B3, q3] using h
  refine ⟨hfn_eq ▸ hcd, fun θ => ?_⟩
  rw [hfn_eq, hd2 θ]
  have htri : |-4 * (A2 * Real.cos (2 * θ) + B2 * Real.sin (2 * θ)) +
      -9 * (A3 * Real.cos (3 * θ) + B3 * Real.sin (3 * θ)) +
      (A1 * Real.cos θ + B1 * Real.sin θ)| ≤
      4 * |A2 * Real.cos (2 * θ) + B2 * Real.sin (2 * θ)| +
      9 * |A3 * Real.cos (3 * θ) + B3 * Real.sin (3 * θ)| +
      |A1 * Real.cos θ + B1 * Real.sin θ| := by
    have h1 := abs_add_le (-4 * (A2 * Real.cos (2 * θ) + B2 * Real.sin (2 * θ)) +
      -9 * (A3 * Real.cos (3 * θ) + B3 * Real.sin (3 * θ))) (A1 * Real.cos θ + B1 * Real.sin θ)
    have h2 := abs_add_le (-4 * (A2 * Real.cos (2 * θ) + B2 * Real.sin (2 * θ)))
      (-9 * (A3 * Real.cos (3 * θ) + B3 * Real.sin (3 * θ)))
    rw [abs_mul, abs_mul] at h2
    have h4 : |(-4 : ℝ)| = 4 := by norm_num
    have h9 : |(-9 : ℝ)| = 9 := by norm_num
    rw [h4, h9] at h2
    linarith
  push_cast; rw [add_div, add_div]
  linarith [trig_cs_abs_le A1 B1 θ, trig_cs_abs_le A2 B2 (2 * θ), trig_cs_abs_le A3 B3 (3 * θ)]

lemma scaleS_bounds (num dn : Int) (hdn : 0 < dn) :
    let sc := if num ≥ 0 then (num * S_INT) / dn else -(((-num) * S_INT + dn - 1) / dn)
    (sc : ℝ) ≤ (num : ℝ) * (S_NAT : ℝ) / (dn : ℝ) ∧
    (num : ℝ) * (S_NAT : ℝ) / (dn : ℝ) < (sc : ℝ) + 1 := by
  intro sc
  have hdn_r : (0 : ℝ) < (dn : ℝ) := by exact_mod_cast hdn
  by_cases h0 : num ≥ 0
  · simp only [sc, h0, ↓reduceIte]
    have hmod_nn := Int.emod_nonneg (num * S_INT) (ne_of_gt hdn)
    have hmod_lt := Int.emod_lt_of_pos (num * S_INT) hdn
    have hed := Int.ediv_mul_add_emod (num * S_INT) dn
    have hcomm : dn * ((num * S_INT) / dn) = ((num * S_INT) / dn) * dn := mul_comm _ _
    have h1 : (((num * S_INT) / dn : Int) : ℝ) * (dn : ℝ) ≤ (num : ℝ) * (S_NAT : ℝ) := by
      rw [← S_INT_eq_S_NAT]; exact_mod_cast (show ((num * S_INT) / dn) * dn ≤ num * S_INT by linarith)
    have h2 : (num : ℝ) * (S_NAT : ℝ) < ((((num * S_INT) / dn : Int) : ℝ) + 1) * (dn : ℝ) := by
      rw [← S_INT_eq_S_NAT]; exact_mod_cast (show num * S_INT < ((num * S_INT) / dn + 1) * dn by linarith)
    exact ⟨(le_div_iff₀ hdn_r).mpr h1, (div_lt_iff₀ hdn_r).mpr h2⟩
  · simp only [sc, h0, ↓reduceIte, Int.cast_neg]
    set a := (-num) * S_INT + dn - 1
    have hmod_nn := Int.emod_nonneg a (ne_of_gt hdn)
    have hmod_lt := Int.emod_lt_of_pos a hdn
    have hed := Int.ediv_mul_add_emod a dn
    have hcomm : dn * (a / dn) = (a / dn) * dn := mul_comm _ _
    have h1 : -((a / dn : Int) : ℝ) * (dn : ℝ) ≤ (num : ℝ) * (S_NAT : ℝ) := by
      rw [← S_INT_eq_S_NAT]
      have : (-num) * S_INT ≤ (a / dn) * dn := by linarith
      have hr : (-(num : ℝ)) * (S_INT : ℝ) ≤ ((a / dn : Int) : ℝ) * (dn : ℝ) := by exact_mod_cast this
      linarith
    have h2 : (num : ℝ) * (S_NAT : ℝ) < (-((a / dn : Int) : ℝ) + 1) * (dn : ℝ) := by
      rw [← S_INT_eq_S_NAT]
      have : (a / dn) * dn < (-num) * S_INT + dn := by linarith
      have hr : ((a / dn : Int) : ℝ) * (dn : ℝ) < (-(num : ℝ)) * (S_INT : ℝ) + (dn : ℝ) := by exact_mod_cast this
      linarith
    exact ⟨(le_div_iff₀ hdn_r).mpr h1, (div_lt_iff₀ hdn_r).mpr h2⟩

private lemma scaleS_approx (num dn : Int) (hd : 0 < dn) (v : ℝ)
    (hv : (num : ℝ) / (dn : ℝ) = v) :
    let sc := if num ≥ 0 then (num * S_INT) / dn else -(((-num) * S_INT + dn - 1) / dn)
    |(sc : ℝ) / (S_NAT : ℝ) - v| ≤ 1 / (S_NAT : ℝ) := by
  intro sc
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  have hb := scaleS_bounds num dn hd
  have heq : (num : ℝ) * (S_NAT : ℝ) / (dn : ℝ) = v * (S_NAT : ℝ) := by rw [← hv]; ring
  rw [heq] at hb
  rw [abs_le]
  have h1 : (sc : ℝ) / (S_NAT : ℝ) ≤ v := (div_le_iff₀ hS).mpr hb.1
  have h2 : v - 1 / (S_NAT : ℝ) < (sc : ℝ) / (S_NAT : ℝ) := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hS]; linarith [hb.2]
  constructor <;> linarith

private lemma linComb_qVal_err (a b x y : Int) (vx vy : ℝ)
    (hab : a.natAbs + b.natAbs ≤ S_NAT)
    (hx : |(x : ℝ) / (S_NAT : ℝ) - vx| ≤ 1 / (S_NAT : ℝ))
    (hy : |(y : ℝ) / (S_NAT : ℝ) - vy| ≤ 1 / (S_NAT : ℝ)) :
    |qVal (divPow2Floor (a * x + b * y) S_NAT) - (qVal a * vx + qVal b * vy)| ≤ 2 / (Q_NAT : ℝ) := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  have hSpos : 0 < S_NAT := by unfold S_NAT; decide
  have hfl := divPow2Floor_abs_err (a * x + b * y) S_NAT hSpos
  have h1 : |((a * x + b * y : Int) : ℝ) / (S_NAT : ℝ) - ((a : ℝ) * vx + (b : ℝ) * vy)| ≤ 1 := by
    have hsp : ((a * x + b * y : Int) : ℝ) / (S_NAT : ℝ) - ((a : ℝ) * vx + (b : ℝ) * vy) =
        (a : ℝ) * ((x : ℝ) / (S_NAT : ℝ) - vx) + (b : ℝ) * ((y : ℝ) / (S_NAT : ℝ) - vy) := by push_cast; ring
    rw [hsp]
    have htri := abs_add_le ((a : ℝ) * ((x : ℝ) / (S_NAT : ℝ) - vx)) ((b : ℝ) * ((y : ℝ) / (S_NAT : ℝ) - vy))
    rw [abs_mul, abs_mul] at htri
    have hab_r : |(a : ℝ)| + |(b : ℝ)| ≤ (S_NAT : ℝ) := by
      rw [← natAbs_cast_real, ← natAbs_cast_real]; exact_mod_cast hab
    calc _ ≤ |(a : ℝ)| * (1 / (S_NAT : ℝ)) + |(b : ℝ)| * (1 / (S_NAT : ℝ)) := by
          have ha := mul_le_mul_of_nonneg_left hx (abs_nonneg (a : ℝ))
          have hb := mul_le_mul_of_nonneg_left hy (abs_nonneg (b : ℝ))
          linarith
      _ = (|(a : ℝ)| + |(b : ℝ)|) / (S_NAT : ℝ) := by ring
      _ ≤ (S_NAT : ℝ) / (S_NAT : ℝ) := div_le_div_of_nonneg_right hab_r hS.le
      _ = 1 := div_self hS.ne'
  have htot : |(divPow2Floor (a * x + b * y) S_NAT : ℝ) - ((a : ℝ) * vx + (b : ℝ) * vy)| ≤ 2 := by
    have hsp : (divPow2Floor (a * x + b * y) S_NAT : ℝ) - ((a : ℝ) * vx + (b : ℝ) * vy) =
        ((divPow2Floor (a * x + b * y) S_NAT : ℝ) - ((a * x + b * y : Int) : ℝ) / (S_NAT : ℝ)) +
        (((a * x + b * y : Int) : ℝ) / (S_NAT : ℝ) - ((a : ℝ) * vx + (b : ℝ) * vy)) := by ring
    rw [hsp]
    have htri2 := abs_add_le
      ((divPow2Floor (a * x + b * y) S_NAT : ℝ) - ((a * x + b * y : Int) : ℝ) / (S_NAT : ℝ))
      (((a * x + b * y : Int) : ℝ) / (S_NAT : ℝ) - ((a : ℝ) * vx + (b : ℝ) * vy))
    linarith
  unfold qVal
  have hdiv : (divPow2Floor (a * x + b * y) S_NAT : ℝ) / (Q_NAT : ℝ) -
      ((a : ℝ) / (Q_NAT : ℝ) * vx + (b : ℝ) / (Q_NAT : ℝ) * vy) =
      ((divPow2Floor (a * x + b * y) S_NAT : ℝ) - ((a : ℝ) * vx + (b : ℝ) * vy)) / (Q_NAT : ℝ) := by ring
  rw [hdiv, abs_div, abs_of_pos hQ]
  exact div_le_div_of_nonneg_right htot hQ.le

private lemma cTermHi_spec (cx cy ctd std : Int) (cd sd θ : ℝ)
    (hct_err : |qVal ctd - (cd * Real.cos θ - sd * Real.sin θ)| ≤ 3 / (Q_NAT : ℝ))
    (hst_err : |qVal std - (cd * Real.sin θ + sd * Real.cos θ)| ≤ 3 / (Q_NAT : ℝ)) :
    let cTermNum := cx * ctd + cy * std + 3 * (Int.ofNat cx.natAbs + Int.ofNat cy.natAbs)
    let cTermHi : Int := if cTermNum ≥ 0 then (cTermNum + cDen - 1) / cDen else -((-cTermNum) / cDen)
    (cx : ℝ) / (cDen : ℝ) * (cd * Real.cos θ - sd * Real.sin θ) +
      (cy : ℝ) / (cDen : ℝ) * (cd * Real.sin θ + sd * Real.cos θ) ≤ qVal cTermHi := by
  intro cTermNum cTermHi
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  have hcD : (0 : ℝ) < (cDen : ℝ) := cDen_pos_r
  have hcD_i : (0 : Int) < cDen := by unfold cDen; decide
  have hnum_ge : (cx : ℝ) * (cd * Real.cos θ - sd * Real.sin θ) +
      (cy : ℝ) * (cd * Real.sin θ + sd * Real.cos θ) ≤ (cTermNum : ℝ) / (Q_NAT : ℝ) := by
    have hx : (cx : ℝ) * ((cd * Real.cos θ - sd * Real.sin θ) - qVal ctd) ≤ |(cx : ℝ)| * (3 / (Q_NAT : ℝ)) := by
      calc _ ≤ |(cx : ℝ) * ((cd * Real.cos θ - sd * Real.sin θ) - qVal ctd)| := le_abs_self _
        _ = |(cx : ℝ)| * |qVal ctd - (cd * Real.cos θ - sd * Real.sin θ)| := by rw [abs_mul, abs_sub_comm]
        _ ≤ |(cx : ℝ)| * (3 / (Q_NAT : ℝ)) := mul_le_mul_of_nonneg_left hct_err (abs_nonneg _)
    have hy : (cy : ℝ) * ((cd * Real.sin θ + sd * Real.cos θ) - qVal std) ≤ |(cy : ℝ)| * (3 / (Q_NAT : ℝ)) := by
      calc _ ≤ |(cy : ℝ) * ((cd * Real.sin θ + sd * Real.cos θ) - qVal std)| := le_abs_self _
        _ = |(cy : ℝ)| * |qVal std - (cd * Real.sin θ + sd * Real.cos θ)| := by rw [abs_mul, abs_sub_comm]
        _ ≤ |(cy : ℝ)| * (3 / (Q_NAT : ℝ)) := mul_le_mul_of_nonneg_left hst_err (abs_nonneg _)
    have hcn : (cTermNum : ℝ) / (Q_NAT : ℝ) =
        (cx : ℝ) * qVal ctd + (cy : ℝ) * qVal std + 3 * (|(cx : ℝ)| + |(cy : ℝ)|) / (Q_NAT : ℝ) := by
      simp only [cTermNum, qVal, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.ofNat_eq_natCast,
        Int.cast_natCast, natAbs_cast_real]; ring
    have hdist : |(cx : ℝ)| * (3 / (Q_NAT : ℝ)) + |(cy : ℝ)| * (3 / (Q_NAT : ℝ)) =
        3 * (|(cx : ℝ)| + |(cy : ℝ)|) / (Q_NAT : ℝ) := by ring
    linarith
  have hceil : (cTermNum : ℝ) / (cDen : ℝ) ≤ (cTermHi : ℝ) := by
    simp only [cTermHi]
    by_cases h0 : cTermNum ≥ 0
    · simp only [h0, ↓reduceIte]
      set a := cTermNum + cDen - 1
      have hed := Int.ediv_mul_add_emod a cDen
      have hmod := Int.emod_lt_of_pos a hcD_i
      have hcomm : cDen * (a / cDen) = (a / cDen) * cDen := mul_comm _ _
      have h1 : cTermNum ≤ (a / cDen) * cDen := by linarith
      have hr : (cTermNum : ℝ) ≤ ((a / cDen : Int) : ℝ) * (cDen : ℝ) := by exact_mod_cast h1
      exact (div_le_iff₀ hcD).mpr hr
    · simp only [h0, ↓reduceIte, Int.cast_neg]
      have hed := Int.ediv_mul_add_emod (-cTermNum) cDen
      have hmod := Int.emod_nonneg (-cTermNum) (ne_of_gt hcD_i)
      have hcomm : cDen * ((-cTermNum) / cDen) = ((-cTermNum) / cDen) * cDen := mul_comm _ _
      have h1 : ((-cTermNum) / cDen) * cDen ≤ -cTermNum := by linarith
      have hr : (((-cTermNum) / cDen : Int) : ℝ) * (cDen : ℝ) ≤ -(cTermNum : ℝ) := by exact_mod_cast h1
      rw [div_le_iff₀ hcD]; linarith
  have hdiv := div_le_div_of_nonneg_right hnum_ge hcD.le
  have hcomb : ((cTermNum : ℝ) / (Q_NAT : ℝ)) / (cDen : ℝ) = ((cTermNum : ℝ) / (cDen : ℝ)) / (Q_NAT : ℝ) := by ring
  have hq_hi : ((cTermNum : ℝ) / (cDen : ℝ)) / (Q_NAT : ℝ) ≤ qVal cTermHi :=
    div_le_div_of_nonneg_right hceil hQ.le
  have hlhs : ((cx : ℝ) * (cd * Real.cos θ - sd * Real.sin θ) +
      (cy : ℝ) * (cd * Real.sin θ + sd * Real.cos θ)) / (cDen : ℝ) =
      (cx : ℝ) / (cDen : ℝ) * (cd * Real.cos θ - sd * Real.sin θ) +
      (cy : ℝ) / (cDen : ℝ) * (cd * Real.sin θ + sd * Real.cos θ) := by ring
  linarith

lemma evalMinorantOnBox_sound (m : MinorantBound) (conj : Bool) (cx cy ux uy : Int) (den : Nat)
    (hden_pos : 0 < den) (hdir : ‖(⟨qVal m.cd, qVal m.sd⟩ : ℂ)‖ ≤ 1) {θ : ℝ}
    (hcos : (ux : ℝ) / (den : ℝ) = Real.cos θ)
    (hsin : (uy : ℝ) / (den : ℝ) = Real.sin θ)
    {a2L a2H u3L u3H v3L v3H : BoxRat}
    (hdA2 : a2L.den = a2H.den ∧ 0 < a2L.den)
    (hdU3 : u3L.den = u3H.den ∧ 0 < u3L.den)
    (hdV3 : v3L.den = v3H.den ∧ 0 < v3L.den)
    {a2 u3 v3 : ℝ}
    (ha2L : boxRatVal a2L ≤ a2) (ha2H : a2 ≤ boxRatVal a2H) (ha2_abs : |a2| ≤ 1)
    (hu3L : boxRatVal u3L ≤ u3) (hu3H : u3 ≤ boxRatVal u3H) (hu3_abs : |u3| ≤ 331 / 100)
    (hv3L : boxRatVal v3L ≤ v3) (hv3H : v3 ≤ boxRatVal v3H) (hv3_abs : |v3| ≤ 331 / 100)
    (hge : -Q_INT * 100 < evalMinorantOnBox m conj cx cy ux uy den a2L a2H u3L u3H v3L v3H) :
    qVal (evalMinorantOnBox m conj cx cy ux uy den a2L a2H u3L u3H v3L v3H) ≤
      arcMinorantFn m conj cx cy a2 u3 v3 θ := by
  unfold evalMinorantOnBox at hge ⊢
  dsimp only at hge ⊢
  set sd := if conj then -m.sd else m.sd
  set q2 := if conj then -m.q2 else m.q2
  set q3 := if conj then -m.q3 else m.q3
  set okSlack := decide (m.p2.natAbs + q2.natAbs ≤ S_NAT) && decide (m.p3.natAbs + q3.natAbs ≤ S_NAT)
  have hslack : okSlack = true := by
    by_contra hne
    have hf : okSlack = false := by cases hc : okSlack <;> simp_all
    simp [hf] at hge
  simp only [hslack, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [okSlack, Bool.and_eq_true, decide_eq_true_eq] at hslack
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  have hdI : (0 : Int) < Int.ofNat den := Int.natCast_pos.mpr hden_pos
  have hdI2 : (0 : Int) < Int.ofNat den * Int.ofNat den := mul_pos hdI hdI
  have hdI3 : (0 : Int) < Int.ofNat den * Int.ofNat den * Int.ofNat den := mul_pos hdI2 hdI
  have hcos2 : ((ux * ux - uy * uy : Int) : ℝ) / ((Int.ofNat den * Int.ofNat den : Int) : ℝ) = Real.cos (2 * θ) := by
    rw [Real.cos_two_mul', ← hcos, ← hsin]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  have hsin2 : ((2 * ux * uy : Int) : ℝ) / ((Int.ofNat den * Int.ofNat den : Int) : ℝ) = Real.sin (2 * θ) := by
    rw [Real.sin_two_mul, ← hcos, ← hsin]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  have hcos3 : ((ux * (ux * ux - 3 * uy * uy) : Int) : ℝ) / ((Int.ofNat den * Int.ofNat den * Int.ofNat den : Int) : ℝ) = Real.cos (3 * θ) := by
    have h3 : Real.cos (3 * θ) = Real.cos θ * (Real.cos θ ^ 2 - 3 * Real.sin θ ^ 2) := by
      rw [show 3 * θ = 2 * θ + θ by ring, Real.cos_add, Real.cos_two_mul', Real.sin_two_mul]; ring
    rw [h3, ← hcos, ← hsin]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  have hsin3 : ((uy * (3 * ux * ux - uy * uy) : Int) : ℝ) / ((Int.ofNat den * Int.ofNat den * Int.ofNat den : Int) : ℝ) = Real.sin (3 * θ) := by
    have h3 : Real.sin (3 * θ) = Real.sin θ * (3 * Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
      rw [show 3 * θ = 2 * θ + θ by ring, Real.sin_add, Real.cos_two_mul', Real.sin_two_mul]; ring
    rw [h3, ← hcos, ← hsin]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  let scaleS : Int → Int → Int := fun num dn =>
    if num ≥ 0 then (num * S_INT) / dn else -(((-num) * S_INT + dn - 1) / dn)
  set c1 := scaleS ux (Int.ofNat den)
  set s1 := scaleS uy (Int.ofNat den)
  set c2 := scaleS (ux * ux - uy * uy) (Int.ofNat den * Int.ofNat den)
  set s2 := scaleS (2 * ux * uy) (Int.ofNat den * Int.ofNat den)
  set c3 := scaleS (ux * (ux * ux - 3 * uy * uy)) (Int.ofNat den * Int.ofNat den * Int.ofNat den)
  set s3 := scaleS (uy * (3 * ux * ux - uy * uy)) (Int.ofNat den * Int.ofNat den * Int.ofNat den)
  have hc1 := scaleS_approx ux (Int.ofNat den) hdI (Real.cos θ) (by simpa using hcos)
  have hs1 := scaleS_approx uy (Int.ofNat den) hdI (Real.sin θ) (by simpa using hsin)
  have hc2 := scaleS_approx _ _ hdI2 (Real.cos (2 * θ)) hcos2
  have hs2 := scaleS_approx _ _ hdI2 (Real.sin (2 * θ)) hsin2
  have hc3 := scaleS_approx _ _ hdI3 (Real.cos (3 * θ)) hcos3
  have hs3 := scaleS_approx _ _ hdI3 (Real.sin (3 * θ)) hsin3
  have hAa2 := linComb_qVal_err m.p2 q2 c2 s2 (Real.cos (2 * θ)) (Real.sin (2 * θ)) hslack.1 hc2 hs2
  have hAu3 := linComb_qVal_err m.p3 q3 c3 s3 (Real.cos (3 * θ)) (Real.sin (3 * θ)) hslack.2 hc3 hs3
  have hAv3 : |qVal (divPow2Floor (-m.p3 * s3 + q3 * c3) S_NAT) - (-qVal m.p3 * Real.sin (3 * θ) + qVal q3 * Real.cos (3 * θ))| ≤ 2 / (Q_NAT : ℝ) := by
    have h := linComb_qVal_err (-m.p3) q3 s3 c3 (Real.sin (3 * θ)) (Real.cos (3 * θ))
      (by simpa [Int.natAbs_neg] using hslack.2) hs3 hc3
    simpa [qVal, Int.cast_neg, neg_div] using h
  set Aa2_lo := divPow2Floor (m.p2 * c2 + q2 * s2) S_NAT
  set Au3_lo := divPow2Floor (m.p3 * c3 + q3 * s3) S_NAT
  set Av3_lo := divPow2Floor (-m.p3 * s3 + q3 * c3) S_NAT
  have htA2 : qVal (linMinQ Aa2_lo a2L a2H - 2) ≤ (qVal m.p2 * Real.cos (2 * θ) + qVal q2 * Real.sin (2 * θ)) * a2 := by
    have hl := linMinQ_spec Aa2_lo a2L a2H hdA2.1 hdA2.2 ha2L ha2H
    have hd : |(qVal Aa2_lo - (qVal m.p2 * Real.cos (2 * θ) + qVal q2 * Real.sin (2 * θ))) * a2| ≤ 2 / (Q_NAT : ℝ) := by
      rw [abs_mul]
      calc _ ≤ (2 / (Q_NAT : ℝ)) * 1 := mul_le_mul hAa2 ha2_abs (abs_nonneg _) (by positivity)
        _ = 2 / (Q_NAT : ℝ) := mul_one _
    have hqsub : qVal (linMinQ Aa2_lo a2L a2H - 2) = qVal (linMinQ Aa2_lo a2L a2H) - 2 / (Q_NAT : ℝ) := by
      unfold qVal; push_cast; ring
    rw [hqsub]; rw [abs_le] at hd; linarith
  have htU3 : qVal (linMinQ Au3_lo u3L u3H - 7) ≤ (qVal m.p3 * Real.cos (3 * θ) + qVal q3 * Real.sin (3 * θ)) * u3 := by
    have hl := linMinQ_spec Au3_lo u3L u3H hdU3.1 hdU3.2 hu3L hu3H
    have hd : |(qVal Au3_lo - (qVal m.p3 * Real.cos (3 * θ) + qVal q3 * Real.sin (3 * θ))) * u3| ≤ 7 / (Q_NAT : ℝ) := by
      rw [abs_mul]
      calc _ ≤ (2 / (Q_NAT : ℝ)) * (331 / 100) := mul_le_mul hAu3 hu3_abs (abs_nonneg _) (by positivity)
        _ ≤ 7 / (Q_NAT : ℝ) := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by norm_num) hQ.le
    have hqsub : qVal (linMinQ Au3_lo u3L u3H - 7) = qVal (linMinQ Au3_lo u3L u3H) - 7 / (Q_NAT : ℝ) := by
      unfold qVal; push_cast; ring
    rw [hqsub]; rw [abs_le] at hd; linarith
  have htV3 : qVal (linMinQ Av3_lo v3L v3H - 7) ≤ (-qVal m.p3 * Real.sin (3 * θ) + qVal q3 * Real.cos (3 * θ)) * v3 := by
    have hl := linMinQ_spec Av3_lo v3L v3H hdV3.1 hdV3.2 hv3L hv3H
    have hd : |(qVal Av3_lo - (-qVal m.p3 * Real.sin (3 * θ) + qVal q3 * Real.cos (3 * θ))) * v3| ≤ 7 / (Q_NAT : ℝ) := by
      rw [abs_mul]
      calc _ ≤ (2 / (Q_NAT : ℝ)) * (331 / 100) := mul_le_mul hAv3 hv3_abs (abs_nonneg _) (by positivity)
        _ ≤ 7 / (Q_NAT : ℝ) := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by norm_num) hQ.le
    have hqsub : qVal (linMinQ Av3_lo v3L v3H - 7) = qVal (linMinQ Av3_lo v3L v3H) - 7 / (Q_NAT : ℝ) := by
      unfold qVal; push_cast; ring
    rw [hqsub]; rw [abs_le] at hd; linarith
  set ctd := divPow2Floor (c1 * m.cd - s1 * sd) S_NAT
  set std := divPow2Floor (s1 * m.cd + c1 * sd) S_NAT
  set cTermNum := cx * ctd + cy * std + 3 * (Int.ofNat cx.natAbs + Int.ofNat cy.natAbs)
  set cTermHi : Int := if cTermNum ≥ 0 then (cTermNum + cDen - 1) / cDen else -((-cTermNum) / cDen)
  have hdir_abs : m.cd.natAbs + sd.natAbs ≤ S_NAT := by
    have hcd_le : |qVal m.cd| ≤ 1 := le_trans (Complex.abs_re_le_norm (⟨qVal m.cd, qVal m.sd⟩ : ℂ)) hdir
    have hsd_le : |qVal m.sd| ≤ 1 := le_trans (Complex.abs_im_le_norm (⟨qVal m.cd, qVal m.sd⟩ : ℂ)) hdir
    have hcd_r : (m.cd.natAbs : ℝ) ≤ (Q_NAT : ℝ) := by
      rw [natAbs_cast_real]; unfold qVal at hcd_le
      rw [abs_div, abs_of_pos hQ, div_le_one hQ] at hcd_le; exact hcd_le
    have hsd_r : (sd.natAbs : ℝ) ≤ (Q_NAT : ℝ) := by
      have hsd_nat : sd.natAbs = m.sd.natAbs := by cases conj <;> simp [sd]
      rw [hsd_nat, natAbs_cast_real]; unfold qVal at hsd_le
      rw [abs_div, abs_of_pos hQ, div_le_one hQ] at hsd_le; exact hsd_le
    have h2q : (2 : ℝ) * (Q_NAT : ℝ) ≤ (S_NAT : ℝ) := by unfold Q_NAT S_NAT; norm_num
    have hsum_r : ((m.cd.natAbs + sd.natAbs : Nat) : ℝ) ≤ (S_NAT : ℝ) := by push_cast; linarith
    exact_mod_cast hsum_r
  have hct_err : |qVal ctd - (qVal m.cd * Real.cos θ - qVal sd * Real.sin θ)| ≤ 3 / (Q_NAT : ℝ) := by
    have h := linComb_qVal_err m.cd (-sd) c1 s1 (Real.cos θ) (Real.sin θ)
      (by simpa [Int.natAbs_neg] using hdir_abs) hc1 hs1
    have heq : m.cd * c1 + -sd * s1 = c1 * m.cd - s1 * sd := by ring
    have heq2 : qVal m.cd * Real.cos θ + qVal (-sd) * Real.sin θ =
        qVal m.cd * Real.cos θ - qVal sd * Real.sin θ := by simp [qVal]; ring
    rw [heq, heq2] at h
    exact le_trans h (div_le_div_of_nonneg_right (by norm_num) hQ.le)
  have hst_err : |qVal std - (qVal m.cd * Real.sin θ + qVal sd * Real.cos θ)| ≤ 3 / (Q_NAT : ℝ) := by
    have h := linComb_qVal_err m.cd sd s1 c1 (Real.sin θ) (Real.cos θ) hdir_abs hs1 hc1
    have heq : m.cd * s1 + sd * c1 = s1 * m.cd + c1 * sd := by ring
    rw [heq] at h
    exact le_trans h (div_le_div_of_nonneg_right (by norm_num) hQ.le)
  have hcTerm_le := cTermHi_spec cx cy ctd std (qVal m.cd) (qVal sd) θ hct_err hst_err
  have hqsum : qVal (m.e0 + (linMinQ Aa2_lo a2L a2H - 2) + (linMinQ Au3_lo u3L u3H - 7) +
      (linMinQ Av3_lo v3L v3H - 7) - cTermHi) =
      qVal m.e0 + qVal (linMinQ Aa2_lo a2L a2H - 2) + qVal (linMinQ Au3_lo u3L u3H - 7) +
      qVal (linMinQ Av3_lo v3L v3H - 7) - qVal cTermHi := by
    unfold qVal; push_cast; ring
  change qVal (m.e0 + (linMinQ Aa2_lo a2L a2H - 2) + (linMinQ Au3_lo u3L u3H - 7) +
      (linMinQ Av3_lo v3L v3H - 7) - cTermHi) ≤ arcMinorantFn m conj cx cy a2 u3 v3 θ
  rw [hqsum]; unfold arcMinorantFn; dsimp only; linarith


lemma checkSingleArc_sound {bkList : List Nat} (hbk : checkCauchyList bkList = true)
    {tanFn : Nat → Nat} (ht : checkTanFn tanFn = true)
    {minFn : Nat → MinorantBound} {nMins : Nat}
    (hMins : ∀ i, i < nMins → ∃ K cd sd ptsBlks, checkMinorant bkList K cd sd ptsBlks (minFn i) = true)
    {cx cy : Int} {a2L a2H u3L u3H v3L v3H : BoxRat}
    (hdA2 : a2L.den = a2H.den ∧ 0 < a2L.den)
    (hdU3 : u3L.den = u3H.den ∧ 0 < u3L.den)
    (hdV3 : v3L.den = v3H.den ∧ 0 < v3L.den)
    {st a2MaxQ a3MaxQ cNormQ idx mc : Nat} {targetHiQ : Int}
    (hst : st ≤ 4)
    (harc : checkSingleArc tanFn minFn nMins cx cy a2L a2H u3L u3H v3L v3H st a2MaxQ a3MaxQ cNormQ targetHiQ idx mc = true)
    (htarg : (targetNum : ℝ) / (targetDen : ℝ) ≤ qVal targetHiQ)
    (htarg_pos : -Q_INT * 100 < targetHiQ)
    {F : ℂ → ℂ} (hF : InBlochClass F)
    (ha2im : (taylorCoeff (deriv F) 2).im = 0)
    (ha3le : ‖taylorCoeff (deriv F) 3‖ ≤ 331 / 100)
    (ha2L : boxRatVal a2L ≤ (taylorCoeff (deriv F) 2).re)
    (ha2H : (taylorCoeff (deriv F) 2).re ≤ boxRatVal a2H)
    (hu3L : boxRatVal u3L ≤ (taylorCoeff (deriv F) 3).re)
    (hu3H : (taylorCoeff (deriv F) 3).re ≤ boxRatVal u3H)
    (hv3L : boxRatVal v3L ≤ (taylorCoeff (deriv F) 3).im)
    (hv3H : (taylorCoeff (deriv F) 3).im ≤ boxRatVal v3H)
    (ha2b : |(taylorCoeff (deriv F) 2).re| ≤ (a2MaxQ : ℝ) / (Q_NAT : ℝ))
    (ha3b : Real.sqrt ((taylorCoeff (deriv F) 3).re ^ 2 + (taylorCoeff (deriv F) 3).im ^ 2) ≤ (a3MaxQ : ℝ) / (Q_NAT : ℝ))
    (hcb : Real.sqrt (((cx : ℝ) / (cDen : ℝ)) ^ 2 + ((cy : ℝ) / (cDen : ℝ)) ^ 2) ≤ (cNormQ : ℝ) / (Q_NAT : ℝ)) :
    let c : ℂ := ((cx : ℝ) / (cDen : ℝ)) + ((cy : ℝ) / (cDen : ℝ)) * I
    ∀ θ ∈ Icc (gridAngle tanFn (idx * st)) (gridAngle tanFn ((idx + 1) * st)),
      (targetNum : ℝ) / (targetDen : ℝ) ≤ ‖F (((1 / Real.sqrt 3 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) - c‖ := by
  intro c θ hθ
  unfold checkSingleArc at harc
  dsimp only at harc
  set ri := mc / 2
  set conj := (mc % 2) == 1
  by_cases hri : ri ≥ nMins
  · simp [hri] at harc
  · simp only [hri, ↓reduceIte] at harc
    have hri_lt : ri < nMins := by omega
    obtain ⟨K, cd, sd, ptsBlks, hmin⟩ := hMins ri hri_lt
    set m := minFn ri
    set j0 := idx * st
    set j1 := (idx + 1) * st
    have hgp0 := gridPoint_cos_sin (tanFn := tanFn) j0
    have hgp1 := gridPoint_cos_sin (tanFn := tanFn) j1
    cases hp0 : gridPoint tanFn j0 with
    | mk u0x r0 =>
      rcases r0 with ⟨u0y, d0⟩
      rw [hp0] at harc hgp0; dsimp only at harc hgp0
      cases hp1 : gridPoint tanFn j1 with
      | mk u1x r1 =>
        rcases r1 with ⟨u1y, d1⟩
        rw [hp1] at harc hgp1; dsimp only at harc hgp1
        set dd : Int := Int.ofNat (d0 * d1)
        set dot : Int := u0x * u1x + u0y * u1y
        by_cases hdot_bad : (dot ≤ 0 || dd ≤ dot) = true
        · simp [hdot_bad] at harc
        · simp only [hdot_bad, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at harc
          have hdot_pos : 0 < dot := by
            have : ¬(dot ≤ 0 ∨ dd ≤ dot) := by simpa [Bool.or_eq_true] using hdot_bad
            omega
          have hdot_lt : dot < dd := by
            have : ¬(dot ≤ 0 ∨ dd ≤ dot) := by simpa [Bool.or_eq_true] using hdot_bad
            omega
          have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
          set θ0 := gridAngle tanFn j0
          set θ1 := gridAngle tanFn j1
          have hj01 : j0 ≤ j1 := by simp only [j0, j1]; nlinarith
          have hj_lt90 : j1 < j0 + 90 := by simp only [j0, j1]; nlinarith
          have hθ01 : θ0 ≤ θ1 := gridAngle_mono ht hj01
          have hθ_lt_halfpi : θ1 - θ0 < Real.pi / 2 := by
            have hlt := gridAngle_strictMono ht hj_lt90
            rw [gridAngle_add_90] at hlt
            linarith
          have hcos_diff : Real.cos (θ1 - θ0) = (dot : ℝ) / (dd : ℝ) := by
            rw [Real.cos_sub, ← hgp1.2.1, ← hgp0.2.1, ← hgp1.2.2, ← hgp0.2.2]
            simp only [dot, dd, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Int.cast_add, Int.cast_mul]
            have hd0 : (d0 : ℝ) ≠ 0 := hgp0.1.ne'
            have hd1 : (d1 : ℝ) ≠ 0 := hgp1.1.ne'
            field_simp [hd0, hd1]
          have hms := checkMinorant_sound hbk hmin hF ha3le
          obtain ⟨_, _, hdir_m, hp2n_m, hp3n_m, _⟩ := hms
          have hcd_dd := arcMinorantFn_contDiff_and_dd m conj cx cy
            (taylorCoeff (deriv F) 2).re (taylorCoeff (deriv F) 3).re (taylorCoeff (deriv F) 3).im
            hdir_m hp2n_m hp3n_m ha2b ha3b hcb
          set k2Q := cNormQ + divCeilNat (4 * a2MaxQ * m.p2n) Q_NAT + divCeilNat (9 * a3MaxQ * m.p3n) Q_NAT
          set t2Num := (dd - dot).toNat
          set t2Den := (dd + dot).toNat
          set penQ : Int := Int.ofNat (divCeilNat (k2Q * t2Num) (2 * t2Den))
          set v0 := evalMinorantOnBox m conj cx cy u0x u0y d0 a2L a2H u3L u3H v3L v3H
          set v1 := evalMinorantOnBox m conj cx cy u1x u1y d1 a2L a2H u3L u3H v3L v3H
          have hvmin_ge : targetHiQ ≤ (if v0 ≤ v1 then v0 else v1) - penQ := harc
          have hpen_nn : 0 ≤ penQ := Int.natCast_nonneg _
          have hv0_gt : -Q_INT * 100 < v0 := by
            by_cases hle : v0 ≤ v1 <;> simp only [hle, ↓reduceIte] at hvmin_ge <;> omega
          have hv1_gt : -Q_INT * 100 < v1 := by
            by_cases hle : v0 ≤ v1 <;> simp only [hle, ↓reduceIte] at hvmin_ge <;> omega
          have hd0_pos : 0 < d0 := by exact_mod_cast hgp0.1
          have hd1_pos : 0 < d1 := by exact_mod_cast hgp1.1
          have ha2_abs : |(taylorCoeff (deriv F) 2).re| ≤ 1 :=
            le_trans (Complex.abs_re_le_norm _) (bloch_coeff_two_norm_le_one hF)
          have hu3_abs : |(taylorCoeff (deriv F) 3).re| ≤ 331 / 100 :=
            le_trans (Complex.abs_re_le_norm _) ha3le
          have hv3_abs : |(taylorCoeff (deriv F) 3).im| ≤ 331 / 100 :=
            le_trans (Complex.abs_im_le_norm _) ha3le
          have hev0 := evalMinorantOnBox_sound m conj cx cy u0x u0y d0 hd0_pos hdir_m hgp0.2.1 hgp0.2.2
            hdA2 hdU3 hdV3 ha2L ha2H ha2_abs hu3L hu3H hu3_abs hv3L hv3H hv3_abs hv0_gt
          have hev1 := evalMinorantOnBox_sound m conj cx cy u1x u1y d1 hd1_pos hdir_m hgp1.2.1 hgp1.2.2
            hdA2 hdU3 hdV3 ha2L ha2H ha2_abs hu3L hu3H hu3_abs hv3L hv3H hv3_abs hv1_gt
          have hmin_le : qVal (if v0 ≤ v1 then v0 else v1) ≤
              min (arcMinorantFn m conj cx cy (taylorCoeff (deriv F) 2).re (taylorCoeff (deriv F) 3).re (taylorCoeff (deriv F) 3).im θ0)
                  (arcMinorantFn m conj cx cy (taylorCoeff (deriv F) 2).re (taylorCoeff (deriv F) 3).re (taylorCoeff (deriv F) 3).im θ1) := by
            apply le_min
            · by_cases hle : v0 ≤ v1
              · simp only [hle, ↓reduceIte]; exact hev0
              · simp only [hle, ↓reduceIte]
                have : qVal v1 ≤ qVal v0 := div_le_div_of_nonneg_right (by exact_mod_cast (le_of_not_ge hle)) hQ.le
                exact le_trans this hev0
            · by_cases hle : v0 ≤ v1
              · simp only [hle, ↓reduceIte]
                have : qVal v0 ≤ qVal v1 := div_le_div_of_nonneg_right (by exact_mod_cast hle) hQ.le
                exact le_trans this hev1
              · simp only [hle, ↓reduceIte]; exact hev1
          have hchord := concave_chord_bound hcd_dd.1 hθ01 (by positivity) (fun t _ => hcd_dd.2 t) hθ
          have hle_norm := arcMinorantFn_le_norm hbk hmin conj cx cy hF ha2im ha3le θ
          have hhalf_sq : ((θ1 - θ0) / 2) ^ 2 ≤ (t2Num : ℝ) / (t2Den : ℝ) := by
            have hhalf_pos : 0 ≤ (θ1 - θ0) / 2 := by linarith
            have hhalf_lt : (θ1 - θ0) / 2 < Real.pi / 2 := by linarith [Real.pi_pos]
            have hha := half_angle_sq_le_one_sub_cos_div hhalf_pos hhalf_lt
            have h2h : 2 * ((θ1 - θ0) / 2) = θ1 - θ0 := by ring
            rw [h2h, hcos_diff] at hha
            have hdd_pos : (0 : ℝ) < (dd : ℝ) := by
              have : 0 < dd := by omega
              exact_mod_cast this
            have hsum_pos : (0 : ℝ) < (dd : ℝ) + (dot : ℝ) := by
              have : 0 < dd + dot := by omega
              exact_mod_cast this
            have ht2Num_r : (t2Num : ℝ) = (dd : ℝ) - (dot : ℝ) := by
              have h1 : (t2Num : Int) = dd - dot := Int.toNat_of_nonneg (by omega)
              have h2 : ((t2Num : Int) : ℝ) = ((dd - dot : Int) : ℝ) := by exact_mod_cast h1
              simpa [Int.cast_sub] using h2
            have ht2Den_r : (t2Den : ℝ) = (dd : ℝ) + (dot : ℝ) := by
              have h1 : (t2Den : Int) = dd + dot := Int.toNat_of_nonneg (by omega)
              have h2 : ((t2Den : Int) : ℝ) = ((dd + dot : Int) : ℝ) := by exact_mod_cast h1
              simpa [Int.cast_add] using h2
            have hrat : (1 - (dot : ℝ) / (dd : ℝ)) / (1 + (dot : ℝ) / (dd : ℝ)) = (t2Num : ℝ) / (t2Den : ℝ) := by
              rw [ht2Num_r, ht2Den_r]; field_simp [hdd_pos.ne', hsum_pos.ne']
            rwa [hrat] at hha
          have hpen_le : ((k2Q : ℝ) / (Q_NAT : ℝ)) / 2 * ((θ1 - θ0) / 2) ^ 2 ≤ qVal penQ := by
            have ht2Den_pos : 0 < 2 * t2Den := by
              have : 0 < dd + dot := by omega
              omega
            have ht2Den_r : (0 : ℝ) < (t2Den : ℝ) := by
              have : 0 < t2Den := by omega
              exact_mod_cast this
            have hceil := divCeilNat_spec (k2Q * t2Num) (2 * t2Den) ht2Den_pos
            have h1 : ((k2Q : ℝ) / (Q_NAT : ℝ)) / 2 * ((θ1 - θ0) / 2) ^ 2 ≤
                ((k2Q : ℝ) / (Q_NAT : ℝ)) / 2 * ((t2Num : ℝ) / (t2Den : ℝ)) :=
              mul_le_mul_of_nonneg_left hhalf_sq (by positivity)
            have h2 : ((k2Q : ℝ) / (Q_NAT : ℝ)) / 2 * ((t2Num : ℝ) / (t2Den : ℝ)) ≤ qVal penQ := by
              simp only [qVal, penQ, Int.ofNat_eq_natCast, Int.cast_natCast]
              have hcr : (k2Q : ℝ) * (t2Num : ℝ) ≤ (divCeilNat (k2Q * t2Num) (2 * t2Den) : ℝ) * (2 * (t2Den : ℝ)) := by
                simpa [Nat.cast_mul, Nat.cast_ofNat] using hceil
              have hlhs : ((k2Q : ℝ) / (Q_NAT : ℝ)) / 2 * ((t2Num : ℝ) / (t2Den : ℝ)) =
                  ((k2Q : ℝ) * (t2Num : ℝ)) / ((Q_NAT : ℝ) * (2 * (t2Den : ℝ))) := by ring
              rw [hlhs, div_le_div_iff₀ (mul_pos hQ (by positivity)) hQ]
              linarith only [mul_le_mul_of_nonneg_right hcr hQ.le]
            exact le_trans h1 h2
          have hvmin_r : qVal targetHiQ ≤ qVal (if v0 ≤ v1 then v0 else v1) - qVal penQ := by
            unfold qVal
            rw [← sub_div, div_le_div_iff_of_pos_right hQ]
            have h1 : (targetHiQ : ℝ) ≤ (((if v0 ≤ v1 then v0 else v1) - penQ : Int) : ℝ) := by exact_mod_cast hvmin_ge
            simpa [Int.cast_sub] using h1
          linarith

lemma checkArcSlice_sound {bkList : List Nat} (hbk : checkCauchyList bkList = true)
    {tanFn : Nat → Nat} (ht : checkTanFn tanFn = true)
    {minFn : Nat → MinorantBound} {nMins : Nat}
    (hMins : ∀ i, i < nMins → ∃ K cd sd ptsBlks, checkMinorant bkList K cd sd ptsBlks (minFn i) = true)
    {cx cy : Int} {a2L a2H u3L u3H v3L v3H : BoxRat}
    (hdA2 : a2L.den = a2H.den ∧ 0 < a2L.den)
    (hdU3 : u3L.den = u3H.den ∧ 0 < u3L.den)
    (hdV3 : v3L.den = v3H.den ∧ 0 < v3L.den)
    {st a2MaxQ a3MaxQ cNormQ : Nat} {targetHiQ : Int}
    (hst : st ≤ 4)
    (htarg : (targetNum : ℝ) / (targetDen : ℝ) ≤ qVal targetHiQ)
    (htarg_pos : -Q_INT * 100 < targetHiQ)
    {F : ℂ → ℂ} (hF : InBlochClass F)
    (ha2im : (taylorCoeff (deriv F) 2).im = 0)
    (ha3le : ‖taylorCoeff (deriv F) 3‖ ≤ 331 / 100)
    (ha2L : boxRatVal a2L ≤ (taylorCoeff (deriv F) 2).re)
    (ha2H : (taylorCoeff (deriv F) 2).re ≤ boxRatVal a2H)
    (hu3L : boxRatVal u3L ≤ (taylorCoeff (deriv F) 3).re)
    (hu3H : (taylorCoeff (deriv F) 3).re ≤ boxRatVal u3H)
    (hv3L : boxRatVal v3L ≤ (taylorCoeff (deriv F) 3).im)
    (hv3H : (taylorCoeff (deriv F) 3).im ≤ boxRatVal v3H)
    (ha2b : |(taylorCoeff (deriv F) 2).re| ≤ (a2MaxQ : ℝ) / (Q_NAT : ℝ))
    (ha3b : Real.sqrt ((taylorCoeff (deriv F) 3).re ^ 2 + (taylorCoeff (deriv F) 3).im ^ 2) ≤ (a3MaxQ : ℝ) / (Q_NAT : ℝ))
    (hcb : Real.sqrt (((cx : ℝ) / (cDen : ℝ)) ^ 2 + ((cy : ℝ) / (cDen : ℝ)) ^ 2) ≤ (cNormQ : ℝ) / (Q_NAT : ℝ)) :
    ∀ (mcs : List Nat) (idx : Nat),
      checkArcSlice tanFn minFn nMins cx cy a2L a2H u3L u3H v3L v3H st a2MaxQ a3MaxQ cNormQ targetHiQ idx mcs = true →
      let c : ℂ := ((cx : ℝ) / (cDen : ℝ)) + ((cy : ℝ) / (cDen : ℝ)) * I
      ∀ θ ∈ Ico (gridAngle tanFn (idx * st)) (gridAngle tanFn ((idx + mcs.length) * st)),
        (targetNum : ℝ) / (targetDen : ℝ) ≤ ‖F (((1 / Real.sqrt 3 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) - c‖ := by
  intro mcs
  induction mcs with
  | nil =>
    intro idx _ c θ hθ
    simp only [List.length_nil, Nat.add_zero] at hθ
    exfalso; linarith [hθ.1, hθ.2]
  | cons mc rest ih =>
    intro idx hsl c θ hθ
    unfold checkArcSlice at hsl
    cases h1 : checkSingleArc tanFn minFn nMins cx cy a2L a2H u3L u3H v3L v3H
        st a2MaxQ a3MaxQ cNormQ targetHiQ idx mc with
    | false => simp [h1] at hsl
    | true =>
      simp only [h1, ↓reduceIte] at hsl
      have hmid_le : gridAngle tanFn (idx * st) ≤ gridAngle tanFn ((idx + 1) * st) :=
        gridAngle_mono ht (by nlinarith)
      by_cases hlt : θ < gridAngle tanFn ((idx + 1) * st)
      · exact checkSingleArc_sound hbk ht hMins hdA2 hdU3 hdV3 hst h1 htarg htarg_pos hF
          ha2im ha3le ha2L ha2H hu3L hu3H hv3L hv3H ha2b ha3b hcb θ ⟨hθ.1, hlt.le⟩
      · have hlen : idx + (mc :: rest).length = (idx + 1) + rest.length := by
          simp only [List.length_cons]; omega
        rw [hlen] at hθ
        exact ih (idx + 1) hsl θ ⟨le_of_not_gt hlt, hθ.2⟩

lemma checkArcBlocks_sound {bkList : List Nat} (hbk : checkCauchyList bkList = true)
    {tanFn : Nat → Nat} (ht : checkTanFn tanFn = true)
    {minFn : Nat → MinorantBound} {nMins : Nat}
    (hMins : ∀ i, i < nMins → ∃ K cd sd ptsBlks, checkMinorant bkList K cd sd ptsBlks (minFn i) = true)
    {cx cy : Int} {a2L a2H u3L u3H v3L v3H : BoxRat}
    (hdA2 : a2L.den = a2H.den ∧ 0 < a2L.den)
    (hdU3 : u3L.den = u3H.den ∧ 0 < u3L.den)
    (hdV3 : v3L.den = v3H.den ∧ 0 < v3L.den)
    {st a2MaxQ a3MaxQ cNormQ : Nat} {targetHiQ : Int}
    (hst : st ≤ 4)
    (htarg : (targetNum : ℝ) / (targetDen : ℝ) ≤ qVal targetHiQ)
    (htarg_pos : -Q_INT * 100 < targetHiQ)
    {F : ℂ → ℂ} (hF : InBlochClass F)
    (ha2im : (taylorCoeff (deriv F) 2).im = 0)
    (ha3le : ‖taylorCoeff (deriv F) 3‖ ≤ 331 / 100)
    (ha2L : boxRatVal a2L ≤ (taylorCoeff (deriv F) 2).re)
    (ha2H : (taylorCoeff (deriv F) 2).re ≤ boxRatVal a2H)
    (hu3L : boxRatVal u3L ≤ (taylorCoeff (deriv F) 3).re)
    (hu3H : (taylorCoeff (deriv F) 3).re ≤ boxRatVal u3H)
    (hv3L : boxRatVal v3L ≤ (taylorCoeff (deriv F) 3).im)
    (hv3H : (taylorCoeff (deriv F) 3).im ≤ boxRatVal v3H)
    (ha2b : |(taylorCoeff (deriv F) 2).re| ≤ (a2MaxQ : ℝ) / (Q_NAT : ℝ))
    (ha3b : Real.sqrt ((taylorCoeff (deriv F) 3).re ^ 2 + (taylorCoeff (deriv F) 3).im ^ 2) ≤ (a3MaxQ : ℝ) / (Q_NAT : ℝ))
    (hcb : Real.sqrt (((cx : ℝ) / (cDen : ℝ)) ^ 2 + ((cy : ℝ) / (cDen : ℝ)) ^ 2) ≤ (cNormQ : ℝ) / (Q_NAT : ℝ)) :
    ∀ (blocks : List (List Nat)) (cur targetEnd : Nat),
      checkArcBlocks tanFn minFn nMins cx cy a2L a2H u3L u3H v3L v3H st a2MaxQ a3MaxQ cNormQ targetHiQ cur targetEnd blocks = true →
      let c : ℂ := ((cx : ℝ) / (cDen : ℝ)) + ((cy : ℝ) / (cDen : ℝ)) * I
      ∀ θ ∈ Ico (gridAngle tanFn (cur * st)) (gridAngle tanFn (targetEnd * st)),
        (targetNum : ℝ) / (targetDen : ℝ) ≤ ‖F (((1 / Real.sqrt 3 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) - c‖ := by
  intro blocks
  induction blocks with
  | nil =>
    intro cur targetEnd hblk c θ hθ
    unfold checkArcBlocks at hblk
    simp only [decide_eq_true_eq, beq_iff_eq] at hblk
    subst hblk
    exfalso; linarith [hθ.1, hθ.2]
  | cons blk rest ih =>
    intro cur targetEnd hblk c θ hθ
    unfold checkArcBlocks at hblk
    cases h1 : checkArcSlice tanFn minFn nMins cx cy a2L a2H u3L u3H v3L v3H
        st a2MaxQ a3MaxQ cNormQ targetHiQ cur blk with
    | false => simp [h1] at hblk
    | true =>
      simp only [h1, ↓reduceIte] at hblk
      by_cases hlt : θ < gridAngle tanFn ((cur + blk.length) * st)
      · exact checkArcSlice_sound hbk ht hMins hdA2 hdU3 hdV3 hst htarg htarg_pos hF
          ha2im ha3le ha2L ha2H hu3L hu3H hv3L hv3H ha2b ha3b hcb blk cur h1 θ ⟨hθ.1, hlt⟩
      · exact ih (cur + blk.length) targetEnd hblk θ ⟨le_of_not_gt hlt, hθ.2⟩

theorem checkLeafBox_sound {bkList : List Nat} (hbk : checkCauchyList bkList = true)
    {tanFn : Nat → Nat} (ht : checkTanFn tanFn = true)
    {minFn : Nat → MinorantBound} {nMins : Nat}
    (hMins : ∀ i, i < nMins → ∃ K cd sd ptsBlks, checkMinorant bkList K cd sd ptsBlks (minFn i) = true)
    {cx cy stride : Int} {blocks : List (List Nat)}
    {a2L a2H u3L u3H v3L v3H : BoxRat}
    (hdA2 : a2L.den = a2H.den ∧ 0 < a2L.den)
    (hdU3 : u3L.den = u3H.den ∧ 0 < u3L.den)
    (hdV3 : v3L.den = v3H.den ∧ 0 < v3L.den)
    (hLeaf : checkLeafBox tanFn minFn nMins cx cy stride blocks a2L a2H u3L u3H v3L v3H = true)
    {F : ℂ → ℂ} (hF : InBlochClass F)
    (ha2im : (taylorCoeff (deriv F) 2).im = 0)
    (ha3le : ‖taylorCoeff (deriv F) 3‖ ≤ 331 / 100)
    (hOrig : ∀ z ∈ sphere (0 : ℂ) (1 / Real.sqrt 3), (rhoOriginScaled : ℝ) / (cDen : ℝ) ≤ ‖F z‖)
    (ha2L : boxRatVal a2L ≤ (taylorCoeff (deriv F) 2).re)
    (ha2H : (taylorCoeff (deriv F) 2).re ≤ boxRatVal a2H)
    (hu3L : boxRatVal u3L ≤ (taylorCoeff (deriv F) 3).re)
    (hu3H : (taylorCoeff (deriv F) 3).re ≤ boxRatVal u3H)
    (hv3L : boxRatVal v3L ≤ (taylorCoeff (deriv F) 3).im)
    (hv3H : (taylorCoeff (deriv F) 3).im ≤ boxRatVal v3H) :
    HasSchlichtDisk F ((targetNum : ℝ) / (targetDen : ℝ)) := by
  unfold checkLeafBox at hLeaf
  dsimp only at hLeaf
  by_cases hst_bad : (!(stride == 1 || stride == 2 || stride == 4)) = true
  · simp [hst_bad] at hLeaf
  · simp only [hst_bad, Bool.false_eq_true, ↓reduceIte] at hLeaf
    by_cases hrad_bad : cx * cx + cy * cy ≥ rhoOriginScaled * rhoOriginScaled
    · simp [hrad_bad] at hLeaf
    · simp only [hrad_bad, ↓reduceIte] at hLeaf
      have hst_cases : stride = 1 ∨ stride = 2 ∨ stride = 4 := by
        have hb : (stride == 1 || stride == 2 || stride == 4) = true := by
          cases hc : (stride == 1 || stride == 2 || stride == 4)
          · exfalso; exact hst_bad (by simp [hc])
          · rfl
        simp only [Bool.or_eq_true, beq_iff_eq] at hb
        rcases hb with (h1 | h2) | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h4)
      set st := stride.toNat
      have hst_le4 : st ≤ 4 := by rcases hst_cases with rfl | rfl | rfl <;> decide
      have h360 : (360 / st) * st = 360 := by rcases hst_cases with rfl | rfl | rfl <;> decide
      have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
      have hcD : (0 : ℝ) < (cDen : ℝ) := cDen_pos_r
      set a2MaxQ := boxMaxAbsQ a2L a2H
      set u3MaxQ := boxMaxAbsQ u3L u3H
      set v3MaxQ := boxMaxAbsQ v3L v3H
      set a3MaxQ := normCeil (Int.ofNat u3MaxQ) (Int.ofNat v3MaxQ)
      set cNormQ := divCeilNat (normCeil cx cy * Q_NAT) cDen.toNat
      set targetHiQ : Int := Int.ofNat (divCeilNat (targetNum.toNat * Q_NAT) targetDen.toNat)
      have ha2b : |(taylorCoeff (deriv F) 2).re| ≤ (a2MaxQ : ℝ) / (Q_NAT : ℝ) :=
        boxMaxAbsQ_spec a2L a2H hdA2.1 hdA2.2 ha2L ha2H
      have hu3b : |(taylorCoeff (deriv F) 3).re| ≤ (u3MaxQ : ℝ) / (Q_NAT : ℝ) :=
        boxMaxAbsQ_spec u3L u3H hdU3.1 hdU3.2 hu3L hu3H
      have hv3b : |(taylorCoeff (deriv F) 3).im| ≤ (v3MaxQ : ℝ) / (Q_NAT : ℝ) :=
        boxMaxAbsQ_spec v3L v3H hdV3.1 hdV3.2 hv3L hv3H
      have ha3b : Real.sqrt ((taylorCoeff (deriv F) 3).re ^ 2 + (taylorCoeff (deriv F) 3).im ^ 2) ≤ (a3MaxQ : ℝ) / (Q_NAT : ℝ) := by
        have h1 : (taylorCoeff (deriv F) 3).re ^ 2 ≤ ((u3MaxQ : ℝ) / (Q_NAT : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu3b 2
        have h2 : (taylorCoeff (deriv F) 3).im ^ 2 ≤ ((v3MaxQ : ℝ) / (Q_NAT : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv3b 2
        have h3 : Real.sqrt (((u3MaxQ : ℝ) / (Q_NAT : ℝ)) ^ 2 + ((v3MaxQ : ℝ) / (Q_NAT : ℝ)) ^ 2) ≤ (a3MaxQ : ℝ) / (Q_NAT : ℝ) := by
          have hnc := normCeil_ge_norm (Int.ofNat u3MaxQ) (Int.ofNat v3MaxQ)
          have hsq : ((u3MaxQ : ℝ) / (Q_NAT : ℝ)) ^ 2 + ((v3MaxQ : ℝ) / (Q_NAT : ℝ)) ^ 2 =
              (‖(⟨((Int.ofNat u3MaxQ : Int) : ℝ), ((Int.ofNat v3MaxQ : Int) : ℝ)⟩ : ℂ)‖ / (Q_NAT : ℝ)) ^ 2 := by
            rw [div_pow, div_pow, div_pow, Complex.sq_norm, Complex.normSq_apply]
            simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; ring
          rw [hsq, Real.sqrt_sq (by positivity)]
          exact div_le_div_of_nonneg_right hnc hQ.le
        exact le_trans (Real.sqrt_le_sqrt (by linarith)) h3
      have hcb : Real.sqrt (((cx : ℝ) / (cDen : ℝ)) ^ 2 + ((cy : ℝ) / (cDen : ℝ)) ^ 2) ≤ (cNormQ : ℝ) / (Q_NAT : ℝ) := by
        have hnc := normCeil_ge_norm cx cy
        have hsq : ((cx : ℝ) / (cDen : ℝ)) ^ 2 + ((cy : ℝ) / (cDen : ℝ)) ^ 2 =
            (‖(⟨(cx : ℝ), (cy : ℝ)⟩ : ℂ)‖ / (cDen : ℝ)) ^ 2 := by
          rw [div_pow, div_pow, div_pow, Complex.sq_norm, Complex.normSq_apply]; ring
        rw [hsq, Real.sqrt_sq (by positivity)]
        have hcd_nat : (cDen.toNat : ℝ) = (cDen : ℝ) := by unfold cDen; norm_num
        have hcd_pos_nat : 0 < cDen.toNat := by unfold cDen; decide
        have hceil := divCeilNat_spec (normCeil cx cy * Q_NAT) cDen.toNat hcd_pos_nat
        have hstep1 : ‖(⟨(cx : ℝ), (cy : ℝ)⟩ : ℂ)‖ / (cDen : ℝ) ≤ (normCeil cx cy : ℝ) / (cDen : ℝ) :=
          div_le_div_of_nonneg_right hnc hcD.le
        have hstep2 : (normCeil cx cy : ℝ) / (cDen : ℝ) ≤ (cNormQ : ℝ) / (Q_NAT : ℝ) := by
          rw [div_le_div_iff₀ hcD hQ, ← hcd_nat]
          simpa [cNormQ, Nat.cast_mul] using hceil
        exact le_trans hstep1 hstep2
      have htarg : (targetNum : ℝ) / (targetDen : ℝ) ≤ qVal targetHiQ := by
        have htd_pos : 0 < targetDen.toNat := by unfold targetDen; decide
        have htd_r : (targetDen.toNat : ℝ) = (targetDen : ℝ) := by unfold targetDen; norm_num
        have htn_r : (targetNum.toNat : ℝ) = (targetNum : ℝ) := by unfold targetNum; norm_num
        have htd_pos_r : (0 : ℝ) < (targetDen : ℝ) := by unfold targetDen; norm_num
        have hceil := divCeilNat_spec (targetNum.toNat * Q_NAT) targetDen.toNat htd_pos
        simp only [qVal, targetHiQ, Int.ofNat_eq_natCast, Int.cast_natCast]
        rw [div_le_div_iff₀ htd_pos_r hQ, ← htn_r, ← htd_r]
        simpa [Nat.cast_mul] using hceil
      have htarg_pos : -Q_INT * 100 < targetHiQ := by
        have h0 : (0 : Int) ≤ targetHiQ := Int.natCast_nonneg _
        have hQneg : -Q_INT * 100 < 0 := by unfold Q_INT; decide
        omega
      have harcs := checkArcBlocks_sound hbk ht hMins hdA2 hdU3 hdV3 hst_le4 htarg htarg_pos hF
        ha2im ha3le ha2L ha2H hu3L hu3H hv3L hv3H ha2b ha3b hcb blocks 0 (360 / st) hLeaf
      rw [Nat.zero_mul, h360, gridAngle_zero ht, gridAngle_360 ht] at harcs
      set c : ℂ := ((cx : ℝ) / (cDen : ℝ)) + ((cy : ℝ) / (cDen : ℝ)) * I
      have hc_lt : ‖c‖ < (rhoOriginScaled : ℝ) / (cDen : ℝ) := by
        have hlt_int : cx * cx + cy * cy < rhoOriginScaled * rhoOriginScaled := by omega
        have hlt_r : (cx : ℝ) ^ 2 + (cy : ℝ) ^ 2 < (rhoOriginScaled : ℝ) ^ 2 := by
          have : ((cx * cx + cy * cy : Int) : ℝ) < ((rhoOriginScaled * rhoOriginScaled : Int) : ℝ) := by exact_mod_cast hlt_int
          simpa [Int.cast_add, Int.cast_mul, sq] using this
        have hcsq : ‖c‖ ^ 2 = ((cx : ℝ) ^ 2 + (cy : ℝ) ^ 2) / (cDen : ℝ) ^ 2 := by
          have hc_eq : c = ⟨(cx : ℝ) / (cDen : ℝ), (cy : ℝ) / (cDen : ℝ)⟩ := by apply Complex.ext <;> simp [c]
          rw [hc_eq, Complex.sq_norm, Complex.normSq_apply]; ring
        have hsq_lt : ‖c‖ ^ 2 < ((rhoOriginScaled : ℝ) / (cDen : ℝ)) ^ 2 := by
          rw [hcsq, div_pow, div_lt_div_iff_of_pos_right (sq_pos_of_pos hcD)]; exact hlt_r
        have hrho_nn : 0 ≤ (rhoOriginScaled : ℝ) / (cDen : ℝ) := by unfold rhoOriginScaled cDen; norm_num
        nlinarith [norm_nonneg c]
      have hDist : ∀ z ∈ sphere (0 : ℂ) (1 / Real.sqrt 3), (targetNum : ℝ) / (targetDen : ℝ) ≤ ‖F z - c‖ := by
        intro z hz
        rw [mem_sphere_zero_iff_norm] at hz
        set φ : ℝ := Complex.arg z
        set θ : ℝ := if 0 ≤ φ then φ else φ + 2 * Real.pi
        have hφ_gt : -Real.pi < φ := Complex.neg_pi_lt_arg z
        have hφ_le : φ ≤ Real.pi := Complex.arg_le_pi z
        have hθ_mem : θ ∈ Ico 0 (2 * Real.pi) := by
          show (if 0 ≤ φ then φ else φ + 2 * Real.pi) ∈ Ico 0 (2 * Real.pi)
          split_ifs with h0
          · exact ⟨h0, by linarith [Real.pi_pos]⟩
          · exact ⟨by linarith, by linarith⟩
        have hz_eq : ((1 / Real.sqrt 3 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) = z := by
          have hexp : Complex.exp ((θ : ℂ) * I) = Complex.exp ((φ : ℂ) * I) := by
            by_cases h0 : 0 ≤ φ
            · simp [θ, h0]
            · simp only [θ, h0, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
              rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          rw [hexp, ← hz]
          exact Complex.norm_mul_exp_arg_mul_I z
        rw [← hz_eq]
        exact harcs θ hθ_mem
      have hρ₀_pos : (0 : ℝ) < (rhoOriginScaled : ℝ) / (cDen : ℝ) := by unfold rhoOriginScaled cDen; norm_num
      have hR_pos : (0 : ℝ) < (targetNum : ℝ) / (targetDen : ℝ) := by unfold targetNum targetDen; norm_num
      exact schlicht_disk_of_sphere_bounds hF hρ₀_pos hR_pos hc_lt hOrig hDist

end C57a.Bloch
