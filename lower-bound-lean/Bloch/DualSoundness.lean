module

public import Bloch.Analysis
public import Bloch.Arithmetic

@[expose] public section

namespace C57a.Bloch

open Complex Metric Set Filter Topology Real


noncomputable def qVal (x : Int) : ℝ := (x : ℝ) / (Q_NAT : ℝ)
noncomputable def sVal (x : Int) : ℝ := (x : ℝ) / (S_NAT : ℝ)
noncomputable def boxRatVal (q : BoxRat) : ℝ := (q.num : ℝ) / (q.den : ℝ)

lemma Q_NAT_pos_r : (0 : ℝ) < (Q_NAT : ℝ) := by unfold Q_NAT; norm_num
lemma S_NAT_pos_r : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
lemma QS_VAL_pos_r : (0 : ℝ) < (QS_VAL : ℝ) := by unfold QS_VAL; norm_num
lemma cDen_pos_r : (0 : ℝ) < (cDen : ℝ) := by unfold cDen; norm_num

lemma Q_INT_eq_Q_NAT : (Q_INT : ℝ) = (Q_NAT : ℝ) := by unfold Q_INT Q_NAT; norm_num
lemma S_INT_eq_S_NAT : (S_INT : ℝ) = (S_NAT : ℝ) := by unfold S_INT S_NAT; norm_num
lemma S_eq_Q_mul_QS : (S_NAT : ℝ) = (Q_NAT : ℝ) * (QS_VAL : ℝ) := by
  unfold S_NAT Q_NAT QS_VAL; norm_num
lemma S_eq_Q_mul_QS_c : (S_NAT : ℂ) = (Q_NAT : ℂ) * (QS_VAL : ℂ) := by
  exact_mod_cast S_eq_Q_mul_QS
lemma SC_DIV_mul_S_eq_Q3 : (SC_DIV : ℝ) * (S_NAT : ℝ) = (Q_NAT : ℝ) ^ 3 := by
  unfold SC_DIV S_NAT Q_NAT; norm_num

lemma natAbs_cast_real (x : Int) : (x.natAbs : ℝ) = |(x : ℝ)| := by
  cases x with
  | ofNat n => simp [abs_of_nonneg]
  | negSucc n =>
    simp only [Int.natAbs_negSucc, Int.cast_negSucc]
    rw [abs_of_neg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])]
    push_cast; ring

lemma div_natCast_re (z : ℂ) (n : ℕ) : (z / ((n : ℝ) : ℂ)).re = z.re / (n : ℝ) :=
  Complex.div_ofReal_re z (n : ℝ)

lemma div_natCast_im (z : ℂ) (n : ℕ) : (z / ((n : ℝ) : ℂ)).im = z.im / (n : ℝ) :=
  Complex.div_ofReal_im z (n : ℝ)

lemma dir_norm_le_one (cd sd : Int)
    (hdir : cd.natAbs * cd.natAbs + sd.natAbs * sd.natAbs ≤ Q_NAT * Q_NAT) :
    ‖(⟨qVal cd, qVal sd⟩ : ℂ)‖ ≤ 1 := by
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  have hr : (cd : ℝ) ^ 2 + (sd : ℝ) ^ 2 ≤ (Q_NAT : ℝ) ^ 2 := by
    have h1 : ((cd.natAbs * cd.natAbs + sd.natAbs * sd.natAbs : ℕ) : ℝ) ≤
        ((Q_NAT * Q_NAT : ℕ) : ℝ) := by exact_mod_cast hdir
    push_cast at h1
    rw [natAbs_cast_real cd, natAbs_cast_real sd] at h1
    nlinarith [sq_abs (cd : ℝ), sq_abs (sd : ℝ)]
  have hsq : ‖(⟨qVal cd, qVal sd⟩ : ℂ)‖ ^ 2 ≤ 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [qVal]
    rw [show (cd : ℝ) / (Q_NAT : ℝ) * ((cd : ℝ) / (Q_NAT : ℝ)) +
        (sd : ℝ) / (Q_NAT : ℝ) * ((sd : ℝ) / (Q_NAT : ℝ)) =
        ((cd : ℝ) ^ 2 + (sd : ℝ) ^ 2) / (Q_NAT : ℝ) ^ 2 by ring]
    rw [div_le_iff₀ (sq_pos_of_pos hQ)]
    linarith
  nlinarith [norm_nonneg (⟨qVal cd, qVal sd⟩ : ℂ)]


lemma divPow2Floor_bounds (x : Int) (d : Nat) (hd : 0 < d) :
    (x : ℝ) / (d : ℝ) - 1 < (divPow2Floor x d : ℝ) ∧
    (divPow2Floor x d : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  cases x with
  | ofNat n =>
    simp only [divPow2Floor, Int.ofNat_eq_natCast, Int.cast_natCast]
    have hdm : d * (n / d) + n % d = n := Nat.div_add_mod n d
    have hlt : n % d < d := Nat.mod_lt n hd
    have hdm_r : (d : ℝ) * ((n / d : ℕ) : ℝ) + ((n % d : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast hdm
    have hlt_r : ((n % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hlt
    have hnn_r : (0 : ℝ) ≤ ((n % d : ℕ) : ℝ) := Nat.cast_nonneg _
    constructor
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hdr]; nlinarith
    · rw [le_div_iff₀ hdr]; nlinarith
  | negSucc n =>
    simp only [divPow2Floor, Int.cast_negSucc]
    have hdm : d * (n / d) + n % d = n := Nat.div_add_mod n d
    have hlt : n % d < d := Nat.mod_lt n hd
    have hdm_r : (d : ℝ) * ((n / d : ℕ) : ℝ) + ((n % d : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast hdm
    have hlt_r : ((n % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hlt
    have hnn_r : (0 : ℝ) ≤ ((n % d : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle1 : ((n % d : ℕ) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hlt
    constructor
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hdr]; push_cast; nlinarith
    · rw [le_div_iff₀ hdr]; push_cast; nlinarith

lemma divPow2Floor_abs_err (x : Int) (d : Nat) (hd : 0 < d) :
    |(divPow2Floor x d : ℝ) - (x : ℝ) / (d : ℝ)| ≤ 1 := by
  have hb := divPow2Floor_bounds x d hd
  rw [abs_le]; constructor <;> linarith

lemma divCeilNat_spec (a b : Nat) (hb : 0 < b) :
    (a : ℝ) ≤ (divCeilNat a b : ℝ) * (b : ℝ) := by
  have hnat : a ≤ divCeilNat a b * b := by
    unfold divCeilNat
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    have h3 : (a + b - 1) / b * b = b * ((a + b - 1) / b) := Nat.mul_comm _ _
    omega
  exact_mod_cast hnat

lemma newtonStep_pos (n g : Nat) (hg : 0 < g) : 0 < newtonStep n g := by
  unfold newtonStep
  have hne : (g == 0) = false := by simp [Nat.ne_of_gt hg]
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  have h2 : 2 ≤ g + (n + g - 1) / g + 1 := by
    have := Nat.zero_le ((n + g - 1) / g)
    omega
  exact Nat.div_pos h2 (by decide)

lemma newtonStep_sq_ge (n g : Nat) (hg : 0 < g) :
    n ≤ newtonStep n g * newtonStep n g := by
  unfold newtonStep
  have hne : (g == 0) = false := by simp [Nat.ne_of_gt hg]
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  set q := (n + g - 1) / g
  set s := (g + q + 1) / 2
  have hq : n ≤ q * g := by
    have h1 := Nat.div_add_mod (n + g - 1) g
    have h2 := Nat.mod_lt (n + g - 1) hg
    have h3 : q * g = g * q := Nat.mul_comm q g
    have h1' : g * q + (n + g - 1) % g = n + g - 1 := h1
    omega
  have hs : g + q ≤ 2 * s := by omega
  have h4 : 4 * n ≤ 4 * (s * s) := by
    have h1 : 4 * n ≤ 4 * (g * q) := by
      have : g * q = q * g := Nat.mul_comm g q
      omega
    have h2 : 4 * (g * q) ≤ (g + q) * (g + q) := by
      zify; nlinarith [sq_nonneg ((g : ℤ) - (q : ℤ))]
    have h3 : (g + q) * (g + q) ≤ (2 * s) * (2 * s) := Nat.mul_le_mul hs hs
    linarith
  omega

lemma normCeil_sq_ge (x y : Int) :
    x.natAbs * x.natAbs + y.natAbs * y.natAbs ≤ normCeil x y * normCeil x y := by
  unfold normCeil
  set a := x.natAbs
  set b := y.natAbs
  by_cases hz : a = 0 ∧ b = 0
  · rcases hz with ⟨ha, hb⟩; simp [ha, hb]
  · have hcond : (a == 0 && b == 0) = false := by
      cases ha : a == 0 <;> cases hb : b == 0 <;> simp_all
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    set big := if a ≥ b then a else b
    set sml := if a ≥ b then b else a
    set n := a * a + b * b
    set g0 := big + sml * sml / (2 * big) + 1
    have hg0 : 0 < g0 := Nat.succ_pos _
    have hg1 : 0 < newtonStep n g0 := newtonStep_pos n g0 hg0
    have hg2 : 0 < newtonStep n (newtonStep n g0) := newtonStep_pos n _ hg1
    have hg3 : 0 < newtonStep n (newtonStep n (newtonStep n g0)) := newtonStep_pos n _ hg2
    exact newtonStep_sq_ge n _ hg3

lemma normCeil_ge_norm (x y : Int) :
    ‖(⟨(x : ℝ), (y : ℝ)⟩ : ℂ)‖ ≤ (normCeil x y : ℝ) := by
  have hnat := normCeil_sq_ge x y
  have hr : ((x.natAbs * x.natAbs + y.natAbs * y.natAbs : ℕ) : ℝ) ≤
      ((normCeil x y * normCeil x y : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hr
  rw [natAbs_cast_real x, natAbs_cast_real y] at hr
  have hsq : ‖(⟨(x : ℝ), (y : ℝ)⟩ : ℂ)‖ ^ 2 ≤ (normCeil x y : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_abs (x : ℝ), sq_abs (y : ℝ)]
  nlinarith [norm_nonneg (⟨(x : ℝ), (y : ℝ)⟩ : ℂ), Nat.cast_nonneg (α := ℝ) (normCeil x y)]

lemma normCeil_ge_norm_sub (x y : Int) :
    ‖(⟨(x : ℝ), -(y : ℝ)⟩ : ℂ)‖ ≤ (normCeil x y : ℝ) := by
  have heq : ‖(⟨(x : ℝ), -(y : ℝ)⟩ : ℂ)‖ = ‖(⟨(x : ℝ), (y : ℝ)⟩ : ℂ)‖ := by
    have hsq : ‖(⟨(x : ℝ), -(y : ℝ)⟩ : ℂ)‖ ^ 2 = ‖(⟨(x : ℝ), (y : ℝ)⟩ : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg (⟨(x : ℝ), -(y : ℝ)⟩ : ℂ), norm_nonneg (⟨(x : ℝ), (y : ℝ)⟩ : ℂ)]
  rw [heq]; exact normCeil_ge_norm x y

lemma r0_bounds :
    (r0Lo52 : ℝ) / (S_NAT : ℝ) < 1 / Real.sqrt 3 ∧
    1 / Real.sqrt 3 < (r0Hi52 : ℝ) / (S_NAT : ℝ) := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (3 : ℝ) * (r0Lo52 : ℝ) * (r0Lo52 : ℝ) < (S_NAT : ℝ) * (S_NAT : ℝ) := by
    exact_mod_cast r0_bracket_nat.1
  have h2 : (S_NAT : ℝ) * (S_NAT : ℝ) < (3 : ℝ) * (r0Hi52 : ℝ) * (r0Hi52 : ℝ) := by
    exact_mod_cast r0_bracket_nat.2
  constructor
  · rw [div_lt_div_iff₀ hS hs3, one_mul]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r0Lo52) hs3.le]
  · rw [div_lt_div_iff₀ hs3 hS, one_mul]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r0Hi52) hs3.le]

lemma eHalf_bound : Real.exp 1 / 2 ≤ (eHalfNum : ℝ) / (eHalfDen : ℝ) := by
  have he := Real.exp_one_lt_d9
  unfold eHalfNum eHalfDen
  linarith

lemma mulHi52_spec (a b : Nat) :
    ((a : ℝ) / (S_NAT : ℝ)) * ((b : ℝ) / (S_NAT : ℝ)) ≤ (mulHi52 a b : ℝ) / (S_NAT : ℝ) := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  have hSpos : 0 < S_NAT := by unfold S_NAT; decide
  have hnat : a * b < mulHi52 a b * S_NAT := by
    unfold mulHi52
    have h1 := Nat.div_add_mod (a * b) S_NAT
    have h2 := Nat.mod_lt (a * b) hSpos
    have : ((a * b) / S_NAT + 1) * S_NAT = S_NAT * ((a * b) / S_NAT) + S_NAT := by ring
    omega
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]
  have hr : (a : ℝ) * (b : ℝ) ≤ (mulHi52 a b : ℝ) * (S_NAT : ℝ) := by exact_mod_cast hnat.le
  nlinarith [mul_le_mul_of_nonneg_right hr hS.le]

lemma mulLo52_spec (a b : Nat) :
    (mulLo52 a b : ℝ) / (S_NAT : ℝ) ≤ ((a : ℝ) / (S_NAT : ℝ)) * ((b : ℝ) / (S_NAT : ℝ)) := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  have hnat : mulLo52 a b * S_NAT ≤ a * b := by
    unfold mulLo52
    simpa [Nat.mul_comm] using Nat.mul_div_le (a * b) S_NAT
  rw [div_mul_div_comm, div_le_div_iff₀ hS (mul_pos hS hS)]
  have hr : (mulLo52 a b : ℝ) * (S_NAT : ℝ) ≤ (a : ℝ) * (b : ℝ) := by exact_mod_cast hnat
  nlinarith [mul_le_mul_of_nonneg_right hr hS.le]

lemma r0Lo8_spec : (r0Lo8 : ℝ) / (S_NAT : ℝ) ≤ (1 / Real.sqrt 3) ^ 8 := by
  have hr := r0_bounds.1.le
  have hnn : (0 : ℝ) ≤ (r0Lo52 : ℝ) / (S_NAT : ℝ) := by positivity
  unfold r0Lo8
  set r2 := mulLo52 r0Lo52 r0Lo52
  set r4 := mulLo52 r2 r2
  have h2 : (r2 : ℝ) / (S_NAT : ℝ) ≤ (1 / Real.sqrt 3) ^ 2 := by
    calc (r2 : ℝ) / (S_NAT : ℝ)
        ≤ ((r0Lo52 : ℝ) / (S_NAT : ℝ)) * ((r0Lo52 : ℝ) / (S_NAT : ℝ)) := mulLo52_spec _ _
      _ ≤ (1 / Real.sqrt 3) * (1 / Real.sqrt 3) := mul_le_mul hr hr hnn (by positivity)
      _ = (1 / Real.sqrt 3) ^ 2 := by ring
  have h4 : (r4 : ℝ) / (S_NAT : ℝ) ≤ (1 / Real.sqrt 3) ^ 4 := by
    calc (r4 : ℝ) / (S_NAT : ℝ)
        ≤ ((r2 : ℝ) / (S_NAT : ℝ)) * ((r2 : ℝ) / (S_NAT : ℝ)) := mulLo52_spec _ _
      _ ≤ (1 / Real.sqrt 3) ^ 2 * (1 / Real.sqrt 3) ^ 2 := mul_le_mul h2 h2 (by positivity) (by positivity)
      _ = (1 / Real.sqrt 3) ^ 4 := by ring
  calc (mulLo52 r4 r4 : ℝ) / (S_NAT : ℝ)
      ≤ ((r4 : ℝ) / (S_NAT : ℝ)) * ((r4 : ℝ) / (S_NAT : ℝ)) := mulLo52_spec _ _
    _ ≤ (1 / Real.sqrt 3) ^ 4 * (1 / Real.sqrt 3) ^ 4 := mul_le_mul h4 h4 (by positivity) (by positivity)
    _ = (1 / Real.sqrt 3) ^ 8 := by ring

lemma r0Hi8_spec : (1 / Real.sqrt 3) ^ 8 ≤ (r0Hi8 : ℝ) / (S_NAT : ℝ) := by
  have hr := r0_bounds.2.le
  have hnn : (0 : ℝ) ≤ 1 / Real.sqrt 3 := by positivity
  unfold r0Hi8
  set r2 := mulHi52 r0Hi52 r0Hi52
  set r4 := mulHi52 r2 r2
  have h2 : (1 / Real.sqrt 3) ^ 2 ≤ (r2 : ℝ) / (S_NAT : ℝ) := by
    calc (1 / Real.sqrt 3) ^ 2 = (1 / Real.sqrt 3) * (1 / Real.sqrt 3) := by ring
      _ ≤ ((r0Hi52 : ℝ) / (S_NAT : ℝ)) * ((r0Hi52 : ℝ) / (S_NAT : ℝ)) :=
          mul_le_mul hr hr hnn (by positivity)
      _ ≤ (r2 : ℝ) / (S_NAT : ℝ) := mulHi52_spec _ _
  have h4 : (1 / Real.sqrt 3) ^ 4 ≤ (r4 : ℝ) / (S_NAT : ℝ) := by
    calc (1 / Real.sqrt 3) ^ 4 = (1 / Real.sqrt 3) ^ 2 * (1 / Real.sqrt 3) ^ 2 := by ring
      _ ≤ ((r2 : ℝ) / (S_NAT : ℝ)) * ((r2 : ℝ) / (S_NAT : ℝ)) :=
          mul_le_mul h2 h2 (by positivity) (by positivity)
      _ ≤ (r4 : ℝ) / (S_NAT : ℝ) := mulHi52_spec _ _
  calc (1 / Real.sqrt 3) ^ 8 = (1 / Real.sqrt 3) ^ 4 * (1 / Real.sqrt 3) ^ 4 := by ring
    _ ≤ ((r4 : ℝ) / (S_NAT : ℝ)) * ((r4 : ℝ) / (S_NAT : ℝ)) :=
        mul_le_mul h4 h4 (by positivity) (by positivity)
    _ ≤ (mulHi52 r4 r4 : ℝ) / (S_NAT : ℝ) := mulHi52_spec _ _

lemma powHi52_spec : ∀ (f base n acc : Nat) (x a : ℝ),
    n < 2 ^ f → 0 ≤ x → x ≤ (base : ℝ) / (S_NAT : ℝ) →
    0 ≤ a → a ≤ (acc : ℝ) / (S_NAT : ℝ) →
    a * x ^ n ≤ (powHi52 f base n acc : ℝ) / (S_NAT : ℝ)
  | 0, _, n, _, _, _, hlt, _, _, _, ha => by
    have hn : n = 0 := by omega
    subst hn; simpa [powHi52] using ha
  | f + 1, base, n, acc, x, a, hlt, hx0, hxb, ha0, ha => by
    unfold powHi52
    have hdiv_lt : n / 2 < 2 ^ f := by
      have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      omega
    have hsq : x ^ 2 ≤ (mulHi52 base base : ℝ) / (S_NAT : ℝ) := by
      calc x ^ 2 = x * x := by ring
        _ ≤ ((base : ℝ) / (S_NAT : ℝ)) * ((base : ℝ) / (S_NAT : ℝ)) :=
            mul_le_mul hxb hxb hx0 (by positivity)
        _ ≤ (mulHi52 base base : ℝ) / (S_NAT : ℝ) := mulHi52_spec base base
    have hnd : n = 2 * (n / 2) + n % 2 := by omega
    by_cases hodd : n % 2 = 1
    · have hcond : (n % 2 == 1) = true := by simp [hodd]
      simp only [hcond, ↓reduceIte]
      have hax : a * x ≤ (mulHi52 acc base : ℝ) / (S_NAT : ℝ) := by
        calc a * x ≤ ((acc : ℝ) / (S_NAT : ℝ)) * ((base : ℝ) / (S_NAT : ℝ)) :=
              mul_le_mul ha hxb hx0 (by positivity)
          _ ≤ (mulHi52 acc base : ℝ) / (S_NAT : ℝ) := mulHi52_spec acc base
      have heq : a * x ^ n = (a * x) * (x ^ 2) ^ (n / 2) := by
        conv_lhs => rw [hnd, hodd]
        rw [pow_add, pow_one, pow_mul]; ring
      rw [heq]
      exact powHi52_spec f (mulHi52 base base) (n / 2) (mulHi52 acc base) (x ^ 2) (a * x)
        hdiv_lt (sq_nonneg x) hsq (mul_nonneg ha0 hx0) hax
    · have heven : n % 2 = 0 := by omega
      have hcond : (n % 2 == 1) = false := by simp [heven]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have heq : a * x ^ n = a * (x ^ 2) ^ (n / 2) := by
        conv_lhs => rw [hnd, heven, add_zero, pow_mul]
      rw [heq]
      exact powHi52_spec f (mulHi52 base base) (n / 2) acc (x ^ 2) a
        hdiv_lt (sq_nonneg x) hsq ha0 ha


lemma dropNat_eq_drop : ∀ (n : Nat) (xs : List α), dropNat n xs = xs.drop n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => dropNat_eq_drop n xs

lemma checkCauchyListAux_get : ∀ (start : Nat) (bks : List Nat),
    checkCauchyListAux start bks = true →
    ∀ j : Nat, j < bks.length → checkCauchyEntry (start + j) (bks.getD j 0) = true
  | _, [], _, j, hj => by simp at hj
  | start, bk :: rest, h, j, hj => by
    unfold checkCauchyListAux at h
    cases hc : checkCauchyEntry start bk with
    | false => simp [hc] at h
    | true =>
      simp only [hc, ↓reduceIte] at h
      cases j with
      | zero => simpa using hc
      | succ j' =>
        have hlen : j' < rest.length := by simpa using hj
        have ih := checkCauchyListAux_get (start + 1) rest h j' hlen
        have heq : start + (j' + 1) = start + 1 + j' := by omega
        simpa [heq] using ih

lemma checkCauchyList_bound {bks : List Nat} (h : checkCauchyList bks = true)
    {F : ℂ → ℂ} (hF : InBlochClass F) {k : Nat} (hk4 : 4 ≤ k) (hkK : k ≤ maxK) :
    ‖taylorCoeff (deriv F) k‖ ≤ ((bks.getD k 0 : ℝ) / (Q_NAT : ℝ)) := by
  unfold checkCauchyList at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hk_lt : k < bks.length := by omega
  have hchk := checkCauchyListAux_get 0 bks h.2 k hk_lt
  simp only [Nat.zero_add] at hchk
  unfold checkCauchyEntry at hchk
  have hnot : ¬(k < 4) := by omega
  simp only [hnot, ↓reduceIte, decide_eq_true_eq] at hchk
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  have hkk_pos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos (by exact_mod_cast (show 0 < k by omega)) k
  have hcauchy := bloch_coeff_cauchy_sq hF (show 1 ≤ k by omega)
  have hr : ((k + 2 : ℕ) : ℝ) ^ (k + 2) * (Q_NAT : ℝ) ^ 2 ≤
      ((bks.getD k 0 : ℕ) : ℝ) ^ 2 * (4 * (k : ℝ) ^ k) := by
    simp only [Nat.pow_eq] at hchk
    have h1 : (((k + 2) ^ (k + 2) * (Q_NAT * Q_NAT) : ℕ) : ℝ) ≤
        ((bks.getD k 0 * bks.getD k 0 * (4 * k ^ k) : ℕ) : ℝ) := by exact_mod_cast hchk
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
    nlinarith
  have hsq : ‖taylorCoeff (deriv F) k‖ ^ 2 ≤ ((bks.getD k 0 : ℝ) / (Q_NAT : ℝ)) ^ 2 := by
    have hcauchy' : ‖taylorCoeff (deriv F) k‖ ^ 2 * (4 * (k : ℝ) ^ k) ≤ ((k + 2 : ℕ) : ℝ) ^ (k + 2) := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using hcauchy
    have h4k : 0 < 4 * (k : ℝ) ^ k := by positivity
    have hmul : ‖taylorCoeff (deriv F) k‖ ^ 2 * (4 * (k : ℝ) ^ k) * (Q_NAT : ℝ) ^ 2 ≤
        ((bks.getD k 0 : ℕ) : ℝ) ^ 2 * (4 * (k : ℝ) ^ k) := by
      calc _ ≤ ((k + 2 : ℕ) : ℝ) ^ (k + 2) * (Q_NAT : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hcauchy' (sq_nonneg _)
        _ ≤ _ := hr
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hQ)]
    nlinarith
  nlinarith [norm_nonneg (taylorCoeff (deriv F) k), div_nonneg (Nat.cast_nonneg (α := ℝ) (bks.getD k 0)) hQ.le]


noncomputable def ptZ (pt : DualSample) : ℂ := ⟨qVal pt.zx, qVal pt.zy⟩
noncomputable def ptU (pt : DualSample) : ℂ := ⟨qVal pt.ux, qVal pt.uy⟩
noncomputable def ptScale (pt : DualSample) : ℝ :=
  ((pt.lam : ℝ) / (Q_NAT : ℝ)) * (1 - ‖ptZ pt‖ ^ 2)
noncomputable def ptExactMode (pt : DualSample) (k : ℕ) : ℂ :=
  (ptScale pt : ℂ) * (ptU pt * (ptZ pt) ^ k)

lemma cMulS_err_tight (wx wy zx zy : Int) :
    let (rx, ry) := cMulS wx wy zx zy
    ‖(⟨(rx : ℝ), (ry : ℝ)⟩ : ℂ) / (S_NAT : ℝ) -
      ((⟨(wx : ℝ), (wy : ℝ)⟩ : ℂ) / (S_NAT : ℝ)) *
      ((⟨(zx : ℝ), (zy : ℝ)⟩ : ℂ) / (S_NAT : ℝ))‖ ≤ (3 / 2 : ℝ) / (S_NAT : ℝ) := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  have hSpos : 0 < S_NAT := by unfold S_NAT; decide
  simp only [cMulS]
  set rx := divPow2Floor (wx * zx - wy * zy) S_NAT
  set ry := divPow2Floor (wx * zy + wy * zx) S_NAT
  have hre_err : |(rx : ℝ) - ((wx * zx - wy * zy : Int) : ℝ) / (S_NAT : ℝ)| ≤ 1 :=
    divPow2Floor_abs_err _ S_NAT hSpos
  have him_err : |(ry : ℝ) - ((wx * zy + wy * zx : Int) : ℝ) / (S_NAT : ℝ)| ≤ 1 :=
    divPow2Floor_abs_err _ S_NAT hSpos
  set diff : ℂ :=
    (⟨(rx : ℝ), (ry : ℝ)⟩ : ℂ) / (S_NAT : ℝ) -
    ((⟨(wx : ℝ), (wy : ℝ)⟩ : ℂ) / (S_NAT : ℝ)) *
    ((⟨(zx : ℝ), (zy : ℝ)⟩ : ℂ) / (S_NAT : ℝ))
  have hdiff_re : diff.re = ((rx : ℝ) - ((wx * zx - wy * zy : Int) : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ) := by
    simp only [diff, Complex.sub_re, div_natCast_re, Complex.mul_re, div_natCast_im]
    push_cast; field_simp [hS.ne']
  have hdiff_im : diff.im = ((ry : ℝ) - ((wx * zy + wy * zx : Int) : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ) := by
    simp only [diff, Complex.sub_im, div_natCast_im, Complex.mul_im, div_natCast_re]
    push_cast; field_simp [hS.ne']
  have hsq : ‖diff‖ ^ 2 ≤ ((3 / 2 : ℝ) / (S_NAT : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hdiff_re, hdiff_im]
    have ha : ((rx : ℝ) - ((wx * zx - wy * zy : Int) : ℝ) / (S_NAT : ℝ)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((rx : ℝ) - ((wx * zx - wy * zy : Int) : ℝ) / (S_NAT : ℝ)), hre_err]
    have hb : ((ry : ℝ) - ((wx * zy + wy * zx : Int) : ℝ) / (S_NAT : ℝ)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((ry : ℝ) - ((wx * zy + wy * zx : Int) : ℝ) / (S_NAT : ℝ)), him_err]
    rw [show ((rx : ℝ) - ((wx * zx - wy * zy : Int) : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ) *
        (((rx : ℝ) - ((wx * zx - wy * zy : Int) : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ)) +
        ((ry : ℝ) - ((wx * zy + wy * zx : Int) : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ) *
        (((ry : ℝ) - ((wx * zy + wy * zx : Int) : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ)) =
        (((rx : ℝ) - ((wx * zx - wy * zy : Int) : ℝ) / (S_NAT : ℝ)) ^ 2 +
         ((ry : ℝ) - ((wx * zy + wy * zx : Int) : ℝ) / (S_NAT : ℝ)) ^ 2) / (S_NAT : ℝ) ^ 2 by ring]
    rw [div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos hS)]
    linarith
  nlinarith [norm_nonneg diff, div_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hS.le]

lemma cMulS_err (wx wy zx zy : Int) :
    let (rx, ry) := cMulS wx wy zx zy
    ‖(⟨(rx : ℝ), (ry : ℝ)⟩ : ℂ) / (S_NAT : ℝ) -
      ((⟨(wx : ℝ), (wy : ℝ)⟩ : ℂ) / (S_NAT : ℝ)) *
      ((⟨(zx : ℝ), (zy : ℝ)⟩ : ℂ) / (S_NAT : ℝ))‖ ≤ 2 / (S_NAT : ℝ) := by
  have h := cMulS_err_tight wx wy zx zy
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  exact le_trans h (div_le_div_of_nonneg_right (by norm_num) hS.le)

lemma cMulS_step_err {wx wy zx zy : Int} {wE zE : ℂ} {ew ez : ℝ}
    (hw : ‖(⟨(wx : ℝ), (wy : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - wE‖ ≤ ew / (S_NAT : ℝ))
    (hz : ‖(⟨(zx : ℝ), (zy : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - zE‖ ≤ ez / (S_NAT : ℝ))
    (hz_norm : ‖(⟨(zx : ℝ), (zy : ℝ)⟩ : ℂ) / (S_NAT : ℝ)‖ ≤ 1)
    (hwE_norm : ‖wE‖ ≤ 1)
    (hew : 0 ≤ ew) :
    let (rx, ry) := cMulS wx wy zx zy
    ‖(⟨(rx : ℝ), (ry : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - wE * zE‖ ≤ (ew + ez + 2) / (S_NAT : ℝ) := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  set wA : ℂ := (⟨(wx : ℝ), (wy : ℝ)⟩ : ℂ) / (S_NAT : ℝ)
  set zA : ℂ := (⟨(zx : ℝ), (zy : ℝ)⟩ : ℂ) / (S_NAT : ℝ)
  set rA : ℂ := (⟨((cMulS wx wy zx zy).1 : ℝ), ((cMulS wx wy zx zy).2 : ℝ)⟩ : ℂ) / (S_NAT : ℝ)
  have hmul_err : ‖rA - wA * zA‖ ≤ 2 / (S_NAT : ℝ) := cMulS_err wx wy zx zy
  have hsplit : rA - wE * zE = (rA - wA * zA) + (wA - wE) * zA + wE * (zA - zE) := by ring
  have h1 : ‖(wA - wE) * zA‖ ≤ ew / (S_NAT : ℝ) := by
    rw [norm_mul]
    calc ‖wA - wE‖ * ‖zA‖ ≤ (ew / (S_NAT : ℝ)) * 1 :=
          mul_le_mul hw hz_norm (norm_nonneg _) (div_nonneg hew hS.le)
      _ = ew / (S_NAT : ℝ) := mul_one _
  have h2 : ‖wE * (zA - zE)‖ ≤ ez / (S_NAT : ℝ) := by
    rw [norm_mul]
    calc ‖wE‖ * ‖zA - zE‖ ≤ 1 * (ez / (S_NAT : ℝ)) :=
          mul_le_mul hwE_norm hz (norm_nonneg _) zero_le_one
      _ = ez / (S_NAT : ℝ) := one_mul _
  have htri : ‖rA - wE * zE‖ ≤ ‖rA - wA * zA‖ + ‖(wA - wE) * zA‖ + ‖wE * (zA - zE)‖ := by
    rw [hsplit]
    exact le_trans (norm_add_le _ _) (add_le_add_left (norm_add_le _ _) _)
  have hsum : 2 / (S_NAT : ℝ) + ew / (S_NAT : ℝ) + ez / (S_NAT : ℝ) = (ew + ez + 2) / (S_NAT : ℝ) := by
    ring
  change ‖rA - wE * zE‖ ≤ (ew + ez + 2) / (S_NAT : ℝ)
  linarith

lemma cPow8S_err {zx zy : Int} {z : ℂ}
    (hz_eq : (⟨(zx : ℝ), (zy : ℝ)⟩ : ℂ) / (S_NAT : ℝ) = z)
    (hz_le : ‖z‖ ≤ 1) :
    let (x8, y8) := cPow8S zx zy
    ‖(⟨(x8 : ℝ), (y8 : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - z ^ 8‖ ≤ 14 / (S_NAT : ℝ) := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  have hSbig : (1000 : ℝ) ≤ (S_NAT : ℝ) := by unfold S_NAT; norm_num
  unfold cPow8S
  set p2 := cMulS zx zy zx zy
  set p4 := cMulS p2.1 p2.2 p2.1 p2.2
  set p8 := cMulS p4.1 p4.2 p4.1 p4.2
  set z2A : ℂ := (⟨(p2.1 : ℝ), (p2.2 : ℝ)⟩ : ℂ) / (S_NAT : ℝ)
  set z4A : ℂ := (⟨(p4.1 : ℝ), (p4.2 : ℝ)⟩ : ℂ) / (S_NAT : ℝ)
  set z8A : ℂ := (⟨(p8.1 : ℝ), (p8.2 : ℝ)⟩ : ℂ) / (S_NAT : ℝ)
  have he2 : ‖z2A - z ^ 2‖ ≤ (3 / 2 : ℝ) / (S_NAT : ℝ) := by
    have h := cMulS_err_tight zx zy zx zy
    rw [hz_eq, ← sq] at h; exact h
  have hz2_le : ‖z ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz_le
  have hz2A_norm : ‖z2A‖ ≤ 1 + (3 / 2 : ℝ) / (S_NAT : ℝ) := by
    have := norm_sub_norm_le z2A (z ^ 2); linarith
  have he4 : ‖z4A - z ^ 4‖ ≤ 5 / (S_NAT : ℝ) := by
    have hmul : ‖z4A - z2A * z2A‖ ≤ (3 / 2 : ℝ) / (S_NAT : ℝ) := cMulS_err_tight p2.1 p2.2 p2.1 p2.2
    have hsplit : z4A - z ^ 4 = (z4A - z2A * z2A) + (z2A - z ^ 2) * (z2A + z ^ 2) := by ring
    have hsum_norm : ‖z2A + z ^ 2‖ ≤ 2 + (3 / 2 : ℝ) / (S_NAT : ℝ) :=
      le_trans (norm_add_le _ _) (by linarith)
    have hprod : ‖(z2A - z ^ 2) * (z2A + z ^ 2)‖ ≤
        ((3 / 2 : ℝ) / (S_NAT : ℝ)) * (2 + (3 / 2 : ℝ) / (S_NAT : ℝ)) := by
      rw [norm_mul]
      exact mul_le_mul he2 hsum_norm (norm_nonneg _) (by positivity)
    have htri : ‖z4A - z ^ 4‖ ≤ ‖z4A - z2A * z2A‖ + ‖(z2A - z ^ 2) * (z2A + z ^ 2)‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have hsmall : ((3 / 2 : ℝ) / (S_NAT : ℝ)) * ((3 / 2 : ℝ) / (S_NAT : ℝ)) ≤ (1 / 2 : ℝ) / (S_NAT : ℝ) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]; nlinarith
    have hcomb : (3 / 2 : ℝ) / (S_NAT : ℝ) + ((3 / 2 : ℝ) / (S_NAT : ℝ)) * (2 + (3 / 2 : ℝ) / (S_NAT : ℝ)) =
        (9 / 2 : ℝ) / (S_NAT : ℝ) + ((3 / 2 : ℝ) / (S_NAT : ℝ)) * ((3 / 2 : ℝ) / (S_NAT : ℝ)) := by ring
    have h5eq : (9 / 2 : ℝ) / (S_NAT : ℝ) + (1 / 2 : ℝ) / (S_NAT : ℝ) = 5 / (S_NAT : ℝ) := by ring
    linarith
  have hz4_le : ‖z ^ 4‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz_le
  have hz4A_norm : ‖z4A‖ ≤ 1 + 5 / (S_NAT : ℝ) := by
    have := norm_sub_norm_le z4A (z ^ 4); linarith
  have hmul8 : ‖z8A - z4A * z4A‖ ≤ (3 / 2 : ℝ) / (S_NAT : ℝ) := cMulS_err_tight p4.1 p4.2 p4.1 p4.2
  have hsplit8 : z8A - z ^ 8 = (z8A - z4A * z4A) + (z4A - z ^ 4) * (z4A + z ^ 4) := by ring
  have hsum8 : ‖z4A + z ^ 4‖ ≤ 2 + 5 / (S_NAT : ℝ) := le_trans (norm_add_le _ _) (by linarith)
  have hprod8 : ‖(z4A - z ^ 4) * (z4A + z ^ 4)‖ ≤ (5 / (S_NAT : ℝ)) * (2 + 5 / (S_NAT : ℝ)) := by
    rw [norm_mul]; exact mul_le_mul he4 hsum8 (norm_nonneg _) (by positivity)
  have htri8 : ‖z8A - z ^ 8‖ ≤ ‖z8A - z4A * z4A‖ + ‖(z4A - z ^ 4) * (z4A + z ^ 4)‖ := by
    rw [hsplit8]; exact norm_add_le _ _
  have hsmall8 : (5 / (S_NAT : ℝ)) * (5 / (S_NAT : ℝ)) ≤ (1 / 2 : ℝ) / (S_NAT : ℝ) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]; nlinarith
  have hcomb8 : (3 / 2 : ℝ) / (S_NAT : ℝ) + (5 / (S_NAT : ℝ)) * (2 + 5 / (S_NAT : ℝ)) =
      (23 / 2 : ℝ) / (S_NAT : ℝ) + (5 / (S_NAT : ℝ)) * (5 / (S_NAT : ℝ)) := by ring
  have hle14 : (23 / 2 : ℝ) / (S_NAT : ℝ) + (1 / 2 : ℝ) / (S_NAT : ℝ) ≤ 14 / (S_NAT : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hS.le
  change ‖z8A - z ^ 8‖ ≤ 14 / (S_NAT : ℝ)
  linarith


lemma ptZ_norm_le (pt : DualSample)
    (h : pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs ≤ pt.rUb * pt.rUb) :
    ‖ptZ pt‖ ≤ (pt.rUb : ℝ) / (Q_NAT : ℝ) := by
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  have hr : (pt.zx : ℝ) ^ 2 + (pt.zy : ℝ) ^ 2 ≤ (pt.rUb : ℝ) ^ 2 := by
    have h1 : ((pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs : ℕ) : ℝ) ≤
        ((pt.rUb * pt.rUb : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h1
    rw [natAbs_cast_real pt.zx, natAbs_cast_real pt.zy] at h1
    nlinarith [sq_abs (pt.zx : ℝ), sq_abs (pt.zy : ℝ)]
  have hsq : ‖ptZ pt‖ ^ 2 ≤ ((pt.rUb : ℝ) / (Q_NAT : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [ptZ, qVal]
    rw [show (pt.zx : ℝ) / (Q_NAT : ℝ) * ((pt.zx : ℝ) / (Q_NAT : ℝ)) +
        (pt.zy : ℝ) / (Q_NAT : ℝ) * ((pt.zy : ℝ) / (Q_NAT : ℝ)) =
        ((pt.zx : ℝ) ^ 2 + (pt.zy : ℝ) ^ 2) / (Q_NAT : ℝ) ^ 2 by ring]
    rw [div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos hQ)]
    exact hr
  nlinarith [norm_nonneg (ptZ pt), div_nonneg (Nat.cast_nonneg (α := ℝ) pt.rUb) hQ.le]

lemma ptU_norm_le (pt : DualSample)
    (h : pt.ux.natAbs * pt.ux.natAbs + pt.uy.natAbs * pt.uy.natAbs ≤ Q_NAT * Q_NAT) :
    ‖ptU pt‖ ≤ 1 := dir_norm_le_one pt.ux pt.uy h

lemma ptScale_bounds (pt : DualSample)
    (hz2 : pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs ≤ Q_NAT * Q_NAT) :
    let sNum := Q_NAT * Q_NAT - (pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs)
    let scLo := (pt.lam * sNum) / SC_DIV
    (scLo : ℝ) / (S_NAT : ℝ) ≤ ptScale pt ∧
    ptScale pt < ((scLo + 1 : Nat) : ℝ) / (S_NAT : ℝ) := by
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  have hSCpos : 0 < SC_DIV := by unfold SC_DIV; decide
  have hSCr : (0 : ℝ) < (SC_DIV : ℝ) := by exact_mod_cast hSCpos
  set z2 := pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs
  set sNum := Q_NAT * Q_NAT - z2
  set scLo := (pt.lam * sNum) / SC_DIV
  have hz2_r : (z2 : ℝ) = (pt.zx : ℝ) ^ 2 + (pt.zy : ℝ) ^ 2 := by
    simp only [z2]; push_cast
    rw [natAbs_cast_real pt.zx, natAbs_cast_real pt.zy]
    nlinarith [sq_abs (pt.zx : ℝ), sq_abs (pt.zy : ℝ)]
  have hnorm_sq : ‖ptZ pt‖ ^ 2 = (z2 : ℝ) / (Q_NAT : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [ptZ, qVal]
    rw [hz2_r]; ring
  have hsNum_r : (sNum : ℝ) = (Q_NAT : ℝ) ^ 2 - (z2 : ℝ) := by
    have hsub := Nat.cast_sub (R := ℝ) hz2
    simpa [sNum, Nat.cast_mul, sq] using hsub
  have hpt_eq : ptScale pt = ((pt.lam * sNum : ℕ) : ℝ) / ((SC_DIV : ℝ) * (S_NAT : ℝ)) := by
    unfold ptScale
    rw [hnorm_sq, SC_DIV_mul_S_eq_Q3, Nat.cast_mul, hsNum_r]
    field_simp [hQ.ne']
  have hdiv_le : scLo * SC_DIV ≤ pt.lam * sNum := by
    simpa [scLo, Nat.mul_comm] using Nat.mul_div_le (pt.lam * sNum) SC_DIV
  have hdiv_lt : pt.lam * sNum < (scLo + 1) * SC_DIV := by
    have h1 : SC_DIV * scLo + (pt.lam * sNum) % SC_DIV = pt.lam * sNum := Nat.div_add_mod (pt.lam * sNum) SC_DIV
    have h2 := Nat.mod_lt (pt.lam * sNum) hSCpos
    have h3 : (scLo + 1) * SC_DIV = SC_DIV * scLo + SC_DIV := by ring
    omega
  rw [hpt_eq]
  constructor
  · rw [div_le_div_iff₀ hS (mul_pos hSCr hS)]
    have hr : (scLo : ℝ) * (SC_DIV : ℝ) ≤ ((pt.lam * sNum : ℕ) : ℝ) := by exact_mod_cast hdiv_le
    nlinarith [mul_le_mul_of_nonneg_right hr hS.le]
  · rw [div_lt_div_iff₀ (mul_pos hSCr hS) hS]
    have hr : ((pt.lam * sNum : ℕ) : ℝ) < ((scLo + 1 : Nat) : ℝ) * (SC_DIV : ℝ) := by exact_mod_cast hdiv_lt
    nlinarith [mul_lt_mul_of_pos_right hr hS]

lemma weighted_geom_partial_sum_le {c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, (c + (m : ℝ)) * r ^ m ≤ (c * (1 - r) + r) / (1 - r) ^ 2 := by
  have h1mr : 0 < 1 - r := by linarith
  have hgeom : ∀ M : ℕ, ∑ m ∈ Finset.range M, r ^ m ≤ 1 / (1 - r) := fun M => by
    have hid : (1 - r) * (∑ m ∈ Finset.range M, r ^ m) = 1 - r ^ M := by
      have hsub := geom_sum_mul_neg r M; linarith
    have hnn : 0 ≤ r ^ M := pow_nonneg hr0 M
    rw [le_div_iff₀ h1mr]; linarith
  have hmgeom : ∑ m ∈ Finset.range N, (m : ℝ) * r ^ m ≤ r / (1 - r) ^ 2 := by
    have hid : (1 - r) * (∑ m ∈ Finset.range N, (m : ℝ) * r ^ m) =
        r * (∑ m ∈ Finset.range N, r ^ m) - (N : ℝ) * r ^ N := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, mul_add]
        push_cast; rw [pow_succ]; ring
    have h1 : (1 - r) * (∑ m ∈ Finset.range N, (m : ℝ) * r ^ m) ≤ r / (1 - r) := by
      have hnn : 0 ≤ (N : ℝ) * r ^ N := by positivity
      calc (1 - r) * (∑ m ∈ Finset.range N, (m : ℝ) * r ^ m)
          = r * (∑ m ∈ Finset.range N, r ^ m) - (N : ℝ) * r ^ N := hid
        _ ≤ r * (1 / (1 - r)) - 0 := sub_le_sub (mul_le_mul_of_nonneg_left (hgeom N) hr0) hnn
        _ = r / (1 - r) := by ring
    rw [le_div_iff₀ (sq_pos_of_pos h1mr)]
    have h2 := mul_le_mul_of_nonneg_right h1 h1mr.le
    have h3 : (r / (1 - r)) * (1 - r) = r := div_mul_cancel₀ r h1mr.ne'
    linarith
  have hsplit : ∑ m ∈ Finset.range N, (c + (m : ℝ)) * r ^ m =
      c * (∑ m ∈ Finset.range N, r ^ m) + ∑ m ∈ Finset.range N, (m : ℝ) * r ^ m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsplit]
  have h1 : c * (∑ m ∈ Finset.range N, r ^ m) ≤ c / (1 - r) := by
    calc c * (∑ m ∈ Finset.range N, r ^ m) ≤ c * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left (hgeom N) hc
      _ = c / (1 - r) := by ring
  calc c * (∑ m ∈ Finset.range N, r ^ m) + ∑ m ∈ Finset.range N, (m : ℝ) * r ^ m
      ≤ c / (1 - r) + r / (1 - r) ^ 2 := add_le_add h1 hmgeom
    _ = (c * (1 - r) + r) / (1 - r) ^ 2 := by field_simp [h1mr.ne']

lemma point_bloch_ineq {F : ℂ → ℂ} (hF : InBlochClass F) (K : Nat) (hK : K ≤ maxK) (pt : DualSample)
    (hr0 : 0 < pt.rUb) (hr1 : pt.rUb < Q_NAT)
    (hz2 : pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs ≤ pt.rUb * pt.rUb)
    (hu2 : pt.ux.natAbs * pt.ux.natAbs + pt.uy.natAbs * pt.uy.natAbs ≤ Q_NAT * Q_NAT) :
    let z2 := pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs
    let scHi : Nat := (pt.lam * (Q_NAT * Q_NAT - z2)) / SC_DIV + 1
    let rPowHi := powHi52 8 (pt.rUb * 65536) (K + 1) S_NAT
    let omr := Q_NAT - pt.rUb
    let brCeil := divCeilNat ((K + 3) * Q_NAT * omr + pt.rUb * Q_NAT) (omr * omr)
    let scR := (scHi * rPowHi) / S_NAT + 1
    let tail52 := divCeilNat (scR * brCeil * eHalfNum) eHalfDen
    (∑ k ∈ Finset.range (K + 1), (ptExactMode pt k * taylorCoeff (deriv F) k).re) ≤
      (pt.lam : ℝ) / (Q_NAT : ℝ) + (tail52 : ℝ) / (S_NAT : ℝ) := by
  dsimp only
  set z2 := pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs
  set scHi : Nat := (pt.lam * (Q_NAT * Q_NAT - z2)) / SC_DIV + 1
  set rPowHi := powHi52 8 (pt.rUb * 65536) (K + 1) S_NAT
  set omr := Q_NAT - pt.rUb
  set brCeil := divCeilNat ((K + 3) * Q_NAT * omr + pt.rUb * Q_NAT) (omr * omr)
  set scR := (scHi * rPowHi) / S_NAT + 1
  set tail52 := divCeilNat (scR * brCeil * eHalfNum) eHalfDen
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  set r : ℝ := (pt.rUb : ℝ) / (Q_NAT : ℝ)
  have hr_pos : 0 < r := div_pos (by exact_mod_cast hr0) hQ
  have hr_lt1 : r < 1 := (div_lt_one hQ).mpr (by exact_mod_cast hr1)
  have hzn : ‖ptZ pt‖ ≤ r := ptZ_norm_le pt hz2
  have hzb : ptZ pt ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (lt_of_le_of_lt hzn hr_lt1)
  have hu_le : ‖ptU pt‖ ≤ 1 := ptU_norm_le pt hu2
  have hz2_q : z2 ≤ Q_NAT * Q_NAT := le_trans hz2 (Nat.mul_le_mul hr1.le hr1.le)
  have hsc_nn : 0 ≤ ptScale pt := by
    unfold ptScale
    exact mul_nonneg (by positivity) (by nlinarith [norm_nonneg (ptZ pt), lt_of_le_of_lt hzn hr_lt1])
  have hmain : (ptScale pt) * (ptU pt * deriv F (ptZ pt)).re ≤ (pt.lam : ℝ) / (Q_NAT : ℝ) := by
    have h1 : (ptU pt * deriv F (ptZ pt)).re ≤ ‖deriv F (ptZ pt)‖ := by
      calc (ptU pt * deriv F (ptZ pt)).re ≤ ‖ptU pt * deriv F (ptZ pt)‖ := Complex.re_le_norm _
        _ = ‖ptU pt‖ * ‖deriv F (ptZ pt)‖ := norm_mul _ _
        _ ≤ 1 * ‖deriv F (ptZ pt)‖ := mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)
        _ = ‖deriv F (ptZ pt)‖ := one_mul _
    calc ptScale pt * (ptU pt * deriv F (ptZ pt)).re
        ≤ ptScale pt * ‖deriv F (ptZ pt)‖ := mul_le_mul_of_nonneg_left h1 hsc_nn
      _ = ((pt.lam : ℝ) / (Q_NAT : ℝ)) * ((1 - ‖ptZ pt‖ ^ 2) * ‖deriv F (ptZ pt)‖) := by
          unfold ptScale; ring
      _ ≤ ((pt.lam : ℝ) / (Q_NAT : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (hF.2.2.2 (ptZ pt) hzb) (by positivity)
      _ = (pt.lam : ℝ) / (Q_NAT : ℝ) := mul_one _
  have hsum := bloch_taylor_sum (deriv_differentiableOn hF) hzb
  have hsum_u : HasSum (fun k : ℕ => ptU pt * (taylorCoeff (deriv F) k * (ptZ pt) ^ k))
      (ptU pt * deriv F (ptZ pt)) := hsum.mul_left (ptU pt)
  have hsum_re : HasSum (fun k : ℕ => (ptU pt * (taylorCoeff (deriv F) k * (ptZ pt) ^ k)).re)
      (ptU pt * deriv F (ptZ pt)).re := Complex.reCLM.hasSum hsum_u
  have htail_sum := (hasSum_nat_add_iff' (K + 1)).mpr hsum_re
  have htail_term : ∀ m : ℕ,
      |(ptU pt * (taylorCoeff (deriv F) (m + (K + 1)) * (ptZ pt) ^ (m + (K + 1)))).re| ≤
        (Real.exp 1 / 2) * r ^ (K + 1) * (((K + 3 : ℕ) : ℝ) + (m : ℝ)) * r ^ m := by
    intro m
    have hcoeff := bloch_coeff_exp_bound hF (show 1 ≤ m + (K + 1) by omega)
    have hpow : ‖ptZ pt‖ ^ (m + (K + 1)) ≤ r ^ (K + 1) * r ^ m := by
      rw [pow_add, mul_comm (r ^ (K + 1))]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzn m)
        (pow_le_pow_left₀ (norm_nonneg _) hzn (K + 1)) (by positivity) (by positivity)
    have hnorm : |(ptU pt * (taylorCoeff (deriv F) (m + (K + 1)) * (ptZ pt) ^ (m + (K + 1)))).re| ≤
        ‖taylorCoeff (deriv F) (m + (K + 1))‖ * ‖ptZ pt‖ ^ (m + (K + 1)) := by
      calc |(ptU pt * (taylorCoeff (deriv F) (m + (K + 1)) * (ptZ pt) ^ (m + (K + 1)))).re|
          ≤ ‖ptU pt * (taylorCoeff (deriv F) (m + (K + 1)) * (ptZ pt) ^ (m + (K + 1)))‖ :=
            Complex.abs_re_le_norm _
        _ = ‖ptU pt‖ * (‖taylorCoeff (deriv F) (m + (K + 1))‖ * ‖ptZ pt‖ ^ (m + (K + 1))) := by
            rw [norm_mul, norm_mul, norm_pow]
        _ ≤ 1 * (‖taylorCoeff (deriv F) (m + (K + 1))‖ * ‖ptZ pt‖ ^ (m + (K + 1))) :=
            mul_le_mul_of_nonneg_right hu_le (by positivity)
        _ = ‖taylorCoeff (deriv F) (m + (K + 1))‖ * ‖ptZ pt‖ ^ (m + (K + 1)) := one_mul _
    calc |(ptU pt * (taylorCoeff (deriv F) (m + (K + 1)) * (ptZ pt) ^ (m + (K + 1)))).re|
        ≤ ‖taylorCoeff (deriv F) (m + (K + 1))‖ * ‖ptZ pt‖ ^ (m + (K + 1)) := hnorm
      _ ≤ ((Real.exp 1 / 2) * (((m + (K + 1) : ℕ) : ℝ) + 2)) * (r ^ (K + 1) * r ^ m) :=
          mul_le_mul hcoeff hpow (by positivity) (by positivity)
      _ = (Real.exp 1 / 2) * r ^ (K + 1) * (((K + 3 : ℕ) : ℝ) + (m : ℝ)) * r ^ m := by
          push_cast; ring
  have htail_le :
      |((ptU pt * deriv F (ptZ pt)).re -
          ∑ k ∈ Finset.range (K + 1), (ptU pt * (taylorCoeff (deriv F) k * (ptZ pt) ^ k)).re)| ≤
        (Real.exp 1 / 2) * r ^ (K + 1) * ((((K + 3 : ℕ) : ℝ) * (1 - r) + r) / (1 - r) ^ 2) := by
    have htend_abs : Tendsto (fun N => |∑ m ∈ Finset.range N,
        (ptU pt * (taylorCoeff (deriv F) (m + (K + 1)) * (ptZ pt) ^ (m + (K + 1)))).re|)
        atTop (𝓝 |((ptU pt * deriv F (ptZ pt)).re -
          ∑ k ∈ Finset.range (K + 1), (ptU pt * (taylorCoeff (deriv F) k * (ptZ pt) ^ k)).re)|) :=
      continuous_abs.continuousAt.tendsto.comp htail_sum.tendsto_sum_nat
    refine le_of_tendsto htend_abs (Eventually.of_forall fun N => ?_)
    calc |∑ m ∈ Finset.range N,
            (ptU pt * (taylorCoeff (deriv F) (m + (K + 1)) * (ptZ pt) ^ (m + (K + 1)))).re|
        ≤ ∑ m ∈ Finset.range N,
            |(ptU pt * (taylorCoeff (deriv F) (m + (K + 1)) * (ptZ pt) ^ (m + (K + 1)))).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range N,
            (Real.exp 1 / 2) * r ^ (K + 1) * (((K + 3 : ℕ) : ℝ) + (m : ℝ)) * r ^ m :=
          Finset.sum_le_sum fun m _ => htail_term m
      _ = (Real.exp 1 / 2) * r ^ (K + 1) *
            ∑ m ∈ Finset.range N, (((K + 3 : ℕ) : ℝ) + (m : ℝ)) * r ^ m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (Real.exp 1 / 2) * r ^ (K + 1) *
            ((((K + 3 : ℕ) : ℝ) * (1 - r) + r) / (1 - r) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (weighted_geom_partial_sum_le (by positivity) hr_pos.le hr_lt1 N) (by positivity)
  have hsc_lt := (ptScale_bounds pt hz2_q).2
  have hrpow_le : r ^ (K + 1) ≤ (rPowHi : ℝ) / (S_NAT : ℝ) := by
    have hr_base : r ≤ ((pt.rUb * 65536 : Nat) : ℝ) / (S_NAT : ℝ) := by
      have h65536 : (65536 : ℝ) = (QS_VAL : ℝ) := by unfold QS_VAL; norm_num
      simp only [r, Nat.cast_mul, Nat.cast_ofNat, h65536, S_eq_Q_mul_QS]
      field_simp [hQ.ne', QS_VAL_pos_r.ne']
      exact le_rfl
    have hK256 : K + 1 < 2 ^ 8 := by unfold maxK at hK; omega
    simpa [rPowHi] using powHi52_spec 8 (pt.rUb * 65536) (K + 1) S_NAT r 1 hK256
      hr_pos.le hr_base zero_le_one (by rw [div_self hS.ne'])
  have hscR_le : ptScale pt * r ^ (K + 1) ≤ (scR : ℝ) / (S_NAT : ℝ) := by
    have h1 := mulHi52_spec scHi rPowHi
    have h2 : ptScale pt * r ^ (K + 1) ≤ ((scHi : ℝ) / (S_NAT : ℝ)) * ((rPowHi : ℝ) / (S_NAT : ℝ)) :=
      mul_le_mul hsc_lt.le hrpow_le (pow_nonneg hr_pos.le _) (div_nonneg (Nat.cast_nonneg _) hS.le)
    exact le_trans h2 (by simpa [scR, mulHi52] using h1)
  have hbr_le : (((K + 3 : ℕ) : ℝ) * (1 - r) + r) / (1 - r) ^ 2 ≤ (brCeil : ℝ) := by
    have homr_pos : 0 < omr := Nat.sub_pos_of_lt hr1
    have hceil := divCeilNat_spec ((K + 3) * Q_NAT * omr + pt.rUb * Q_NAT) (omr * omr)
      (Nat.mul_pos homr_pos homr_pos)
    have homr_r : (omr : ℝ) = (Q_NAT : ℝ) - (pt.rUb : ℝ) := Nat.cast_sub hr1.le
    have h1mr : 1 - r = (omr : ℝ) / (Q_NAT : ℝ) := by
      rw [homr_r]; simp only [r]; field_simp [hQ.ne']
    have homr_rpos : (0 : ℝ) < (omr : ℝ) := by exact_mod_cast homr_pos
    have hnum_eq : (((K + 3 : ℕ) : ℝ) * (1 - r) + r) / (1 - r) ^ 2 =
        ((((K + 3) * Q_NAT * omr + pt.rUb * Q_NAT : ℕ) : ℝ)) / (omr : ℝ) ^ 2 := by
      rw [h1mr]; simp only [r]; push_cast; field_simp [hQ.ne', homr_rpos.ne']
    rw [hnum_eq, div_le_iff₀ (sq_pos_of_pos homr_rpos)]
    simpa [Nat.cast_mul, sq] using hceil
  have htail52_le :
      ptScale pt * ((Real.exp 1 / 2) * r ^ (K + 1) * ((((K + 3 : ℕ) : ℝ) * (1 - r) + r) / (1 - r) ^ 2)) ≤
        (tail52 : ℝ) / (S_NAT : ℝ) := by
    have heDen_pos : 0 < eHalfDen := by unfold eHalfDen; decide
    have hceil := divCeilNat_spec (scR * brCeil * eHalfNum) eHalfDen heDen_pos
    have heDen_r : (0 : ℝ) < (eHalfDen : ℝ) := by exact_mod_cast heDen_pos
    have hstep1 : ptScale pt * ((Real.exp 1 / 2) * r ^ (K + 1) * ((((K + 3 : ℕ) : ℝ) * (1 - r) + r) / (1 - r) ^ 2)) =
        (ptScale pt * r ^ (K + 1)) * ((((K + 3 : ℕ) : ℝ) * (1 - r) + r) / (1 - r) ^ 2) * (Real.exp 1 / 2) := by ring
    rw [hstep1]
    have h1 : (ptScale pt * r ^ (K + 1)) * ((((K + 3 : ℕ) : ℝ) * (1 - r) + r) / (1 - r) ^ 2) * (Real.exp 1 / 2) ≤
        ((scR : ℝ) / (S_NAT : ℝ)) * (brCeil : ℝ) * ((eHalfNum : ℝ) / (eHalfDen : ℝ)) := by
      have hnum_nn : 0 ≤ ((K + 3 : ℕ) : ℝ) * (1 - r) + r :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hr_lt1.le)) hr_pos.le
      have hscR_nn : 0 ≤ (scR : ℝ) / (S_NAT : ℝ) := div_nonneg (Nat.cast_nonneg _) hS.le
      have ha := mul_le_mul hscR_le hbr_le (div_nonneg hnum_nn (sq_nonneg _)) hscR_nn
      exact mul_le_mul ha eHalf_bound (div_nonneg (Real.exp_pos 1).le (by norm_num))
        (mul_nonneg hscR_nn (Nat.cast_nonneg _))
    have h2 : ((scR : ℝ) / (S_NAT : ℝ)) * (brCeil : ℝ) * ((eHalfNum : ℝ) / (eHalfDen : ℝ)) ≤
        (tail52 : ℝ) / (S_NAT : ℝ) := by
      have hceil_r : (scR : ℝ) * (brCeil : ℝ) * (eHalfNum : ℝ) ≤ (tail52 : ℝ) * (eHalfDen : ℝ) := by
        simpa [Nat.cast_mul] using hceil
      rw [show ((scR : ℝ) / (S_NAT : ℝ)) * (brCeil : ℝ) * ((eHalfNum : ℝ) / (eHalfDen : ℝ)) =
          ((scR : ℝ) * (brCeil : ℝ) * (eHalfNum : ℝ)) / ((S_NAT : ℝ) * (eHalfDen : ℝ)) by ring]
      rw [div_le_div_iff₀ (mul_pos hS heDen_r) hS]
      linarith only [mul_le_mul_of_nonneg_right hceil_r hS.le]
    exact le_trans h1 h2
  have hsum_eq : ∑ k ∈ Finset.range (K + 1), (ptExactMode pt k * taylorCoeff (deriv F) k).re =
      ptScale pt * ∑ k ∈ Finset.range (K + 1), (ptU pt * (taylorCoeff (deriv F) k * (ptZ pt) ^ k)).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ptExactMode]
    have : (ptScale pt : ℂ) * (ptU pt * (ptZ pt) ^ k) * taylorCoeff (deriv F) k =
        (ptScale pt : ℂ) * (ptU pt * (taylorCoeff (deriv F) k * (ptZ pt) ^ k)) := by ring
    rw [this, Complex.re_ofReal_mul]
  rw [hsum_eq]
  have hdiff_le : ∑ k ∈ Finset.range (K + 1), (ptU pt * (taylorCoeff (deriv F) k * (ptZ pt) ^ k)).re -
      (ptU pt * deriv F (ptZ pt)).re ≤
      (Real.exp 1 / 2) * r ^ (K + 1) * ((((K + 3 : ℕ) : ℝ) * (1 - r) + r) / (1 - r) ^ 2) := by
    linarith only [(abs_le.mp htail_le).1]
  have hmul_diff := mul_le_mul_of_nonneg_left hdiff_le hsc_nn
  rw [mul_sub] at hmul_diff
  linarith only [hmul_diff, hmain, htail52_le]


def SampleStateValid (pt : DualSample) (k : Nat) (st : SampleState) : Prop :=
  0 < pt.rUb ∧ pt.rUb < Q_NAT ∧
  pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs ≤ pt.rUb * pt.rUb ∧
  pt.ux.natAbs * pt.ux.natAbs + pt.uy.natAbs * pt.uy.natAbs ≤ Q_NAT * Q_NAT ∧
  st.scLo = Int.ofNat ((pt.lam * (Q_NAT * Q_NAT - (pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs))) / SC_DIV) ∧
  st.zxS = pt.zx * QS_VAL ∧
  st.zyS = pt.zy * QS_VAL ∧
  (st.z8x, st.z8y) = cPow8S st.zxS st.zyS ∧
  st.z8x.natAbs * st.z8x.natAbs + st.z8y.natAbs * st.z8y.natAbs ≤ S_NAT * S_NAT ∧
  ‖(⟨(st.wx : ℝ), (st.wy : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - ptU pt * (ptZ pt) ^ k‖ ≤
    ((2 * k : Nat) : ℝ) / (S_NAT : ℝ)

noncomputable def sliceExactMode (pts : List DualSample) (k : Nat) : ℂ :=
  match pts with
  | [] => 0
  | pt :: rest => ptExactMode pt k + sliceExactMode rest k

noncomputable def blocksExactMode (ptsBlks : List (List DualSample)) (k : Nat) : ℂ :=
  match ptsBlks with
  | [] => 0
  | blk :: rest => sliceExactMode blk k + blocksExactMode rest k

def sliceScIntSum : List DualSample → Nat
  | [] => 0
  | pt :: rest =>
      let z2 := pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs
      let scLo := (pt.lam * (Q_NAT * Q_NAT - z2)) / SC_DIV
      (scLo / S_NAT + 1) + sliceScIntSum rest

def blocksScIntSum : List (List DualSample) → Nat
  | [] => 0
  | blk :: rest => sliceScIntSum blk + blocksScIntSum rest

def blocksCount : List (List DualSample) → Nat
  | [] => 0
  | blk :: rest => blk.length + blocksCount rest

def SliceValid (k : Nat) : List DualSample → List SampleState → Prop
  | [], [] => True
  | pt :: ps, st :: ss => SampleStateValid pt k st ∧ SliceValid k ps ss
  | _, _ => False

def BlocksValid (k : Nat) : List (List DualSample) → List (List SampleState) → Prop
  | [], [] => True
  | pb :: pbs, sb :: sbs => SliceValid k pb sb ∧ BlocksValid k pbs sbs
  | _, _ => False

lemma ptZ_eq_zxS (pt : DualSample) :
    (⟨((pt.zx * QS_VAL : Int) : ℝ), ((pt.zy * QS_VAL : Int) : ℝ)⟩ : ℂ) / (S_NAT : ℝ) = ptZ pt := by
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  have hQS : (0 : ℝ) < (QS_VAL : ℝ) := QS_VAL_pos_r
  apply Complex.ext
  · rw [div_natCast_re]; simp only [ptZ, qVal, Int.cast_mul, S_eq_Q_mul_QS]; field_simp [hQ.ne', hQS.ne']
  · rw [div_natCast_im]; simp only [ptZ, qVal, Int.cast_mul, S_eq_Q_mul_QS]; field_simp [hQ.ne', hQS.ne']

lemma ptU_eq_uxS (pt : DualSample) :
    (⟨((pt.ux * QS_VAL : Int) : ℝ), ((pt.uy * QS_VAL : Int) : ℝ)⟩ : ℂ) / (S_NAT : ℝ) = ptU pt := by
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  have hQS : (0 : ℝ) < (QS_VAL : ℝ) := QS_VAL_pos_r
  apply Complex.ext
  · rw [div_natCast_re]; simp only [ptU, qVal, Int.cast_mul, S_eq_Q_mul_QS]; field_simp [hQ.ne', hQS.ne']
  · rw [div_natCast_im]; simp only [ptU, qVal, Int.cast_mul, S_eq_Q_mul_QS]; field_simp [hQ.ne', hQS.ne']

lemma sample_scale_step_err {pt : DualSample} {k : Nat} {st : SampleState}
    (hv : SampleStateValid pt k st) :
    let d1 := divPow2Floor (st.scLo * st.wx) S_NAT
    let d2 := divPow2Floor (st.scLo * (-st.wy)) S_NAT
    let z2 := pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs
    let scInt := ((pt.lam * (Q_NAT * Q_NAT - z2)) / SC_DIV) / S_NAT + 1
    ‖(⟨(d1 : ℝ), -(d2 : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - ptExactMode pt k‖ ≤
      ((3 + 2 * k * scInt : Nat) : ℝ) / (S_NAT : ℝ) := by
  rcases hv with ⟨_, hr1, hz2, hu2, hscLo, _, _, _, _, hwx⟩
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  have hSpos : 0 < S_NAT := by unfold S_NAT; decide
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  set z2 := pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs
  set scN : Nat := (pt.lam * (Q_NAT * Q_NAT - z2)) / SC_DIV
  set scInt : Nat := scN / S_NAT + 1
  set d1 := divPow2Floor (st.scLo * st.wx) S_NAT
  set d2 := divPow2Floor (st.scLo * (-st.wy)) S_NAT
  have hz2_q : z2 ≤ Q_NAT * Q_NAT := le_trans hz2 (Nat.mul_le_mul hr1.le hr1.le)
  have hsc_b := ptScale_bounds pt hz2_q
  have hscLo_r : (st.scLo : ℝ) = (scN : ℝ) := by rw [hscLo]; simp only [scN, z2, Int.ofNat_eq_natCast, Int.cast_natCast]
  have hsc_le_int : (scN : ℝ) / (S_NAT : ℝ) ≤ (scInt : ℝ) := by
    have hnat : scN ≤ scInt * S_NAT := by
      have h1 : S_NAT * (scN / S_NAT) + scN % S_NAT = scN := Nat.div_add_mod scN S_NAT
      have h2 := Nat.mod_lt scN hSpos
      have h3 : scInt * S_NAT = S_NAT * (scN / S_NAT) + S_NAT := by simp only [scInt]; ring
      omega
    rw [div_le_iff₀ hS]; exact_mod_cast hnat
  have hzn : ‖ptZ pt‖ ≤ 1 := le_trans (ptZ_norm_le pt hz2) (le_of_lt ((div_lt_one hQ).mpr (by exact_mod_cast hr1)))
  have hwE_le : ‖ptU pt * (ptZ pt) ^ k‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    calc ‖ptU pt‖ * ‖ptZ pt‖ ^ k ≤ 1 * 1 ^ k :=
          mul_le_mul (ptU_norm_le pt hu2) (pow_le_pow_left₀ (norm_nonneg _) hzn k) (by positivity) zero_le_one
      _ = 1 := by simp
  set wA : ℂ := (⟨(st.wx : ℝ), (st.wy : ℝ)⟩ : ℂ) / (S_NAT : ℝ)
  set wE : ℂ := ptU pt * (ptZ pt) ^ k
  set dC : ℂ := (⟨(d1 : ℝ), -(d2 : ℝ)⟩ : ℂ) / (S_NAT : ℝ)
  set mid1 : ℂ := (((scN : ℝ) / (S_NAT : ℝ) : ℝ) : ℂ) * wA
  set mid2 : ℂ := (((scN : ℝ) / (S_NAT : ℝ) : ℝ) : ℂ) * wE
  have herr1 : ‖dC - mid1‖ ≤ 2 / (S_NAT : ℝ) := by
    have he1 : |(d1 : ℝ) - ((st.scLo * st.wx : Int) : ℝ) / (S_NAT : ℝ)| ≤ 1 :=
      divPow2Floor_abs_err _ S_NAT hSpos
    have he2 : |(d2 : ℝ) - ((st.scLo * (-st.wy) : Int) : ℝ) / (S_NAT : ℝ)| ≤ 1 :=
      divPow2Floor_abs_err _ S_NAT hSpos
    have hre : (dC - mid1).re = ((d1 : ℝ) - ((st.scLo * st.wx : Int) : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ) := by
      simp only [dC, mid1, wA, Complex.sub_re, div_natCast_re, Complex.re_ofReal_mul, Int.cast_mul, hscLo_r]
      field_simp [hS.ne']
    have him : (dC - mid1).im = -(((d2 : ℝ) - ((st.scLo * (-st.wy) : Int) : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ)) := by
      simp only [dC, mid1, wA, Complex.sub_im, div_natCast_im, Complex.im_ofReal_mul, Int.cast_mul, Int.cast_neg, hscLo_r]
      field_simp [hS.ne']; ring
    have hsq : ‖dC - mid1‖ ^ 2 ≤ (2 / (S_NAT : ℝ)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have ha : ((d1 : ℝ) - ((st.scLo * st.wx : Int) : ℝ) / (S_NAT : ℝ)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((d1 : ℝ) - ((st.scLo * st.wx : Int) : ℝ) / (S_NAT : ℝ)), he1]
      have hb : ((d2 : ℝ) - ((st.scLo * (-st.wy) : Int) : ℝ) / (S_NAT : ℝ)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((d2 : ℝ) - ((st.scLo * (-st.wy) : Int) : ℝ) / (S_NAT : ℝ)), he2]
      rw [show ((d1 : ℝ) - ((st.scLo * st.wx : Int) : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ) *
          (((d1 : ℝ) - ((st.scLo * st.wx : Int) : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ)) +
          -(((d2 : ℝ) - ((st.scLo * (-st.wy) : Int) : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ)) *
          -(((d2 : ℝ) - ((st.scLo * (-st.wy) : Int) : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ)) =
          (((d1 : ℝ) - ((st.scLo * st.wx : Int) : ℝ) / (S_NAT : ℝ)) ^ 2 +
           ((d2 : ℝ) - ((st.scLo * (-st.wy) : Int) : ℝ) / (S_NAT : ℝ)) ^ 2) / (S_NAT : ℝ) ^ 2 by ring]
      rw [div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos hS)]; linarith
    nlinarith [norm_nonneg (dC - mid1), div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hS.le]
  have herr2 : ‖mid1 - mid2‖ ≤ ((2 * k * scInt : Nat) : ℝ) / (S_NAT : ℝ) := by
    have hfac : mid1 - mid2 = (((scN : ℝ) / (S_NAT : ℝ) : ℝ) : ℂ) * (wA - wE) := by ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ((scN : ℝ) / (S_NAT : ℝ)) * ‖wA - wE‖
        ≤ (scInt : ℝ) * (((2 * k : Nat) : ℝ) / (S_NAT : ℝ)) :=
          mul_le_mul hsc_le_int hwx (norm_nonneg _) (Nat.cast_nonneg _)
      _ = ((2 * k * scInt : Nat) : ℝ) / (S_NAT : ℝ) := by push_cast; ring
  have herr3 : ‖mid2 - ptExactMode pt k‖ ≤ 1 / (S_NAT : ℝ) := by
    have hfac : mid2 - ptExactMode pt k = ((((scN : ℝ) / (S_NAT : ℝ) - ptScale pt : ℝ) : ℂ)) * wE := by
      simp only [mid2, ptExactMode, wE, Complex.ofReal_sub]; ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsc_diff : |(scN : ℝ) / (S_NAT : ℝ) - ptScale pt| ≤ 1 / (S_NAT : ℝ) := by
      rw [abs_le]
      have hlo : (scN : ℝ) / (S_NAT : ℝ) ≤ ptScale pt := hsc_b.1
      have hhi : ptScale pt < ((scN + 1 : Nat) : ℝ) / (S_NAT : ℝ) := hsc_b.2
      have hhi' : ((scN + 1 : Nat) : ℝ) / (S_NAT : ℝ) = (scN : ℝ) / (S_NAT : ℝ) + 1 / (S_NAT : ℝ) := by
        push_cast; ring
      constructor <;> linarith
    calc |(scN : ℝ) / (S_NAT : ℝ) - ptScale pt| * ‖wE‖
        ≤ (1 / (S_NAT : ℝ)) * 1 := mul_le_mul hsc_diff hwE_le (norm_nonneg _) (by positivity)
      _ = 1 / (S_NAT : ℝ) := mul_one _
  have hsplit : dC - ptExactMode pt k = (dC - mid1) + (mid1 - mid2) + (mid2 - ptExactMode pt k) := by ring
  have htri : ‖dC - ptExactMode pt k‖ ≤ ‖dC - mid1‖ + ‖mid1 - mid2‖ + ‖mid2 - ptExactMode pt k‖ := by
    rw [hsplit]; exact le_trans (norm_add_le _ _) (add_le_add_left (norm_add_le _ _) _)
  have hsum_eq : 2 / (S_NAT : ℝ) + ((2 * k * scInt : Nat) : ℝ) / (S_NAT : ℝ) + 1 / (S_NAT : ℝ) =
      ((3 + 2 * k * scInt : Nat) : ℝ) / (S_NAT : ℝ) := by push_cast; ring
  change ‖dC - ptExactMode pt k‖ ≤ ((3 + 2 * k * scInt : Nat) : ℝ) / (S_NAT : ℝ)
  linarith

lemma stepBaby_valid {pt : DualSample} {k : Nat} {st : SampleState}
    (hv : SampleStateValid pt k st) :
    let (nwx, nwy) := cMulS st.wx st.wy st.zxS st.zyS
    SampleStateValid pt (k + 1) ⟨st.scLo, st.zxS, st.zyS, st.z8x, st.z8y, nwx, nwy⟩ := by
  rcases hv with ⟨hr0, hr1, hz2, hu2, hscLo, hzxS, hzyS, hz8, hz8n, hwx⟩
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  have hzn : ‖ptZ pt‖ ≤ 1 := le_trans (ptZ_norm_le pt hz2) (le_of_lt ((div_lt_one hQ).mpr (by exact_mod_cast hr1)))
  have hzeq : (⟨(st.zxS : ℝ), (st.zyS : ℝ)⟩ : ℂ) / (S_NAT : ℝ) = ptZ pt := by
    rw [hzxS, hzyS]; exact ptZ_eq_zxS pt
  have hwE_le : ‖ptU pt * (ptZ pt) ^ k‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    calc ‖ptU pt‖ * ‖ptZ pt‖ ^ k ≤ 1 * 1 ^ k :=
          mul_le_mul (ptU_norm_le pt hu2) (pow_le_pow_left₀ (norm_nonneg _) hzn k) (by positivity) zero_le_one
      _ = 1 := by simp
  have hstep := cMulS_step_err (wx := st.wx) (wy := st.wy) (zx := st.zxS) (zy := st.zyS)
    (wE := ptU pt * (ptZ pt) ^ k) (zE := ptZ pt) (ew := ((2 * k : Nat) : ℝ)) (ez := 0)
    hwx (by rw [hzeq, sub_self, norm_zero, zero_div]) (by rw [hzeq]; exact hzn) hwE_le (Nat.cast_nonneg _)
  refine ⟨hr0, hr1, hz2, hu2, hscLo, hzxS, hzyS, hz8, hz8n, ?_⟩
  have hpow : ptU pt * (ptZ pt) ^ (k + 1) = (ptU pt * (ptZ pt) ^ k) * ptZ pt := by
    rw [pow_succ]; ring
  rw [hpow]
  have heq : (((2 * k : Nat) : ℝ) + 0 + 2) / (S_NAT : ℝ) = ((2 * (k + 1) : Nat) : ℝ) / (S_NAT : ℝ) := by
    push_cast; ring
  dsimp only at hstep ⊢
  rwa [heq] at hstep

lemma advanceGiant_valid {pt : DualSample} {k : Nat} {st : SampleState}
    (hv : SampleStateValid pt k st) :
    let (nwx, nwy) := cMulS st.wx st.wy st.z8x st.z8y
    SampleStateValid pt (k + 8) ⟨st.scLo, st.zxS, st.zyS, st.z8x, st.z8y, nwx, nwy⟩ := by
  rcases hv with ⟨hr0, hr1, hz2, hu2, hscLo, hzxS, hzyS, hz8, hz8n, hwx⟩
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  have hzn : ‖ptZ pt‖ ≤ 1 := le_trans (ptZ_norm_le pt hz2) (le_of_lt ((div_lt_one hQ).mpr (by exact_mod_cast hr1)))
  have hzeq : (⟨(st.zxS : ℝ), (st.zyS : ℝ)⟩ : ℂ) / (S_NAT : ℝ) = ptZ pt := by
    rw [hzxS, hzyS]; exact ptZ_eq_zxS pt
  have hz8_err : ‖(⟨(st.z8x : ℝ), (st.z8y : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - (ptZ pt) ^ 8‖ ≤ 14 / (S_NAT : ℝ) := by
    have h := cPow8S_err hzeq hzn
    have h1 : st.z8x = (cPow8S st.zxS st.zyS).1 := congrArg Prod.fst hz8
    have h2 : st.z8y = (cPow8S st.zxS st.zyS).2 := congrArg Prod.snd hz8
    rw [h1, h2]; exact h
  have hz8_norm : ‖(⟨(st.z8x : ℝ), (st.z8y : ℝ)⟩ : ℂ) / (S_NAT : ℝ)‖ ≤ 1 := by
    have hr : (st.z8x : ℝ) ^ 2 + (st.z8y : ℝ) ^ 2 ≤ (S_NAT : ℝ) ^ 2 := by
      have h1 : ((st.z8x.natAbs * st.z8x.natAbs + st.z8y.natAbs * st.z8y.natAbs : ℕ) : ℝ) ≤
          ((S_NAT * S_NAT : ℕ) : ℝ) := by exact_mod_cast hz8n
      push_cast at h1; rw [natAbs_cast_real, natAbs_cast_real] at h1
      nlinarith [sq_abs (st.z8x : ℝ), sq_abs (st.z8y : ℝ)]
    have hsq : ‖(⟨(st.z8x : ℝ), (st.z8y : ℝ)⟩ : ℂ) / (S_NAT : ℝ)‖ ^ 2 ≤ 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_natCast_re, div_natCast_im]
      rw [show (st.z8x : ℝ) / (S_NAT : ℝ) * ((st.z8x : ℝ) / (S_NAT : ℝ)) +
          (st.z8y : ℝ) / (S_NAT : ℝ) * ((st.z8y : ℝ) / (S_NAT : ℝ)) =
          ((st.z8x : ℝ) ^ 2 + (st.z8y : ℝ) ^ 2) / (S_NAT : ℝ) ^ 2 by ring]
      rw [div_le_iff₀ (sq_pos_of_pos hS)]; linarith
    nlinarith [norm_nonneg ((⟨(st.z8x : ℝ), (st.z8y : ℝ)⟩ : ℂ) / (S_NAT : ℝ))]
  have hwE_le : ‖ptU pt * (ptZ pt) ^ k‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    calc ‖ptU pt‖ * ‖ptZ pt‖ ^ k ≤ 1 * 1 ^ k :=
          mul_le_mul (ptU_norm_le pt hu2) (pow_le_pow_left₀ (norm_nonneg _) hzn k) (by positivity) zero_le_one
      _ = 1 := by simp
  have hstep := cMulS_step_err (wx := st.wx) (wy := st.wy) (zx := st.z8x) (zy := st.z8y)
    (wE := ptU pt * (ptZ pt) ^ k) (zE := (ptZ pt) ^ 8) (ew := ((2 * k : Nat) : ℝ)) (ez := 14)
    hwx hz8_err hz8_norm hwE_le (Nat.cast_nonneg _)
  refine ⟨hr0, hr1, hz2, hu2, hscLo, hzxS, hzyS, hz8, hz8n, ?_⟩
  have hpow : ptU pt * (ptZ pt) ^ (k + 8) = (ptU pt * (ptZ pt) ^ k) * (ptZ pt) ^ 8 := by
    rw [pow_add]; ring
  rw [hpow]
  have heq : (((2 * k : Nat) : ℝ) + 14 + 2) / (S_NAT : ℝ) = ((2 * (k + 8) : Nat) : ℝ) / (S_NAT : ℝ) := by
    push_cast; ring
  dsimp only at hstep ⊢
  rwa [heq] at hstep

lemma stepSliceBaby_spec : ∀ (k : Nat) (pts : List DualSample) (sts : List SampleState),
    SliceValid k pts sts →
    let (du, dv, sts') := stepSliceBaby sts
    SliceValid (k + 1) pts sts' ∧
    ‖(⟨(du : ℝ), -(dv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - sliceExactMode pts k‖ ≤
      ((3 * pts.length + 2 * k * sliceScIntSum pts : Nat) : ℝ) / (S_NAT : ℝ)
  | _, [], [], _ => by
    refine ⟨trivial, ?_⟩
    simp only [sliceExactMode, sliceScIntSum, List.length_nil, Int.cast_zero, neg_zero, Nat.mul_zero,
      Nat.add_zero, Nat.cast_zero, zero_div, sub_zero]
    rw [show (⟨(0 : ℝ), 0⟩ : ℂ) = 0 from rfl, zero_div, norm_zero]
  | k, pt :: ps, st :: ss, ⟨hv, hrest⟩ => by
    have ih := stepSliceBaby_spec k ps ss hrest
    have hpt := sample_scale_step_err hv
    have hnext := stepBaby_valid hv
    simp only [stepSliceBaby, SliceValid, sliceExactMode, sliceScIntSum, List.length_cons] at ih ⊢
    refine ⟨⟨hnext, ih.1⟩, ?_⟩
    set d1 := divPow2Floor (st.scLo * st.wx) S_NAT
    set d2 := divPow2Floor (st.scLo * (-st.wy)) S_NAT
    set r := stepSliceBaby ss
    have hsplit : (⟨((d1 + r.1 : Int) : ℝ), -((d2 + r.2.1 : Int) : ℝ)⟩ : ℂ) / (S_NAT : ℝ) -
        (ptExactMode pt k + sliceExactMode ps k) =
        ((⟨(d1 : ℝ), -(d2 : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - ptExactMode pt k) +
        ((⟨(r.1 : ℝ), -(r.2.1 : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - sliceExactMode ps k) := by
      apply Complex.ext <;> simp <;> ring
    have htri := hsplit ▸ norm_add_le
      ((⟨(d1 : ℝ), -(d2 : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - ptExactMode pt k)
      ((⟨(r.1 : ℝ), -(r.2.1 : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - sliceExactMode ps k)
    have hsum : ((3 + 2 * k * (((pt.lam * (Q_NAT * Q_NAT - (pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs))) / SC_DIV) / S_NAT + 1) : Nat) : ℝ) / (S_NAT : ℝ) +
        ((3 * ps.length + 2 * k * sliceScIntSum ps : Nat) : ℝ) / (S_NAT : ℝ) =
        ((3 * (ps.length + 1) + 2 * k * ((((pt.lam * (Q_NAT * Q_NAT - (pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs))) / SC_DIV) / S_NAT + 1) + sliceScIntSum ps) : Nat) : ℝ) / (S_NAT : ℝ) := by
      push_cast; ring
    linarith [htri, hpt, ih.2, hsum]
  | _, [], _ :: _, hv => False.elim hv
  | _, _ :: _, [], hv => False.elim hv

lemma stepBlocksBaby_spec : ∀ (k : Nat) (ptsBlks : List (List DualSample)) (blks : List (List SampleState)),
    BlocksValid k ptsBlks blks →
    let (du, dv, blks') := stepBlocksBaby blks
    BlocksValid (k + 1) ptsBlks blks' ∧
    ‖(⟨(du : ℝ), -(dv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - blocksExactMode ptsBlks k‖ ≤
      ((3 * blocksCount ptsBlks + 2 * k * blocksScIntSum ptsBlks : Nat) : ℝ) / (S_NAT : ℝ)
  | _, [], [], _ => by
    refine ⟨trivial, ?_⟩
    simp only [blocksExactMode, blocksCount, blocksScIntSum, Int.cast_zero, neg_zero, Nat.mul_zero,
      Nat.add_zero, Nat.cast_zero, zero_div, sub_zero]
    rw [show (⟨(0 : ℝ), 0⟩ : ℂ) = 0 from rfl, zero_div, norm_zero]
  | k, pb :: pbs, sb :: sbs, ⟨hb, hrest⟩ => by
    have h1 := stepSliceBaby_spec k pb sb hb
    have h2 := stepBlocksBaby_spec k pbs sbs hrest
    simp only [stepBlocksBaby, BlocksValid, blocksExactMode, blocksCount, blocksScIntSum] at h1 h2 ⊢
    refine ⟨⟨h1.1, h2.1⟩, ?_⟩
    set r1 := stepSliceBaby sb
    set r2 := stepBlocksBaby sbs
    have hsplit : (⟨((r1.1 + r2.1 : Int) : ℝ), -((r1.2.1 + r2.2.1 : Int) : ℝ)⟩ : ℂ) / (S_NAT : ℝ) -
        (sliceExactMode pb k + blocksExactMode pbs k) =
        ((⟨(r1.1 : ℝ), -(r1.2.1 : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - sliceExactMode pb k) +
        ((⟨(r2.1 : ℝ), -(r2.2.1 : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - blocksExactMode pbs k) := by
      apply Complex.ext <;> simp <;> ring
    have htri := hsplit ▸ norm_add_le
      ((⟨(r1.1 : ℝ), -(r1.2.1 : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - sliceExactMode pb k)
      ((⟨(r2.1 : ℝ), -(r2.2.1 : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - blocksExactMode pbs k)
    have hsum : ((3 * pb.length + 2 * k * sliceScIntSum pb : Nat) : ℝ) / (S_NAT : ℝ) +
        ((3 * blocksCount pbs + 2 * k * blocksScIntSum pbs : Nat) : ℝ) / (S_NAT : ℝ) =
        ((3 * (pb.length + blocksCount pbs) + 2 * k * (sliceScIntSum pb + blocksScIntSum pbs) : Nat) : ℝ) / (S_NAT : ℝ) := by
      push_cast; ring
    linarith [htri, h1.2, h2.2, hsum]
  | _, [], _ :: _, hv => False.elim hv
  | _, _ :: _, [], hv => False.elim hv

lemma advanceSliceGiant_valid : ∀ (k : Nat) (pts : List DualSample) (sts : List SampleState),
    SliceValid k pts sts → SliceValid (k + 8) pts (advanceSliceGiant sts)
  | _, [], [], _ => trivial
  | k, _ :: ps, _ :: ss, ⟨hv, hr⟩ => ⟨advanceGiant_valid hv, advanceSliceGiant_valid k ps ss hr⟩
  | _, [], _ :: _, hv => False.elim hv
  | _, _ :: _, [], hv => False.elim hv

lemma advanceBlocksGiant_valid : ∀ (k : Nat) (ptsBlks : List (List DualSample)) (blks : List (List SampleState)),
    BlocksValid k ptsBlks blks → BlocksValid (k + 8) ptsBlks (advanceBlocksGiant blks)
  | _, [], [], _ => trivial
  | k, _ :: pbs, _ :: sbs, ⟨hb, hr⟩ => ⟨advanceSliceGiant_valid k _ _ hb, advanceBlocksGiant_valid k pbs sbs hr⟩
  | _, [], _ :: _, hv => False.elim hv
  | _, _ :: _, [], hv => False.elim hv

lemma initOneSample_spec {F : ℂ → ℂ} (hF : InBlochClass F) (K : Nat) (hK : K ≤ maxK) (pt : DualSample) :
    let (ok, st, lam, scI, tPt) := initOneSample K pt
    ok = true →
    SampleStateValid pt 0 st ∧
    lam = pt.lam ∧
    scI = ((pt.lam * (Q_NAT * Q_NAT - (pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs))) / SC_DIV) / S_NAT + 1 ∧
    (∑ k ∈ Finset.range (K + 1), (ptExactMode pt k * taylorCoeff (deriv F) k).re) ≤
      (pt.lam : ℝ) / (Q_NAT : ℝ) + (tPt : ℝ) / (S_NAT : ℝ) := by
  unfold initOneSample
  dsimp only
  by_cases h1 : (!(0 < pt.rUb && pt.rUb < Q_NAT &&
      pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs ≤ pt.rUb * pt.rUb &&
      pt.ux.natAbs * pt.ux.natAbs + pt.uy.natAbs * pt.uy.natAbs ≤ Q_NAT * Q_NAT)) = true
  · simp [h1]
  · simp only [h1]
    set p8 := cPow8S (pt.zx * QS_VAL) (pt.zy * QS_VAL)
    by_cases h2 : p8.1.natAbs * p8.1.natAbs + p8.2.natAbs * p8.2.natAbs > S_NAT * S_NAT
    · simp [p8, h2]
    · simp only [p8, h2, ↓reduceIte]
      intro _
      have h4 : 0 < pt.rUb ∧ pt.rUb < Q_NAT ∧
          pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs ≤ pt.rUb * pt.rUb ∧
          pt.ux.natAbs * pt.ux.natAbs + pt.uy.natAbs * pt.uy.natAbs ≤ Q_NAT * Q_NAT := by
        have hb : (0 < pt.rUb && pt.rUb < Q_NAT &&
            pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs ≤ pt.rUb * pt.rUb &&
            pt.ux.natAbs * pt.ux.natAbs + pt.uy.natAbs * pt.uy.natAbs ≤ Q_NAT * Q_NAT) = true := by
          cases hc : (0 < pt.rUb && pt.rUb < Q_NAT &&
              pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs ≤ pt.rUb * pt.rUb &&
              pt.ux.natAbs * pt.ux.natAbs + pt.uy.natAbs * pt.uy.natAbs ≤ Q_NAT * Q_NAT)
          · exfalso; exact h1 (by simp [hc])
          · rfl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact ⟨hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩
      have h2le : p8.1.natAbs * p8.1.natAbs + p8.2.natAbs * p8.2.natAbs ≤ S_NAT * S_NAT := by omega
      refine ⟨?_, rfl, rfl, point_bloch_ineq hF K hK pt h4.1 h4.2.1 h4.2.2.1 h4.2.2.2⟩
      refine ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, rfl, rfl, rfl, rfl, h2le, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one, Nat.mul_zero, Nat.cast_zero, zero_div]
      rw [ptU_eq_uxS pt, sub_self, norm_zero]

lemma initSlice_spec {F : ℂ → ℂ} (hF : InBlochClass F) (K : Nat) (hK : K ≤ maxK) :
    ∀ (pts : List DualSample),
    let (ok, sts, lamSum, scSum, tail52, cnt) := initSlice K pts
    ok = true →
    SliceValid 0 pts sts ∧
    scSum = sliceScIntSum pts ∧
    cnt = pts.length ∧
    (∑ k ∈ Finset.range (K + 1), (sliceExactMode pts k * taylorCoeff (deriv F) k).re) ≤
      (lamSum : ℝ) / (Q_NAT : ℝ) + (tail52 : ℝ) / (S_NAT : ℝ)
  | [] => by
    intro _; simp [SliceValid, sliceScIntSum, sliceExactMode]
  | pt :: rest => by
    have hp0 := initOneSample_spec hF K hK pt
    have hr0 := initSlice_spec hF K hK rest
    unfold initSlice
    cases h1 : initOneSample K pt with
    | mk ok1 r1 =>
      rcases r1 with ⟨st, lam, scI, tPt⟩
      rw [h1] at hp0; dsimp only at hp0 ⊢
      cases ok1 with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases h2 : initSlice K rest with
        | mk ok2 r2 =>
          rcases r2 with ⟨sts, lamR, scR, tR, cntR⟩
          rw [h2] at hr0; dsimp only at hr0 ⊢
          cases ok2 with
          | false => simp
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            intro _
            have hp := hp0 rfl
            have hr := hr0 rfl
            refine ⟨⟨hp.1, hr.1⟩, ?_, ?_, ?_⟩
            · simp only [sliceScIntSum, hp.2.2.1, hr.2.1]
            · simp only [List.length_cons, hr.2.2.1]
            · have hsum_split :
                  (∑ k ∈ Finset.range (K + 1), (sliceExactMode (pt :: rest) k * taylorCoeff (deriv F) k).re) =
                  (∑ k ∈ Finset.range (K + 1), (ptExactMode pt k * taylorCoeff (deriv F) k).re) +
                  (∑ k ∈ Finset.range (K + 1), (sliceExactMode rest k * taylorCoeff (deriv F) k).re) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [sliceExactMode, add_mul, Complex.add_re]
              rw [hsum_split, hp.2.1]
              have hadd : ((pt.lam + lamR : Nat) : ℝ) / (Q_NAT : ℝ) +
                  ((tPt + tR : Nat) : ℝ) / (S_NAT : ℝ) =
                  ((pt.lam : ℝ) / (Q_NAT : ℝ) + (tPt : ℝ) / (S_NAT : ℝ)) +
                  ((lamR : ℝ) / (Q_NAT : ℝ) + (tR : ℝ) / (S_NAT : ℝ)) := by
                push_cast; ring
              linarith [hp.2.2.2, hr.2.2.2, hadd]

lemma initSampleBlocks_spec {F : ℂ → ℂ} (hF : InBlochClass F) (K : Nat) (hK : K ≤ maxK) :
    ∀ (ptsBlks : List (List DualSample)),
    let (ok, blks, lamSum, scSum, tail52, cnt) := initSampleBlocks K ptsBlks
    ok = true →
    BlocksValid 0 ptsBlks blks ∧
    scSum = blocksScIntSum ptsBlks ∧
    cnt = blocksCount ptsBlks ∧
    (∑ k ∈ Finset.range (K + 1), (blocksExactMode ptsBlks k * taylorCoeff (deriv F) k).re) ≤
      (lamSum : ℝ) / (Q_NAT : ℝ) + (tail52 : ℝ) / (S_NAT : ℝ)
  | [] => by
    intro _; simp [BlocksValid, blocksScIntSum, blocksCount, blocksExactMode]
  | blk :: rest => by
    have hb0 := initSlice_spec hF K hK blk
    have hr0 := initSampleBlocks_spec hF K hK rest
    unfold initSampleBlocks
    cases h1 : initSlice K blk with
    | mk ok1 r1 =>
      rcases r1 with ⟨sblk, lam1, sc1, t1, c1⟩
      rw [h1] at hb0; dsimp only at hb0 ⊢
      cases ok1 with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases h2 : initSampleBlocks K rest with
        | mk ok2 r2 =>
          rcases r2 with ⟨srest, lam2, sc2, t2, c2⟩
          rw [h2] at hr0; dsimp only at hr0 ⊢
          cases ok2 with
          | false => simp
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            intro _
            have hb := hb0 rfl
            have hr := hr0 rfl
            refine ⟨⟨hb.1, hr.1⟩, ?_, ?_, ?_⟩
            · simp only [blocksScIntSum, hb.2.1, hr.2.1]
            · simp only [blocksCount, hb.2.2.1, hr.2.2.1]
            · have hsum_split :
                  (∑ k ∈ Finset.range (K + 1), (blocksExactMode (blk :: rest) k * taylorCoeff (deriv F) k).re) =
                  (∑ k ∈ Finset.range (K + 1), (sliceExactMode blk k * taylorCoeff (deriv F) k).re) +
                  (∑ k ∈ Finset.range (K + 1), (blocksExactMode rest k * taylorCoeff (deriv F) k).re) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [blocksExactMode, add_mul, Complex.add_re]
              rw [hsum_split]
              have hadd : ((lam1 + lam2 : Nat) : ℝ) / (Q_NAT : ℝ) +
                  ((t1 + t2 : Nat) : ℝ) / (S_NAT : ℝ) =
                  ((lam1 : ℝ) / (Q_NAT : ℝ) + (t1 : ℝ) / (S_NAT : ℝ)) +
                  ((lam2 : ℝ) / (Q_NAT : ℝ) + (t2 : ℝ) / (S_NAT : ℝ)) := by
                push_cast; ring
              linarith [hb.2.2.2, hr.2.2.2, hadd]


lemma mode_err_le_modeErr52 (ptsBlks : List (List DualSample)) (k K : Nat) (hk : k ≤ K) :
    ((3 * blocksCount ptsBlks + 2 * k * blocksScIntSum ptsBlks : Nat) : ℝ) / (S_NAT : ℝ) ≤
      (modeErr52 K (blocksCount ptsBlks) (blocksScIntSum ptsBlks) : ℝ) / (S_NAT : ℝ) := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  apply div_le_div_of_nonneg_right _ hS.le
  unfold modeErr52
  have hnat : 3 * blocksCount ptsBlks + 2 * k * blocksScIntSum ptsBlks ≤
      3 * blocksCount ptsBlks + 2 * K * blocksScIntSum ptsBlks := by
    have := Nat.mul_le_mul_right (blocksScIntSum ptsBlks) (Nat.mul_le_mul_left 2 hk)
    omega
  exact_mod_cast hnat

lemma capChunk_spec {F : ℂ → ℂ} (hF : InBlochClass F) {bkList : List Nat}
    (hbk : checkCauchyList bkList = true) (K : Nat) (hK : K ≤ maxK)
    (ptsBlks : List (List DualSample)) :
    let errN := modeErr52 K (blocksCount ptsBlks) (blocksScIntSum ptsBlks)
    ∀ (n k : Nat) (blks : List (List SampleState)),
    k + n ≤ K + 1 →
    BlocksValid k ptsBlks blks →
    let res := capChunk K errN n k (bkList.drop k) blks
    (k ≤ 0 → 0 < k + n → ‖(⟨(res.du0 : ℝ), 0⟩ : ℂ) / (S_NAT : ℝ) - (blocksExactMode ptsBlks 0).re‖ ≤ (errN : ℝ) / (S_NAT : ℝ)) ∧
    (k ≤ 2 → 2 < k + n → ‖(⟨(res.du2 : ℝ), -(res.dv2 : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - blocksExactMode ptsBlks 2‖ ≤ (errN : ℝ) / (S_NAT : ℝ)) ∧
    (k ≤ 3 → 3 < k + n → ‖(⟨(res.du3 : ℝ), -(res.dv3 : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - blocksExactMode ptsBlks 3‖ ≤ (errN : ℝ) / (S_NAT : ℝ)) ∧
    (∑ j ∈ Finset.range n,
        if 4 ≤ k + j then ‖blocksExactMode ptsBlks (k + j)‖ * ‖taylorCoeff (deriv F) (k + j)‖ else 0) ≤
      (res.rFin52 : ℝ) / (S_NAT : ℝ) := by
  intro errN n
  induction n with
  | zero =>
    intro k blks _ _
    refine ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, by simp [capChunk]⟩
  | succ m ih =>
    intro k blks hkn hv
    have hstep := stepBlocksBaby_spec k ptsBlks blks hv
    have hkK : k ≤ K := by omega
    have herr_k : ‖(⟨((stepBlocksBaby blks).1 : ℝ), -((stepBlocksBaby blks).2.1 : ℝ)⟩ : ℂ) / (S_NAT : ℝ) -
        blocksExactMode ptsBlks k‖ ≤ (errN : ℝ) / (S_NAT : ℝ) :=
      le_trans hstep.2 (mode_err_le_modeErr52 ptsBlks k K hkK)
    have hk_lt : k < bkList.length := by
      unfold checkCauchyList at hbk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbk; omega
    have hcons : bkList.drop k = bkList[k] :: bkList.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
    have hget : bkList.getD k 0 = bkList[k] := by simp [List.getD_eq_getElem?_getD, hk_lt]
    have hih := ih (k + 1) (stepBlocksBaby blks).2.2 (by omega) hstep.1
    set du := (stepBlocksBaby blks).1
    set dv := (stepBlocksBaby blks).2.1
    set rest := capChunk K errN m (k + 1) (bkList.drop (k + 1)) (stepBlocksBaby blks).2.2
    have hcap_eq : capChunk K errN (m + 1) k (bkList.drop k) blks =
        if k == 0 then { rest with du0 := du }
        else if k == 2 then { rest with du2 := du, dv2 := dv }
        else if k == 3 then { rest with du3 := du, dv3 := dv }
        else if 4 ≤ k && k ≤ K then
          let nrm := normCeil du dv + errN
          { rest with rFin52 := divCeilNat (nrm * bkList.getD k 0) Q_NAT + rest.rFin52 }
        else rest := by
      rw [hcons]; unfold capChunk; dsimp only; rw [hget]
    rw [hcap_eq]
    have hsum_succ :
        (∑ j ∈ Finset.range (m + 1),
          if 4 ≤ k + j then ‖blocksExactMode ptsBlks (k + j)‖ * ‖taylorCoeff (deriv F) (k + j)‖ else 0) =
        (if 4 ≤ k then ‖blocksExactMode ptsBlks k‖ * ‖taylorCoeff (deriv F) k‖ else 0) +
        (∑ j ∈ Finset.range m,
          if 4 ≤ (k + 1) + j then ‖blocksExactMode ptsBlks ((k + 1) + j)‖ * ‖taylorCoeff (deriv F) ((k + 1) + j)‖ else 0) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have : k + (j + 1) = (k + 1) + j := by omega
      simp only [this]
    have hdu0_re : k = 0 →
        ‖(⟨(du : ℝ), 0⟩ : ℂ) / (S_NAT : ℝ) - (blocksExactMode ptsBlks 0).re‖ ≤ (errN : ℝ) / (S_NAT : ℝ) := by
      intro hk0; subst hk0
      have hre : |(du : ℝ) / (S_NAT : ℝ) - (blocksExactMode ptsBlks 0).re| ≤ (errN : ℝ) / (S_NAT : ℝ) := by
        have h1 := Complex.abs_re_le_norm ((⟨(du : ℝ), -(dv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - blocksExactMode ptsBlks 0)
        simp only [Complex.sub_re, div_natCast_re] at h1
        exact le_trans h1 herr_k
      have hceq : (⟨(du : ℝ), 0⟩ : ℂ) / (S_NAT : ℝ) - ((blocksExactMode ptsBlks 0).re : ℂ) =
          (((du : ℝ) / (S_NAT : ℝ) - (blocksExactMode ptsBlks 0).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hceq, Complex.norm_real, Real.norm_eq_abs]; exact hre
    by_cases hk0 : k = 0
    · rw [hsum_succ]; simp only [hk0, beq_self_eq_true, ↓reduceIte, show ¬(4 ≤ 0) by decide, zero_add]
      exact ⟨fun _ _ => hdu0_re hk0, fun _ h2 => hih.2.1 (by omega) (by omega),
        fun _ h3 => hih.2.2.1 (by omega) (by omega), by simpa [hk0] using hih.2.2.2⟩
    · have hk0f : (k == 0) = false := by simp [hk0]
      simp only [hk0f, Bool.false_eq_true, ↓reduceIte]
      by_cases hk2 : k = 2
      · rw [hsum_succ]; simp only [hk2, beq_self_eq_true, ↓reduceIte, show ¬(4 ≤ 2) by decide, zero_add]
        exact ⟨fun h _ => by omega, fun _ _ => by simpa [hk2] using herr_k,
          fun _ h3 => hih.2.2.1 (by omega) (by omega), by simpa [hk2] using hih.2.2.2⟩
      · have hk2f : (k == 2) = false := by simp [hk2]
        simp only [hk2f, Bool.false_eq_true, ↓reduceIte]
        by_cases hk3 : k = 3
        · rw [hsum_succ]; simp only [hk3, beq_self_eq_true, ↓reduceIte, show ¬(4 ≤ 3) by decide, zero_add]
          exact ⟨fun h _ => by omega, fun h _ => by omega,
            fun _ _ => by simpa [hk3] using herr_k, by simpa [hk3] using hih.2.2.2⟩
        · have hk3f : (k == 3) = false := by simp [hk3]
          simp only [hk3f, Bool.false_eq_true, ↓reduceIte]
          by_cases hk4 : 4 ≤ k
          · have hcond : (4 ≤ k && k ≤ K) = true := by simp [hk4, hkK]
            simp only [hcond, ↓reduceIte]
            refine ⟨fun h _ => by omega, fun h _ => by omega, fun h _ => by omega, ?_⟩
            rw [hsum_succ]; simp only [hk4, ↓reduceIte]
            have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
            have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
            have hQpos : 0 < Q_NAT := by unfold Q_NAT; decide
            have hmode_le : ‖blocksExactMode ptsBlks k‖ ≤ ((normCeil du dv + errN : Nat) : ℝ) / (S_NAT : ℝ) := by
              have h1 : ‖(⟨(du : ℝ), -(dv : ℝ)⟩ : ℂ) / (S_NAT : ℝ)‖ ≤ (normCeil du dv : ℝ) / (S_NAT : ℝ) := by
                rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
                exact div_le_div_of_nonneg_right (normCeil_ge_norm_sub du dv) hS.le
              have htri := norm_sub_norm_le (blocksExactMode ptsBlks k) ((⟨(du : ℝ), -(dv : ℝ)⟩ : ℂ) / (S_NAT : ℝ))
              rw [norm_sub_rev] at htri
              push_cast; rw [add_div]; linarith
            have ha_le : ‖taylorCoeff (deriv F) k‖ ≤ (bkList.getD k 0 : ℝ) / (Q_NAT : ℝ) :=
              checkCauchyList_bound hbk hF hk4 (le_trans hkK hK)
            have hterm : ‖blocksExactMode ptsBlks k‖ * ‖taylorCoeff (deriv F) k‖ ≤
                (divCeilNat ((normCeil du dv + errN) * bkList.getD k 0) Q_NAT : ℝ) / (S_NAT : ℝ) := by
              have hprod : ‖blocksExactMode ptsBlks k‖ * ‖taylorCoeff (deriv F) k‖ ≤
                  (((normCeil du dv + errN) * bkList.getD k 0 : Nat) : ℝ) / ((S_NAT : ℝ) * (Q_NAT : ℝ)) := by
                have := mul_le_mul hmode_le ha_le (norm_nonneg _) (by positivity)
                simpa [div_mul_div_comm, Nat.cast_mul] using this
              have hceil := divCeilNat_spec ((normCeil du dv + errN) * bkList.getD k 0) Q_NAT hQpos
              have hceil_div : (((normCeil du dv + errN) * bkList.getD k 0 : Nat) : ℝ) / ((S_NAT : ℝ) * (Q_NAT : ℝ)) ≤
                  (divCeilNat ((normCeil du dv + errN) * bkList.getD k 0) Q_NAT : ℝ) / (S_NAT : ℝ) := by
                rw [div_le_div_iff₀ (mul_pos hS hQ) hS]
                linarith only [mul_le_mul_of_nonneg_right hceil hS.le]
              exact le_trans hprod hceil_div
            have hcast : ((divCeilNat ((normCeil du dv + errN) * bkList.getD k 0) Q_NAT + rest.rFin52 : Nat) : ℝ) / (S_NAT : ℝ) =
                (divCeilNat ((normCeil du dv + errN) * bkList.getD k 0) Q_NAT : ℝ) / (S_NAT : ℝ) +
                (rest.rFin52 : ℝ) / (S_NAT : ℝ) := by push_cast; ring
            linarith [hterm, hih.2.2.2, hcast]
          · have hcond : (4 ≤ k && k ≤ K) = false := by simp [hk4]
            simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun h _ => by omega, fun h _ => hih.2.1 (by omega) (by omega),
              fun h _ => hih.2.2.1 (by omega) (by omega), ?_⟩
            rw [hsum_succ]; simp only [hk4, ↓reduceIte, zero_add]; exact hih.2.2.2

private def capLoopCombine (k : Nat) (cur rest : CapRes) : CapRes :=
  if k == 0 then
    { rest with du0 := cur.du0, du2 := cur.du2, dv2 := cur.dv2, du3 := cur.du3, dv3 := cur.dv3,
                rFin52 := cur.rFin52 + rest.rFin52 }
  else
    { rest with rFin52 := cur.rFin52 + rest.rFin52 }

private lemma capLoop_succ_gt8 (K errN m k : Nat) (bks : List Nat) (blks : List (List SampleState))
    (hgt8 : 8 < K + 1 - k) :
    capLoop K errN (m + 1) k bks blks =
      capLoopCombine k (capChunk K errN 8 k bks blks)
        (capLoop K errN m (k + 8) (dropNat 8 bks) (advanceBlocksGiant blks)) := by
  have hstep : (if K + 1 - k ≥ 8 then 8 else K + 1 - k) = 8 := by
    have hge : K + 1 - k ≥ 8 := by omega
    simp only [hge, ↓reduceIte]
  have hne : (K + 1 - k == 0) = false := beq_false_of_ne (by omega)
  have hle : ¬(K + 1 - k ≤ 8) := by omega
  conv_lhs => unfold capLoop; simp only [hne, Bool.false_eq_true, ↓reduceIte, hle]
  exact congrArg (fun s =>
    capLoopCombine k (capChunk K errN s k bks blks)
      (capLoop K errN m (k + 8) (dropNat 8 bks) (advanceBlocksGiant blks))) hstep

private lemma capLoop_step_combine {K k : Nat} {g : Nat → ℝ}
    {P0 : Int → Prop} {P2 P3 : Int → Int → Prop}
    {res cur rest : CapRes}
    (hres : res = capLoopCombine k cur rest)
    (hgt8 : 8 < K + 1 - k)
    (hc0 : k ≤ 0 → 0 < k + 8 → P0 cur.du0)
    (hc2 : k ≤ 2 → 2 < k + 8 → P2 cur.du2 cur.dv2)
    (hc3 : k ≤ 3 → 3 < k + 8 → P3 cur.du3 cur.dv3)
    (hcr : (∑ j ∈ Finset.range 8, g (k + j)) ≤ (cur.rFin52 : ℝ) / (S_NAT : ℝ))
    (hrr : (∑ j ∈ Finset.range (K + 1 - (k + 8)), g ((k + 8) + j)) ≤ (rest.rFin52 : ℝ) / (S_NAT : ℝ)) :
    (k = 0 → P0 res.du0 ∧ P2 res.du2 res.dv2 ∧ P3 res.du3 res.dv3) ∧
    (∑ j ∈ Finset.range (K + 1 - k), g (k + j)) ≤ (res.rFin52 : ℝ) / (S_NAT : ℝ) := by
  subst hres
  have hsum_split :
      (∑ j ∈ Finset.range (K + 1 - k), g (k + j)) =
      (∑ j ∈ Finset.range 8, g (k + j)) +
      (∑ j ∈ Finset.range (K + 1 - (k + 8)), g ((k + 8) + j)) := by
    have heq : K + 1 - k = 8 + (K + 1 - (k + 8)) := by omega
    rw [heq, Finset.sum_range_add]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have : k + (8 + j) = (k + 8) + j := by omega
    simp only [this]
  have htot : (∑ j ∈ Finset.range (K + 1 - k), g (k + j)) ≤
      ((cur.rFin52 + rest.rFin52 : Nat) : ℝ) / (S_NAT : ℝ) := by
    rw [hsum_split, Nat.cast_add, add_div]; linarith
  unfold capLoopCombine
  by_cases hk0 : k = 0
  · subst hk0
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨fun _ => ⟨hc0 le_rfl (by omega), hc2 (by omega) (by omega), hc3 (by omega) (by omega)⟩, htot⟩
  · have hk0f : (k == 0) = false := beq_false_of_ne hk0
    simp only [hk0f, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => by omega, htot⟩

lemma capLoop_spec {F : ℂ → ℂ} (hF : InBlochClass F) {bkList : List Nat}
    (hbk : checkCauchyList bkList = true) (K : Nat) (hK4 : 4 ≤ K) (hK : K ≤ maxK)
    (ptsBlks : List (List DualSample)) :
    let errN := modeErr52 K (blocksCount ptsBlks) (blocksScIntSum ptsBlks)
    ∀ (blkRem k : Nat) (blks : List (List SampleState)),
    k ≤ K + 1 →
    K + 1 - k ≤ 8 * blkRem →
    BlocksValid k ptsBlks blks →
    let res := capLoop K errN blkRem k (bkList.drop k) blks
    (k = 0 →
      ‖(⟨(res.du0 : ℝ), 0⟩ : ℂ) / (S_NAT : ℝ) - (blocksExactMode ptsBlks 0).re‖ ≤ (errN : ℝ) / (S_NAT : ℝ) ∧
      ‖(⟨(res.du2 : ℝ), -(res.dv2 : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - blocksExactMode ptsBlks 2‖ ≤ (errN : ℝ) / (S_NAT : ℝ) ∧
      ‖(⟨(res.du3 : ℝ), -(res.dv3 : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - blocksExactMode ptsBlks 3‖ ≤ (errN : ℝ) / (S_NAT : ℝ)) ∧
    (∑ j ∈ Finset.range (K + 1 - k),
        if 4 ≤ k + j then ‖blocksExactMode ptsBlks (k + j)‖ * ‖taylorCoeff (deriv F) (k + j)‖ else 0) ≤
      (res.rFin52 : ℝ) / (S_NAT : ℝ) := by
  intro errN blkRem
  induction blkRem with
  | zero =>
    intro k blks _ hrem _
    have hz : K + 1 - k = 0 := by omega
    refine ⟨fun hk0 => by omega, by simp [capLoop, hz]⟩
  | succ m ih =>
    intro k blks hk hrem hv
    by_cases hz : K + 1 - k = 0
    · unfold capLoop; dsimp only
      simp only [hz, beq_self_eq_true, ↓reduceIte, Finset.range_zero, Finset.sum_empty]
      exact ⟨fun hk0 => by omega, by positivity⟩
    · by_cases hle8 : K + 1 - k ≤ 8
      · unfold capLoop; dsimp only
        have hcond : (K + 1 - k == 0) = false := by simp [hz]
        have hstep_eq : (if K + 1 - k ≥ 8 then 8 else K + 1 - k) = K + 1 - k := by split_ifs <;> omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, hle8, hstep_eq]
        have hc := capChunk_spec hF hbk K hK ptsBlks (K + 1 - k) k blks (by omega) hv
        refine ⟨fun hk0 => ?_, hc.2.2.2⟩
        subst hk0
        exact ⟨hc.1 le_rfl (by omega), hc.2.1 (by omega) (by omega), hc.2.2.1 (by omega) (by omega)⟩
      · have hgt8 : 8 < K + 1 - k := by omega
        have hdrop8 : dropNat 8 (bkList.drop k) = bkList.drop (k + 8) := by
          rw [dropNat_eq_drop, List.drop_drop, Nat.add_comm]
        have h_eq := capLoop_succ_gt8 K errN m k (bkList.drop k) blks hgt8
        rw [hdrop8] at h_eq
        have hc := capChunk_spec hF hbk K hK ptsBlks 8 k blks (by omega) hv
        have hv8 := advanceBlocksGiant_valid k ptsBlks blks hv
        have hr := ih (k + 8) (advanceBlocksGiant blks) (by omega) (by omega) hv8
        exact capLoop_step_combine
          (g := fun i => if 4 ≤ i then ‖blocksExactMode ptsBlks i‖ * ‖taylorCoeff (deriv F) i‖ else 0)
          (P0 := fun u => ‖(⟨(u : ℝ), 0⟩ : ℂ) / (S_NAT : ℝ) - (blocksExactMode ptsBlks 0).re‖ ≤ (errN : ℝ) / (S_NAT : ℝ))
          (P2 := fun u v => ‖(⟨(u : ℝ), -(v : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - blocksExactMode ptsBlks 2‖ ≤ (errN : ℝ) / (S_NAT : ℝ))
          (P3 := fun u v => ‖(⟨(u : ℝ), -(v : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - blocksExactMode ptsBlks 3‖ ≤ (errN : ℝ) / (S_NAT : ℝ))
          h_eq hgt8 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hr.2

private lemma sum_split_023 {K : Nat} (hK4 : 4 ≤ K) (f : ℕ → ℝ) (hf1 : f 1 = 0) :
    ∑ k ∈ Finset.range (K + 1), f k =
      f 0 + f 2 + f 3 + ∑ k ∈ Finset.range (K + 1), if 4 ≤ k then f k else 0 := by
  have hpart : ∑ k ∈ Finset.range (K + 1), f k =
      (∑ k ∈ Finset.range (K + 1), if k < 4 then f k else 0) +
      (∑ k ∈ Finset.range (K + 1), if 4 ≤ k then f k else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> first | omega | ring
  rw [hpart]; congr 1
  have hfilt : (Finset.range (K + 1)).filter (· < 4) = Finset.range 4 := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [← Finset.sum_filter, hfilt, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, hf1]; ring

private lemma neg_tail_re_le_norm_sum (K : Nat) (m : ℕ → ℂ) (a : ℕ → ℂ) :
    -(∑ k ∈ Finset.range (K + 1), if 4 ≤ k then (m k * a k).re else 0) ≤
      ∑ k ∈ Finset.range (K + 1), if 4 ≤ k then ‖m k‖ * ‖a k‖ else 0 := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs
  · calc -((m k * a k).re) ≤ |(m k * a k).re| := neg_le_abs _
      _ ≤ ‖m k * a k‖ := Complex.abs_re_le_norm _
      _ = ‖m k‖ * ‖a k‖ := norm_mul _ _
  · simp

private lemma q_to_s_eq (x : Int) : ((x * QS_VAL : Int) : ℝ) / (S_NAT : ℝ) = qVal x := by
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  have hQS : (0 : ℝ) < (QS_VAL : ℝ) := QS_VAL_pos_r
  simp only [qVal, Int.cast_mul, S_eq_Q_mul_QS]; field_simp [hQ.ne', hQS.ne']

private lemma mode_re_approx_diff (du dv c : Int) (errN : Nat) (z : ℂ)
    (herr : ‖(⟨(du : ℝ), -(dv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - z‖ ≤ (errN : ℝ) / (S_NAT : ℝ)) :
    |z.re - qVal c| ≤ (((du - c * QS_VAL).natAbs + errN : Nat) : ℝ) / (S_NAT : ℝ) := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  have h1 : |(du : ℝ) / (S_NAT : ℝ) - z.re| ≤ (errN : ℝ) / (S_NAT : ℝ) := by
    have := Complex.abs_re_le_norm ((⟨(du : ℝ), -(dv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - z)
    simp only [Complex.sub_re, div_natCast_re] at this; exact le_trans this herr
  have h2 : |(du : ℝ) / (S_NAT : ℝ) - qVal c| = ((du - c * QS_VAL).natAbs : ℝ) / (S_NAT : ℝ) := by
    rw [← q_to_s_eq c, ← sub_div, abs_div, abs_of_pos hS, ← Int.cast_sub, natAbs_cast_real]
  have h3 : |z.re - qVal c| ≤ |(du : ℝ) / (S_NAT : ℝ) - z.re| + |(du : ℝ) / (S_NAT : ℝ) - qVal c| := by
    have : z.re - qVal c = -((du : ℝ) / (S_NAT : ℝ) - z.re) + ((du : ℝ) / (S_NAT : ℝ) - qVal c) := by ring
    rw [this]; exact le_trans (abs_add_le _ _) (by rw [abs_neg])
  push_cast; rw [add_div]; linarith

private lemma mode_neg_im_approx_diff (du dv c : Int) (errN : Nat) (z : ℂ)
    (herr : ‖(⟨(du : ℝ), -(dv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - z‖ ≤ (errN : ℝ) / (S_NAT : ℝ)) :
    |-z.im - qVal c| ≤ (((dv - c * QS_VAL).natAbs + errN : Nat) : ℝ) / (S_NAT : ℝ) := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  have h1 : |(dv : ℝ) / (S_NAT : ℝ) + z.im| ≤ (errN : ℝ) / (S_NAT : ℝ) := by
    have := Complex.abs_im_le_norm ((⟨(du : ℝ), -(dv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - z)
    simp only [Complex.sub_im, div_natCast_im] at this
    have heq : |-(dv : ℝ) / (S_NAT : ℝ) - z.im| = |(dv : ℝ) / (S_NAT : ℝ) + z.im| := by
      rw [← abs_neg]; congr 1; ring
    rw [← heq]; exact le_trans this herr
  have h2 : |(dv : ℝ) / (S_NAT : ℝ) - qVal c| = ((dv - c * QS_VAL).natAbs : ℝ) / (S_NAT : ℝ) := by
    rw [← q_to_s_eq c, ← sub_div, abs_div, abs_of_pos hS, ← Int.cast_sub, natAbs_cast_real]
  have h3 : |-z.im - qVal c| ≤ |(dv : ℝ) / (S_NAT : ℝ) + z.im| + |(dv : ℝ) / (S_NAT : ℝ) - qVal c| := by
    have : -z.im - qVal c = -((dv : ℝ) / (S_NAT : ℝ) + z.im) + ((dv : ℝ) / (S_NAT : ℝ) - qVal c) := by ring
    rw [this]; exact le_trans (abs_add_le _ _) (by rw [abs_neg])
  push_cast; rw [add_div]; linarith

private lemma mode_complex_approx_dist (pMid qMid p q : Int) (wErr dErr : Nat) (z : ℂ)
    (herr : ‖(⟨(pMid : ℝ), -(qMid : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - z‖ ≤ ((wErr + dErr : Nat) : ℝ) / (S_NAT : ℝ)) :
    ‖(⟨qVal p, -qVal q⟩ : ℂ) - z‖ ≤
      ((normCeil (pMid - p * QS_VAL) (qMid - q * QS_VAL) + wErr + dErr : Nat) : ℝ) / (S_NAT : ℝ) := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  set sC : ℂ := ⟨qVal p, -qVal q⟩
  have hmid_dist : ‖sC - (⟨(pMid : ℝ), -(qMid : ℝ)⟩ : ℂ) / (S_NAT : ℝ)‖ ≤
      (normCeil (pMid - p * QS_VAL) (qMid - q * QS_VAL) : ℝ) / (S_NAT : ℝ) := by
    have hsub : sC - (⟨(pMid : ℝ), -(qMid : ℝ)⟩ : ℂ) / (S_NAT : ℝ) =
        -((⟨((pMid - p * QS_VAL : Int) : ℝ), -((qMid - q * QS_VAL : Int) : ℝ)⟩ : ℂ) / (S_NAT : ℝ)) := by
      apply Complex.ext
      · simp only [sC, Complex.sub_re, Complex.neg_re, div_natCast_re, ← q_to_s_eq p]; push_cast; ring
      · simp only [sC, Complex.sub_im, Complex.neg_im, div_natCast_im, ← q_to_s_eq q]; push_cast; ring
    rw [hsub, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (normCeil_ge_norm_sub _ _) hS.le
  have htri := norm_add_le
    (sC - (⟨(pMid : ℝ), -(qMid : ℝ)⟩ : ℂ) / (S_NAT : ℝ))
    ((⟨(pMid : ℝ), -(qMid : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - z)
  have hsplit : sC - z = (sC - (⟨(pMid : ℝ), -(qMid : ℝ)⟩ : ℂ) / (S_NAT : ℝ)) +
      ((⟨(pMid : ℝ), -(qMid : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - z) := by ring
  rw [← hsplit] at htri
  simp only [Nat.cast_add, add_div] at herr ⊢; linarith

theorem checkCap_sound {bkList : List Nat} (hbk : checkCauchyList bkList = true)
    {K : Nat} {ptsBlks : List (List DualSample)} {s : CapBound}
    (hchk : checkCap bkList K ptsBlks s = true)
    {F : ℂ → ℂ} (hF : InBlochClass F) :
    let a2 := taylorCoeff (deriv F) 2
    let a3 := taylorCoeff (deriv F) 3
    (a2.im = 0 → ‖a3‖ ≤ 331 / 100 →
      qVal s.c2 * a2.re + qVal s.c3r * a3.re + qVal s.c3i * a3.im ≤ qVal s.rhsV20) ∧
    (a3.im = 0 → 0 ≤ a3.re → 0 < s.c3rUnc → qVal s.c3rUnc * a3.re ≤ qVal s.rhsUnc) := by
  unfold checkCap at hchk
  by_cases hKbad : (K < 4 || K > maxK) = true
  · simp [hKbad] at hchk
  · simp only [hKbad, Bool.false_eq_true, ↓reduceIte] at hchk
    have hK4 : 4 ≤ K := by
      have : ¬(K < 4 ∨ K > maxK) := by simpa [Bool.or_eq_true] using hKbad
      omega
    have hKmax : K ≤ maxK := by
      have : ¬(K < 4 ∨ K > maxK) := by simpa [Bool.or_eq_true] using hKbad
      omega
    have hinit0 := initSampleBlocks_spec hF K hKmax ptsBlks
    cases hinit_eq : initSampleBlocks K ptsBlks with
    | mk ok r1 =>
      rcases r1 with ⟨blks, lamSum, scIntSum, tail52, mCnt⟩
      rw [hinit_eq] at hchk hinit0; dsimp only at hchk hinit0
      cases ok with
      | false => simp at hchk
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        have hinit := hinit0 rfl
        have hsc_eq : scIntSum = blocksScIntSum ptsBlks := hinit.2.1
        have hcnt_eq : mCnt = blocksCount ptsBlks := hinit.2.2.1
        set errN := modeErr52 K mCnt scIntSum
        set nBlocks := (K + 8) / 8
        set acc := capLoop K errN nBlocks 0 bkList blks
        have hloop := capLoop_spec hF hbk K hK4 hKmax ptsBlks nBlocks 0 blks (by omega)
          (by simp only [nBlocks]; omega) hinit.1
        simp only [List.drop_zero, Nat.sub_zero, Nat.zero_add, ← hsc_eq, ← hcnt_eq] at hloop
        have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
        have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
        have hQS : (0 : ℝ) < (QS_VAL : ℝ) := QS_VAL_pos_r
        set a2 := taylorCoeff (deriv F) 2
        set a3 := taylorCoeff (deriv F) 3
        have hsum_split :
            (∑ k ∈ Finset.range (K + 1), (blocksExactMode ptsBlks k * taylorCoeff (deriv F) k).re) =
            (blocksExactMode ptsBlks 0).re +
            (blocksExactMode ptsBlks 2 * a2).re +
            (blocksExactMode ptsBlks 3 * a3).re +
            (∑ k ∈ Finset.range (K + 1), if 4 ≤ k then (blocksExactMode ptsBlks k * taylorCoeff (deriv F) k).re else 0) := by
          simpa [bloch_coeff_zero hF, a2, a3] using
            sum_split_023 hK4 (fun k => (blocksExactMode ptsBlks k * taylorCoeff (deriv F) k).re)
              (by simp [bloch_coeff_one hF])
        have htail_modes :
            -(∑ k ∈ Finset.range (K + 1), if 4 ≤ k then (blocksExactMode ptsBlks k * taylorCoeff (deriv F) k).re else 0) ≤
            (acc.rFin52 : ℝ) / (S_NAT : ℝ) :=
          le_trans (neg_tail_re_le_norm_sum K (blocksExactMode ptsBlks) (taylorCoeff (deriv F))) hloop.2
        have hdu0_lo : ((acc.du0 - Int.ofNat errN : Int) : ℝ) / (S_NAT : ℝ) ≤ (blocksExactMode ptsBlks 0).re := by
          have h0 := (hloop.1 trivial).1
          have hceq : (⟨(acc.du0 : ℝ), 0⟩ : ℂ) / (S_NAT : ℝ) - ((blocksExactMode ptsBlks 0).re : ℂ) =
              (((acc.du0 : ℝ) / (S_NAT : ℝ) - (blocksExactMode ptsBlks 0).re : ℝ) : ℂ) := by
            apply Complex.ext <;> simp
          rw [hceq, Complex.norm_real, Real.norm_eq_abs, abs_le] at h0
          simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, sub_div]; linarith
        have hlam_eq : ((lamSum * 65536 : Nat) : ℝ) / (S_NAT : ℝ) = (lamSum : ℝ) / (Q_NAT : ℝ) := by
          have h65536 : (65536 : ℝ) = (QS_VAL : ℝ) := by unfold QS_VAL; norm_num
          rw [Nat.cast_mul, Nat.cast_ofNat, h65536, S_eq_Q_mul_QS]; field_simp [hQ.ne', hQS.ne']
        set rhsBase52 : Int := Int.ofNat (lamSum * 65536) - (acc.du0 - Int.ofNat errN) +
          Int.ofNat acc.rFin52 + Int.ofNat tail52
        have hbase_ineq : (blocksExactMode ptsBlks 2 * a2).re + (blocksExactMode ptsBlks 3 * a3).re ≤
            (rhsBase52 : ℝ) / (S_NAT : ℝ) := by
          have hrhs_eq : (rhsBase52 : ℝ) / (S_NAT : ℝ) =
              (lamSum : ℝ) / (Q_NAT : ℝ) - ((acc.du0 - Int.ofNat errN : Int) : ℝ) / (S_NAT : ℝ) +
              (acc.rFin52 : ℝ) / (S_NAT : ℝ) + (tail52 : ℝ) / (S_NAT : ℝ) := by
            simp only [rhsBase52, Int.ofNat_eq_natCast, Int.cast_add, Int.cast_sub, Int.cast_natCast]
            rw [add_div, add_div, sub_div, hlam_eq]
          linarith [hinit.2.2.2, hsum_split, htail_modes, hdu0_lo, hrhs_eq]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hokV20 := hchk.1
        have hokUnc_c3 := hchk.2.1
        have hokUnc_rhs := hchk.2.2
        have herr2 := (hloop.1 trivial).2.1
        have herr3 := (hloop.1 trivial).2.2
        constructor
        · intro ha2im ha3le
          have ha2_norm : |a2.re| ≤ 1 := le_trans (Complex.abs_re_le_norm a2) (bloch_coeff_two_norm_le_one hF)
          have ha3r_le : |a3.re| ≤ 331 / 100 := le_trans (Complex.abs_re_le_norm a3) ha3le
          have ha3i_le : |a3.im| ≤ 331 / 100 := le_trans (Complex.abs_im_le_norm a3) ha3le
          have hd2_re := mode_re_approx_diff acc.du2 acc.dv2 s.c2 errN (blocksExactMode ptsBlks 2) herr2
          have hd3_re := mode_re_approx_diff acc.du3 acc.dv3 s.c3r errN (blocksExactMode ptsBlks 3) herr3
          have hd3_im := mode_neg_im_approx_diff acc.du3 acc.dv3 s.c3i errN (blocksExactMode ptsBlks 3) herr3
          have hm2_re : (blocksExactMode ptsBlks 2 * a2).re = (blocksExactMode ptsBlks 2).re * a2.re := by
            simp [Complex.mul_re, ha2im]
          have hm3_re : (blocksExactMode ptsBlks 3 * a3).re =
              (blocksExactMode ptsBlks 3).re * a3.re + (-(blocksExactMode ptsBlks 3).im) * a3.im := by
            simp [Complex.mul_re]; ring
          have hp2 : qVal s.c2 * a2.re - (blocksExactMode ptsBlks 2 * a2).re ≤
              (((acc.du2 - s.c2 * QS_VAL).natAbs + errN : Nat) : ℝ) / (S_NAT : ℝ) := by
            rw [hm2_re, show qVal s.c2 * a2.re - (blocksExactMode ptsBlks 2).re * a2.re =
                -((blocksExactMode ptsBlks 2).re - qVal s.c2) * a2.re by ring]
            calc -((blocksExactMode ptsBlks 2).re - qVal s.c2) * a2.re
                ≤ |(-((blocksExactMode ptsBlks 2).re - qVal s.c2)) * a2.re| := le_abs_self _
              _ = |(blocksExactMode ptsBlks 2).re - qVal s.c2| * |a2.re| := by rw [abs_mul, abs_neg]
              _ ≤ ((((acc.du2 - s.c2 * QS_VAL).natAbs + errN : Nat) : ℝ) / (S_NAT : ℝ)) * 1 :=
                  mul_le_mul hd2_re ha2_norm (abs_nonneg _) (by positivity)
              _ = _ := mul_one _
          set dc3r := (acc.du3 - s.c3r * QS_VAL).natAbs + errN
          set dc3i := (acc.dv3 - s.c3i * QS_VAL).natAbs + errN
          have hp3 : (qVal s.c3r * a3.re + qVal s.c3i * a3.im) - (blocksExactMode ptsBlks 3 * a3).re ≤
              (divCeilNat ((dc3r + dc3i) * 331) 100 : ℝ) / (S_NAT : ℝ) := by
            rw [hm3_re]
            have h1 : (qVal s.c3r - (blocksExactMode ptsBlks 3).re) * a3.re ≤ ((dc3r : ℝ) / (S_NAT : ℝ)) * (331 / 100) := by
              calc _ ≤ |(qVal s.c3r - (blocksExactMode ptsBlks 3).re) * a3.re| := le_abs_self _
                _ = |(blocksExactMode ptsBlks 3).re - qVal s.c3r| * |a3.re| := by rw [abs_mul, abs_sub_comm]
                _ ≤ ((dc3r : ℝ) / (S_NAT : ℝ)) * (331 / 100) := mul_le_mul hd3_re ha3r_le (abs_nonneg _) (by positivity)
            have h2 : (qVal s.c3i - (-(blocksExactMode ptsBlks 3).im)) * a3.im ≤ ((dc3i : ℝ) / (S_NAT : ℝ)) * (331 / 100) := by
              calc _ ≤ |(qVal s.c3i - (-(blocksExactMode ptsBlks 3).im)) * a3.im| := le_abs_self _
                _ = |-(blocksExactMode ptsBlks 3).im - qVal s.c3i| * |a3.im| := by rw [abs_mul, abs_sub_comm]
                _ ≤ ((dc3i : ℝ) / (S_NAT : ℝ)) * (331 / 100) := mul_le_mul hd3_im ha3i_le (abs_nonneg _) (by positivity)
            have hceil := divCeilNat_spec ((dc3r + dc3i) * 331) 100 (by decide)
            have hceil_r : ((dc3r : ℝ) + (dc3i : ℝ)) * (331 / 100 : ℝ) ≤ (divCeilNat ((dc3r + dc3i) * 331) 100 : ℝ) := by
              have h' : ((dc3r : ℝ) + (dc3i : ℝ)) * 331 ≤ (divCeilNat ((dc3r + dc3i) * 331) 100 : ℝ) * 100 := by
                simpa [Nat.cast_mul, Nat.cast_add] using hceil
              linarith
            have hdiv := div_le_div_of_nonneg_right hceil_r hS.le
            have hcomb : ((dc3r : ℝ) / (S_NAT : ℝ)) * (331 / 100) + ((dc3i : ℝ) / (S_NAT : ℝ)) * (331 / 100) =
                (((dc3r : ℝ) + (dc3i : ℝ)) * (331 / 100)) / (S_NAT : ℝ) := by ring
            linarith
          have hv20_r : ((rhsBase52 : ℝ) + (((acc.du2 - s.c2 * QS_VAL).natAbs + errN : Nat) : ℝ) +
              (divCeilNat ((dc3r + dc3i) * 331) 100 : ℝ)) / (S_NAT : ℝ) ≤ qVal s.rhsV20 := by
            rw [← q_to_s_eq s.rhsV20]
            apply div_le_div_of_nonneg_right _ hS.le
            have h1 : ((rhsBase52 + Int.ofNat (((acc.du2 - s.c2 * QS_VAL).natAbs + errN) +
                divCeilNat ((dc3r + dc3i) * 331) 100) : Int) : ℝ) ≤ ((s.rhsV20 * QS_VAL : Int) : ℝ) := by
              exact_mod_cast hokV20
            simpa [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_natCast, add_assoc] using h1
          have hadd_div : ((rhsBase52 : ℝ) + (((acc.du2 - s.c2 * QS_VAL).natAbs + errN : Nat) : ℝ) +
              (divCeilNat ((dc3r + dc3i) * 331) 100 : ℝ)) / (S_NAT : ℝ) =
              (rhsBase52 : ℝ) / (S_NAT : ℝ) + (((acc.du2 - s.c2 * QS_VAL).natAbs + errN : Nat) : ℝ) / (S_NAT : ℝ) +
              (divCeilNat ((dc3r + dc3i) * 331) 100 : ℝ) / (S_NAT : ℝ) := by ring
          linarith
        · intro ha3im ha3nn hc3pos
          simp only [gt_iff_lt, hc3pos, ↓reduceIte, decide_eq_true_eq] at hokUnc_c3
          have hdu3_lo : qVal s.c3rUnc ≤ (blocksExactMode ptsBlks 3).re := by
            have h1 : |(acc.du3 : ℝ) / (S_NAT : ℝ) - (blocksExactMode ptsBlks 3).re| ≤ (errN : ℝ) / (S_NAT : ℝ) := by
              have := Complex.abs_re_le_norm ((⟨(acc.du3 : ℝ), -(acc.dv3 : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - blocksExactMode ptsBlks 3)
              simp only [Complex.sub_re, div_natCast_re] at this; exact le_trans this herr3
            have h2 : qVal s.c3rUnc ≤ ((acc.du3 - Int.ofNat errN : Int) : ℝ) / (S_NAT : ℝ) := by
              rw [← q_to_s_eq s.c3rUnc]
              apply div_le_div_of_nonneg_right _ hS.le
              exact_mod_cast hokUnc_c3
            rw [abs_le] at h1
            simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, sub_div] at h2
            linarith
          have ha2_le : -((blocksExactMode ptsBlks 2 * a2).re) ≤
              ((normCeil acc.du2 acc.dv2 + errN : Nat) : ℝ) / (S_NAT : ℝ) := by
            have hm2 : ‖blocksExactMode ptsBlks 2‖ ≤ ((normCeil acc.du2 acc.dv2 + errN : Nat) : ℝ) / (S_NAT : ℝ) := by
              have h1 : ‖(⟨(acc.du2 : ℝ), -(acc.dv2 : ℝ)⟩ : ℂ) / (S_NAT : ℝ)‖ ≤ (normCeil acc.du2 acc.dv2 : ℝ) / (S_NAT : ℝ) := by
                rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
                exact div_le_div_of_nonneg_right (normCeil_ge_norm_sub acc.du2 acc.dv2) hS.le
              have htri := norm_sub_norm_le (blocksExactMode ptsBlks 2) ((⟨(acc.du2 : ℝ), -(acc.dv2 : ℝ)⟩ : ℂ) / (S_NAT : ℝ))
              rw [norm_sub_rev] at htri
              push_cast; rw [add_div]; linarith
            calc -((blocksExactMode ptsBlks 2 * a2).re)
                ≤ |(blocksExactMode ptsBlks 2 * a2).re| := neg_le_abs _
              _ ≤ ‖blocksExactMode ptsBlks 2 * a2‖ := Complex.abs_re_le_norm _
              _ = ‖blocksExactMode ptsBlks 2‖ * ‖a2‖ := norm_mul _ _
              _ ≤ (((normCeil acc.du2 acc.dv2 + errN : Nat) : ℝ) / (S_NAT : ℝ)) * 1 :=
                  mul_le_mul hm2 (bloch_coeff_two_norm_le_one hF) (norm_nonneg _) (by positivity)
              _ = _ := mul_one _
          have hm3_ge : qVal s.c3rUnc * a3.re ≤ (blocksExactMode ptsBlks 3 * a3).re := by
            rw [show (blocksExactMode ptsBlks 3 * a3).re = (blocksExactMode ptsBlks 3).re * a3.re by
              simp [Complex.mul_re, ha3im]]
            exact mul_le_mul_of_nonneg_right hdu3_lo ha3nn
          have hunc_r : ((rhsBase52 : ℝ) + ((normCeil acc.du2 acc.dv2 + errN : Nat) : ℝ)) / (S_NAT : ℝ) ≤ qVal s.rhsUnc := by
            rw [← q_to_s_eq s.rhsUnc]
            apply div_le_div_of_nonneg_right _ hS.le
            have h1 : ((rhsBase52 + Int.ofNat (normCeil acc.du2 acc.dv2 + errN) : Int) : ℝ) ≤
                ((s.rhsUnc * QS_VAL : Int) : ℝ) := by exact_mod_cast hokUnc_rhs
            simpa [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_natCast] using h1
          rw [add_div] at hunc_r
          linarith

theorem checkA3Cap_sound {bkList : List Nat} (hbk : checkCauchyList bkList = true)
    {capFn : Nat → CapBound} {nCaps a3Idx : Nat}
    (hCaps : ∀ i, i < nCaps → ∃ K ptsBlks, checkCap bkList K ptsBlks (capFn i) = true)
    (hA3 : checkA3Cap capFn nCaps a3Idx = true)
    {F : ℂ → ℂ} (hF : InBlochClass F) :
    ‖taylorCoeff (deriv F) 3‖ ≤ 331 / 100 := by
  unfold checkA3Cap at hA3
  by_cases hge : a3Idx ≥ nCaps
  · simp [hge] at hA3
  · simp only [hge, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hA3
    have hlt : a3Idx < nCaps := by omega
    obtain ⟨K, ptsBlks, hchk⟩ := hCaps a3Idx hlt
    set a3 := taylorCoeff (deriv F) 3
    set τ : ℝ := -(Complex.arg a3) / 3
    obtain ⟨hG, _, hG_c⟩ := bloch_rotate hF τ
    have ha3G : taylorCoeff (deriv (fun z => starRingEnd ℂ (Complex.exp ((τ : ℂ) * I)) *
        F (Complex.exp ((τ : ℂ) * I) * z))) 3 = (‖a3‖ : ℂ) := by
      rw [hG_c 3]
      have hpow : Complex.exp ((τ : ℂ) * I) ^ 3 = Complex.exp ((-(Complex.arg a3) : ℂ) * I) := by
        rw [← Complex.exp_nat_mul]; congr 1; simp only [τ]; push_cast; ring
      rw [hpow]
      have hp := Complex.norm_mul_exp_arg_mul_I a3
      calc Complex.exp ((-(Complex.arg a3) : ℂ) * I) * a3
          = Complex.exp ((-(Complex.arg a3) : ℂ) * I) *
              ((‖a3‖ : ℂ) * Complex.exp ((Complex.arg a3 : ℂ) * I)) := by
              exact congrArg (Complex.exp ((-(Complex.arg a3) : ℂ) * I) * ·) hp.symm
        _ = (‖a3‖ : ℂ) * (Complex.exp ((-(Complex.arg a3) : ℂ) * I) *
              Complex.exp ((Complex.arg a3 : ℂ) * I)) := by ring
        _ = (‖a3‖ : ℂ) * Complex.exp 0 := by rw [← Complex.exp_add]; simp
        _ = (‖a3‖ : ℂ) := by simp
    have hcap := (checkCap_sound hbk hchk hG).2 (by rw [ha3G]; simp) (by rw [ha3G]; simp [norm_nonneg]) hA3.1
    rw [ha3G, Complex.ofReal_re] at hcap
    have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
    have hc3_pos_r : (0 : ℝ) < ((capFn a3Idx).c3rUnc : ℝ) := by exact_mod_cast hA3.1
    have hq_pos : 0 < qVal (capFn a3Idx).c3rUnc := div_pos hc3_pos_r hQ
    have hineq : ((capFn a3Idx).rhsUnc : ℝ) * (C3Den : ℝ) < ((capFn a3Idx).c3rUnc : ℝ) * (C3Num : ℝ) := by
      exact_mod_cast hA3.2
    unfold C3Num C3Den at hineq
    have hratio : qVal (capFn a3Idx).rhsUnc ≤ qVal (capFn a3Idx).c3rUnc * (331 / 100) := by
      simp only [qVal]
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hQ]
      push_cast at hineq; linarith
    nlinarith


lemma objWeight_spec (cd sd : Int) (k rlo rhi : Nat)
    (hlo : (rlo : ℝ) / (S_NAT : ℝ) ≤ (1 / Real.sqrt 3) ^ (k + 1))
    (hhi : (1 / Real.sqrt 3) ^ (k + 1) ≤ (rhi : ℝ) / (S_NAT : ℝ))
    (hdir : cd.natAbs * cd.natAbs + sd.natAbs * sd.natAbs ≤ Q_NAT * Q_NAT) :
    let (wu, wv, wErr) := objWeight cd sd k rlo rhi
    let exactW : ℂ := ((((1 / Real.sqrt 3) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * ⟨qVal cd, -qVal sd⟩
    ‖(⟨(wu : ℝ), -(wv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - exactW‖ ≤ (wErr : ℝ) / (S_NAT : ℝ) := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
  have hQpos : 0 < Q_NAT := by unfold Q_NAT; decide
  have hk1 : 0 < k + 1 := Nat.succ_pos k
  have hk1_r : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk1
  have hle_nat : rlo ≤ rhi := by
    have : (rlo : ℝ) / (S_NAT : ℝ) ≤ (rhi : ℝ) / (S_NAT : ℝ) := le_trans hlo hhi
    rw [div_le_div_iff_of_pos_right hS] at this; exact_mod_cast this
  unfold objWeight
  dsimp only
  set ampLo := rlo / (k + 1)
  set ampHi := divCeilNat rhi (k + 1)
  set ampMid : Nat := (ampLo + ampHi) / 2
  set ampRad : Nat := (ampHi - ampLo + 1) / 2
  set wu := divPow2Floor (Int.ofNat ampMid * cd) Q_NAT
  set wv := divPow2Floor (Int.ofNat ampMid * sd) Q_NAT
  have hampLo_le : (ampLo : ℝ) / (S_NAT : ℝ) ≤ (1 / Real.sqrt 3) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    have h1 : (ampLo : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (rlo : ℝ) := by
      have : ampLo * (k + 1) ≤ rlo := by simpa [ampLo, Nat.mul_comm] using Nat.mul_div_le rlo (k + 1)
      exact_mod_cast this
    have h2 : (ampLo : ℝ) / (S_NAT : ℝ) ≤ ((rlo : ℝ) / (S_NAT : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hk1_r, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]; exact h1
    exact le_trans h2 (div_le_div_of_nonneg_right hlo hk1_r.le)
  have hampHi_ge : (1 / Real.sqrt 3) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ (ampHi : ℝ) / (S_NAT : ℝ) := by
    have h1 : (rhi : ℝ) ≤ (ampHi : ℝ) * ((k + 1 : ℕ) : ℝ) := divCeilNat_spec rhi (k + 1) hk1
    have h2 : ((rhi : ℝ) / (S_NAT : ℝ)) / ((k + 1 : ℕ) : ℝ) ≤ (ampHi : ℝ) / (S_NAT : ℝ) := by
      rw [div_le_iff₀ hk1_r, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]; exact h1
    exact le_trans (div_le_div_of_nonneg_right hhi hk1_r.le) h2
  have hlo_le_hi : ampLo ≤ ampHi := by
    have : (ampLo : ℝ) / (S_NAT : ℝ) ≤ (ampHi : ℝ) / (S_NAT : ℝ) := le_trans hampLo_le hampHi_ge
    rw [div_le_div_iff_of_pos_right hS] at this; exact_mod_cast this
  have hamp_err : |(ampMid : ℝ) / (S_NAT : ℝ) - (1 / Real.sqrt 3) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)| ≤
      (ampRad : ℝ) / (S_NAT : ℝ) := by
    have hnat1 : ampMid ≤ ampLo + ampRad := by simp only [ampMid, ampRad]; omega
    have hnat2 : ampHi ≤ ampMid + ampRad := by simp only [ampMid, ampRad]; omega
    have hr1 : (ampMid : ℝ) ≤ (ampLo : ℝ) + (ampRad : ℝ) := by exact_mod_cast hnat1
    have hr2 : (ampHi : ℝ) ≤ (ampMid : ℝ) + (ampRad : ℝ) := by exact_mod_cast hnat2
    have hd1 : (ampMid : ℝ) / (S_NAT : ℝ) ≤ (ampLo : ℝ) / (S_NAT : ℝ) + (ampRad : ℝ) / (S_NAT : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hr1 hS.le
    have hd2 : (ampHi : ℝ) / (S_NAT : ℝ) ≤ (ampMid : ℝ) / (S_NAT : ℝ) + (ampRad : ℝ) / (S_NAT : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hr2 hS.le
    rw [abs_le]; constructor <;> linarith
  set dirC : ℂ := ⟨qVal cd, -qVal sd⟩
  have hdir_norm : ‖dirC‖ ≤ 1 := by
    have heq : ‖dirC‖ = ‖(⟨qVal cd, qVal sd⟩ : ℂ)‖ := by
      have hsq : ‖dirC‖ ^ 2 = ‖(⟨qVal cd, qVal sd⟩ : ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg dirC, norm_nonneg (⟨qVal cd, qVal sd⟩ : ℂ)]
    rw [heq]; exact dir_norm_le_one cd sd hdir
  set midC : ℂ := (((ampMid : ℝ) / (S_NAT : ℝ) : ℝ) : ℂ) * dirC
  set exactW : ℂ := ((((1 / Real.sqrt 3) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * dirC
  have hround : ‖(⟨(wu : ℝ), -(wv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - midC‖ ≤ 2 / (S_NAT : ℝ) := by
    have he1 := divPow2Floor_abs_err (Int.ofNat ampMid * cd) Q_NAT hQpos
    have he2 := divPow2Floor_abs_err (Int.ofNat ampMid * sd) Q_NAT hQpos
    have hre : ((⟨(wu : ℝ), -(wv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - midC).re =
        ((wu : ℝ) - ((Int.ofNat ampMid * cd : Int) : ℝ) / (Q_NAT : ℝ)) / (S_NAT : ℝ) := by
      simp only [midC, dirC, qVal, Complex.sub_re, div_natCast_re, Complex.re_ofReal_mul, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
      field_simp [hS.ne', hQ.ne']
    have him : ((⟨(wu : ℝ), -(wv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - midC).im =
        -(((wv : ℝ) - ((Int.ofNat ampMid * sd : Int) : ℝ) / (Q_NAT : ℝ)) / (S_NAT : ℝ)) := by
      simp only [midC, dirC, qVal, Complex.sub_im, div_natCast_im, Complex.im_ofReal_mul, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
      field_simp [hS.ne', hQ.ne']; ring
    have hsq : ‖(⟨(wu : ℝ), -(wv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - midC‖ ^ 2 ≤ (2 / (S_NAT : ℝ)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have ha : ((wu : ℝ) - ((Int.ofNat ampMid * cd : Int) : ℝ) / (Q_NAT : ℝ)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((wu : ℝ) - ((Int.ofNat ampMid * cd : Int) : ℝ) / (Q_NAT : ℝ)), he1]
      have hb : ((wv : ℝ) - ((Int.ofNat ampMid * sd : Int) : ℝ) / (Q_NAT : ℝ)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((wv : ℝ) - ((Int.ofNat ampMid * sd : Int) : ℝ) / (Q_NAT : ℝ)), he2]
      rw [show ((wu : ℝ) - ((Int.ofNat ampMid * cd : Int) : ℝ) / (Q_NAT : ℝ)) / (S_NAT : ℝ) *
          (((wu : ℝ) - ((Int.ofNat ampMid * cd : Int) : ℝ) / (Q_NAT : ℝ)) / (S_NAT : ℝ)) +
          -(((wv : ℝ) - ((Int.ofNat ampMid * sd : Int) : ℝ) / (Q_NAT : ℝ)) / (S_NAT : ℝ)) *
          -(((wv : ℝ) - ((Int.ofNat ampMid * sd : Int) : ℝ) / (Q_NAT : ℝ)) / (S_NAT : ℝ)) =
          (((wu : ℝ) - ((Int.ofNat ampMid * cd : Int) : ℝ) / (Q_NAT : ℝ)) ^ 2 +
           ((wv : ℝ) - ((Int.ofNat ampMid * sd : Int) : ℝ) / (Q_NAT : ℝ)) ^ 2) / (S_NAT : ℝ) ^ 2 by ring]
      rw [div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos hS)]; linarith
    nlinarith [norm_nonneg ((⟨(wu : ℝ), -(wv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - midC), div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hS.le]
  have hampl : ‖midC - exactW‖ ≤ (ampRad : ℝ) / (S_NAT : ℝ) := by
    have hfac : midC - exactW = ((((ampMid : ℝ) / (S_NAT : ℝ) - (1 / Real.sqrt 3) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * dirC := by
      simp only [midC, exactW, Complex.ofReal_sub]; ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |(ampMid : ℝ) / (S_NAT : ℝ) - (1 / Real.sqrt 3) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)| * ‖dirC‖
        ≤ ((ampRad : ℝ) / (S_NAT : ℝ)) * 1 := mul_le_mul hamp_err hdir_norm (norm_nonneg _) (by positivity)
      _ = (ampRad : ℝ) / (S_NAT : ℝ) := mul_one _
  have hsplit : (⟨(wu : ℝ), -(wv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - exactW =
      ((⟨(wu : ℝ), -(wv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - midC) + (midC - exactW) := by ring
  have htri : ‖(⟨(wu : ℝ), -(wv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - exactW‖ ≤
      ‖(⟨(wu : ℝ), -(wv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - midC‖ + ‖midC - exactW‖ := by
    rw [hsplit]; exact norm_add_le _ _
  have hsum_eq : 2 / (S_NAT : ℝ) + (ampRad : ℝ) / (S_NAT : ℝ) = ((ampRad + 2 : Nat) : ℝ) / (S_NAT : ℝ) := by
    push_cast; ring
  linarith

noncomputable def exactObjMode (cd sd : Int) (k : Nat) : ℂ :=
  ((((1 / Real.sqrt 3) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * ⟨qVal cd, -qVal sd⟩

lemma minChunk_spec {F : ℂ → ℂ} (hF : InBlochClass F) {bkList : List Nat}
    (hbk : checkCauchyList bkList = true) (cd sd : Int)
    (hdir : cd.natAbs * cd.natAbs + sd.natAbs * sd.natAbs ≤ Q_NAT * Q_NAT)
    (K : Nat) (hK : K ≤ maxK) (ptsBlks : List (List DualSample)) :
    let dErr := modeErr52 K (blocksCount ptsBlks) (blocksScIntSum ptsBlks)
    ∀ (n k rlo rhi : Nat) (blks : List (List SampleState)),
    k + n ≤ K + 1 →
    (rlo : ℝ) / (S_NAT : ℝ) ≤ (1 / Real.sqrt 3) ^ (k + 1) →
    (1 / Real.sqrt 3) ^ (k + 1) ≤ (rhi : ℝ) / (S_NAT : ℝ) →
    BlocksValid k ptsBlks blks →
    let res := minChunk cd sd K dErr n k rlo rhi (bkList.drop k) blks
    (1 / Real.sqrt 3) ^ (k + n + 1) ≤ (res.rHiEnd : ℝ) / (S_NAT : ℝ) ∧
    (k ≤ 0 → 0 < k + n →
      ‖(⟨((res.wu0 + res.du0 : Int) : ℝ), 0⟩ : ℂ) / (S_NAT : ℝ) - (exactObjMode cd sd 0 + blocksExactMode ptsBlks 0).re‖ ≤
        ((res.wErr0 + dErr : Nat) : ℝ) / (S_NAT : ℝ)) ∧
    (k ≤ 2 → 2 < k + n →
      ‖(⟨((res.wu2 + res.du2 : Int) : ℝ), -((res.wv2 + res.dv2 : Int) : ℝ)⟩ : ℂ) / (S_NAT : ℝ) -
        (exactObjMode cd sd 2 + blocksExactMode ptsBlks 2)‖ ≤
        ((res.wErr2 + dErr : Nat) : ℝ) / (S_NAT : ℝ)) ∧
    (k ≤ 3 → 3 < k + n →
      ‖(⟨((res.wu3 + res.du3 : Int) : ℝ), -((res.wv3 + res.dv3 : Int) : ℝ)⟩ : ℂ) / (S_NAT : ℝ) -
        (exactObjMode cd sd 3 + blocksExactMode ptsBlks 3)‖ ≤
        ((res.wErr3 + dErr : Nat) : ℝ) / (S_NAT : ℝ)) ∧
    (∑ j ∈ Finset.range n,
        if 4 ≤ k + j then ‖exactObjMode cd sd (k + j) + blocksExactMode ptsBlks (k + j)‖ * ‖taylorCoeff (deriv F) (k + j)‖ else 0) ≤
      (res.rFin52 : ℝ) / (S_NAT : ℝ) := by
  intro dErr n
  induction n with
  | zero =>
    intro k rlo rhi blks _ _ hrhi _
    refine ⟨by simpa [minChunk] using hrhi, fun _ h => by omega, fun _ h => by omega,
      fun _ h => by omega, by simp [minChunk]⟩
  | succ m ih =>
    intro k rlo rhi blks hkn hrlo hrhi hv
    have hstep := stepBlocksBaby_spec k ptsBlks blks hv
    have hkK : k ≤ K := by omega
    have herr_d : ‖(⟨((stepBlocksBaby blks).1 : ℝ), -((stepBlocksBaby blks).2.1 : ℝ)⟩ : ℂ) / (S_NAT : ℝ) -
        blocksExactMode ptsBlks k‖ ≤ (dErr : ℝ) / (S_NAT : ℝ) :=
      le_trans hstep.2 (mode_err_le_modeErr52 ptsBlks k K hkK)
    have herr_w := objWeight_spec cd sd k rlo rhi hrlo hrhi hdir
    set du := (stepBlocksBaby blks).1
    set dv := (stepBlocksBaby blks).2.1
    set wu := (objWeight cd sd k rlo rhi).1
    set wv := (objWeight cd sd k rlo rhi).2.1
    set wErr := (objWeight cd sd k rlo rhi).2.2
    have herr_comb : ‖(⟨((wu + du : Int) : ℝ), -((wv + dv : Int) : ℝ)⟩ : ℂ) / (S_NAT : ℝ) -
        (exactObjMode cd sd k + blocksExactMode ptsBlks k)‖ ≤
        ((wErr + dErr : Nat) : ℝ) / (S_NAT : ℝ) := by
      have hsplit : (⟨((wu + du : Int) : ℝ), -((wv + dv : Int) : ℝ)⟩ : ℂ) / (S_NAT : ℝ) -
          (exactObjMode cd sd k + blocksExactMode ptsBlks k) =
          ((⟨(wu : ℝ), -(wv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - exactObjMode cd sd k) +
          ((⟨(du : ℝ), -(dv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - blocksExactMode ptsBlks k) := by
        apply Complex.ext <;> simp <;> ring
      have htri := hsplit ▸ norm_add_le
        ((⟨(wu : ℝ), -(wv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - exactObjMode cd sd k)
        ((⟨(du : ℝ), -(dv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - blocksExactMode ptsBlks k)
      have hww : ‖(⟨(wu : ℝ), -(wv : ℝ)⟩ : ℂ) / (S_NAT : ℝ) - exactObjMode cd sd k‖ ≤ (wErr : ℝ) / (S_NAT : ℝ) := herr_w
      rw [Nat.cast_add, add_div]; linarith
    have hrlo' : (mulLo52 rlo r0Lo52 : ℝ) / (S_NAT : ℝ) ≤ (1 / Real.sqrt 3) ^ (k + 2) := by
      calc (mulLo52 rlo r0Lo52 : ℝ) / (S_NAT : ℝ)
          ≤ ((rlo : ℝ) / (S_NAT : ℝ)) * ((r0Lo52 : ℝ) / (S_NAT : ℝ)) := mulLo52_spec rlo r0Lo52
        _ ≤ (1 / Real.sqrt 3) ^ (k + 1) * (1 / Real.sqrt 3) :=
            mul_le_mul hrlo r0_bounds.1.le (by positivity) (by positivity)
        _ = (1 / Real.sqrt 3) ^ (k + 2) := (pow_succ (1 / Real.sqrt 3) (k + 1)).symm
    have hrhi' : (1 / Real.sqrt 3) ^ (k + 2) ≤ (mulHi52 rhi r0Hi52 : ℝ) / (S_NAT : ℝ) := by
      calc (1 / Real.sqrt 3) ^ (k + 2) = (1 / Real.sqrt 3) ^ (k + 1) * (1 / Real.sqrt 3) :=
            pow_succ (1 / Real.sqrt 3) (k + 1)
        _ ≤ ((rhi : ℝ) / (S_NAT : ℝ)) * ((r0Hi52 : ℝ) / (S_NAT : ℝ)) :=
            mul_le_mul hrhi r0_bounds.2.le (by positivity) (by positivity)
        _ ≤ (mulHi52 rhi r0Hi52 : ℝ) / (S_NAT : ℝ) := mulHi52_spec rhi r0Hi52
    have hk_lt : k < bkList.length := by
      unfold checkCauchyList at hbk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbk; omega
    have hcons : bkList.drop k = bkList[k] :: bkList.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
    have hget : bkList.getD k 0 = bkList[k] := by simp [List.getD_eq_getElem?_getD, hk_lt]
    have hih := ih (k + 1) (mulLo52 rlo r0Lo52) (mulHi52 rhi r0Hi52) (stepBlocksBaby blks).2.2
      (by omega) hrlo' hrhi' hstep.1
    set rest := minChunk cd sd K dErr m (k + 1) (mulLo52 rlo r0Lo52) (mulHi52 rhi r0Hi52)
      (bkList.drop (k + 1)) (stepBlocksBaby blks).2.2
    have hmin_eq : minChunk cd sd K dErr (m + 1) k rlo rhi (bkList.drop k) blks =
        if k == 0 then { rest with du0 := du, wu0 := wu, wErr0 := wErr }
        else if k == 2 then { rest with du2 := du, dv2 := dv, wu2 := wu, wv2 := wv, wErr2 := wErr }
        else if k == 3 then { rest with du3 := du, dv3 := dv, wu3 := wu, wv3 := wv, wErr3 := wErr }
        else if 4 ≤ k && k ≤ K then
          let nrm := normCeil (wu + du) (wv + dv) + wErr + dErr
          { rest with rFin52 := divCeilNat (nrm * bkList.getD k 0) Q_NAT + rest.rFin52 }
        else rest := by
      rw [hcons]; unfold minChunk; dsimp only; rw [hget]
    rw [hmin_eq]
    have hrEnd : (1 / Real.sqrt 3) ^ (k + (m + 1) + 1) ≤ (rest.rHiEnd : ℝ) / (S_NAT : ℝ) := by
      have : k + (m + 1) + 1 = k + 1 + m + 1 := by omega
      rw [this]; exact hih.1
    have hsum_succ :
        (∑ j ∈ Finset.range (m + 1),
          if 4 ≤ k + j then ‖exactObjMode cd sd (k + j) + blocksExactMode ptsBlks (k + j)‖ * ‖taylorCoeff (deriv F) (k + j)‖ else 0) =
        (if 4 ≤ k then ‖exactObjMode cd sd k + blocksExactMode ptsBlks k‖ * ‖taylorCoeff (deriv F) k‖ else 0) +
        (∑ j ∈ Finset.range m,
          if 4 ≤ (k + 1) + j then ‖exactObjMode cd sd ((k + 1) + j) + blocksExactMode ptsBlks ((k + 1) + j)‖ * ‖taylorCoeff (deriv F) ((k + 1) + j)‖ else 0) := by
      rw [Finset.sum_range_succ']; simp only [Nat.add_zero]; rw [add_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      have : k + (j + 1) = (k + 1) + j := by omega
      simp only [this]
    have h0_re : k = 0 →
        ‖(⟨((wu + du : Int) : ℝ), 0⟩ : ℂ) / (S_NAT : ℝ) - (exactObjMode cd sd 0 + blocksExactMode ptsBlks 0).re‖ ≤
          ((wErr + dErr : Nat) : ℝ) / (S_NAT : ℝ) := by
      intro hk0; subst hk0
      have hre : |((wu + du : Int) : ℝ) / (S_NAT : ℝ) - (exactObjMode cd sd 0 + blocksExactMode ptsBlks 0).re| ≤
          ((wErr + dErr : Nat) : ℝ) / (S_NAT : ℝ) := by
        have h1 := Complex.abs_re_le_norm
          ((⟨((wu + du : Int) : ℝ), -((wv + dv : Int) : ℝ)⟩ : ℂ) / (S_NAT : ℝ) -
            (exactObjMode cd sd 0 + blocksExactMode ptsBlks 0))
        simp only [Complex.sub_re, div_natCast_re] at h1
        exact le_trans h1 herr_comb
      have hceq : (⟨((wu + du : Int) : ℝ), 0⟩ : ℂ) / (S_NAT : ℝ) -
          (((exactObjMode cd sd 0 + blocksExactMode ptsBlks 0).re : ℝ) : ℂ) =
          ((((wu + du : Int) : ℝ) / (S_NAT : ℝ) - (exactObjMode cd sd 0 + blocksExactMode ptsBlks 0).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hceq, Complex.norm_real, Real.norm_eq_abs]; exact hre
    by_cases hk0 : k = 0
    · rw [hsum_succ]; simp only [hk0, beq_self_eq_true, ↓reduceIte, show ¬(4 ≤ 0) by decide, zero_add]
      exact ⟨by simpa [hk0] using hrEnd, fun _ _ => h0_re hk0, fun _ h2 => hih.2.2.1 (by omega) (by omega),
        fun _ h3 => hih.2.2.2.1 (by omega) (by omega), by simpa [hk0] using hih.2.2.2.2⟩
    · have hk0f : (k == 0) = false := by simp [hk0]
      simp only [hk0f, Bool.false_eq_true, ↓reduceIte]
      by_cases hk2 : k = 2
      · rw [hsum_succ]; simp only [hk2, beq_self_eq_true, ↓reduceIte, show ¬(4 ≤ 2) by decide, zero_add]
        exact ⟨by simpa [hk2] using hrEnd, fun h _ => by omega, fun _ _ => by simpa [hk2] using herr_comb,
          fun _ h3 => hih.2.2.2.1 (by omega) (by omega), by simpa [hk2] using hih.2.2.2.2⟩
      · have hk2f : (k == 2) = false := by simp [hk2]
        simp only [hk2f, Bool.false_eq_true, ↓reduceIte]
        by_cases hk3 : k = 3
        · rw [hsum_succ]; simp only [hk3, beq_self_eq_true, ↓reduceIte, show ¬(4 ≤ 3) by decide, zero_add]
          exact ⟨by simpa [hk3] using hrEnd, fun h _ => by omega, fun h _ => by omega,
            fun _ _ => by simpa [hk3] using herr_comb, by simpa [hk3] using hih.2.2.2.2⟩
        · have hk3f : (k == 3) = false := by simp [hk3]
          simp only [hk3f, Bool.false_eq_true, ↓reduceIte]
          by_cases hk4 : 4 ≤ k
          · have hcond : (4 ≤ k && k ≤ K) = true := by simp [hk4, hkK]
            simp only [hcond, ↓reduceIte]
            refine ⟨hrEnd, fun h _ => by omega, fun h _ => by omega, fun h _ => by omega, ?_⟩
            rw [hsum_succ]; simp only [hk4, ↓reduceIte]
            have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
            have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
            have hQpos : 0 < Q_NAT := by unfold Q_NAT; decide
            have hmode_le : ‖exactObjMode cd sd k + blocksExactMode ptsBlks k‖ ≤
                ((normCeil (wu + du) (wv + dv) + wErr + dErr : Nat) : ℝ) / (S_NAT : ℝ) := by
              have h1 : ‖(⟨((wu + du : Int) : ℝ), -((wv + dv : Int) : ℝ)⟩ : ℂ) / (S_NAT : ℝ)‖ ≤
                  (normCeil (wu + du) (wv + dv) : ℝ) / (S_NAT : ℝ) := by
                rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
                exact div_le_div_of_nonneg_right (normCeil_ge_norm_sub (wu + du) (wv + dv)) hS.le
              have htri := norm_sub_norm_le (exactObjMode cd sd k + blocksExactMode ptsBlks k)
                ((⟨((wu + du : Int) : ℝ), -((wv + dv : Int) : ℝ)⟩ : ℂ) / (S_NAT : ℝ))
              rw [norm_sub_rev] at htri
              have hcomb_eq : ((normCeil (wu + du) (wv + dv) + wErr + dErr : Nat) : ℝ) / (S_NAT : ℝ) =
                  (normCeil (wu + du) (wv + dv) : ℝ) / (S_NAT : ℝ) + ((wErr + dErr : Nat) : ℝ) / (S_NAT : ℝ) := by
                push_cast; ring
              linarith
            have ha_le := checkCauchyList_bound hbk hF hk4 (le_trans hkK hK)
            have hterm : ‖exactObjMode cd sd k + blocksExactMode ptsBlks k‖ * ‖taylorCoeff (deriv F) k‖ ≤
                (divCeilNat ((normCeil (wu + du) (wv + dv) + wErr + dErr) * bkList.getD k 0) Q_NAT : ℝ) / (S_NAT : ℝ) := by
              have hprod : ‖exactObjMode cd sd k + blocksExactMode ptsBlks k‖ * ‖taylorCoeff (deriv F) k‖ ≤
                  (((normCeil (wu + du) (wv + dv) + wErr + dErr) * bkList.getD k 0 : Nat) : ℝ) / ((S_NAT : ℝ) * (Q_NAT : ℝ)) := by
                have := mul_le_mul hmode_le ha_le (norm_nonneg _) (by positivity)
                simpa [div_mul_div_comm, Nat.cast_mul] using this
              have hceil := divCeilNat_spec ((normCeil (wu + du) (wv + dv) + wErr + dErr) * bkList.getD k 0) Q_NAT hQpos
              have hceil_div : (((normCeil (wu + du) (wv + dv) + wErr + dErr) * bkList.getD k 0 : Nat) : ℝ) / ((S_NAT : ℝ) * (Q_NAT : ℝ)) ≤
                  (divCeilNat ((normCeil (wu + du) (wv + dv) + wErr + dErr) * bkList.getD k 0) Q_NAT : ℝ) / (S_NAT : ℝ) := by
                rw [div_le_div_iff₀ (mul_pos hS hQ) hS]
                linarith only [mul_le_mul_of_nonneg_right hceil hS.le]
              exact le_trans hprod hceil_div
            have hcast : ((divCeilNat ((normCeil (wu + du) (wv + dv) + wErr + dErr) * bkList.getD k 0) Q_NAT + rest.rFin52 : Nat) : ℝ) / (S_NAT : ℝ) =
                (divCeilNat ((normCeil (wu + du) (wv + dv) + wErr + dErr) * bkList.getD k 0) Q_NAT : ℝ) / (S_NAT : ℝ) +
                (rest.rFin52 : ℝ) / (S_NAT : ℝ) := by push_cast; ring
            linarith [hterm, hih.2.2.2.2, hcast]
          · have hcond : (4 ≤ k && k ≤ K) = false := by simp [hk4]
            simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            refine ⟨hrEnd, fun h _ => by omega, fun _ h2 => hih.2.2.1 (by omega) (by omega),
              fun _ h3 => hih.2.2.2.1 (by omega) (by omega), ?_⟩
            rw [hsum_succ]; simp only [hk4, ↓reduceIte, zero_add]; exact hih.2.2.2.2

private def minLoopCombine (k : Nat) (cur rest : MinRes) : MinRes :=
  if k == 0 then
    { rest with
      du0 := cur.du0, wu0 := cur.wu0, wErr0 := cur.wErr0,
      du2 := cur.du2, dv2 := cur.dv2, wu2 := cur.wu2, wv2 := cur.wv2, wErr2 := cur.wErr2,
      du3 := cur.du3, dv3 := cur.dv3, wu3 := cur.wu3, wv3 := cur.wv3, wErr3 := cur.wErr3,
      rFin52 := cur.rFin52 + rest.rFin52 }
  else
    { rest with rFin52 := cur.rFin52 + rest.rFin52 }

private lemma minLoop_succ_gt8 (cd sd : Int) (K dErr m k rloBase rhiBase : Nat)
    (bks : List Nat) (blks : List (List SampleState)) (hgt8 : 8 < K + 1 - k) :
    minLoop cd sd K dErr (m + 1) k rloBase rhiBase bks blks =
      minLoopCombine k (minChunk cd sd K dErr 8 k rloBase rhiBase bks blks)
        (minLoop cd sd K dErr m (k + 8) (mulLo52 rloBase r0Lo8) (mulHi52 rhiBase r0Hi8)
          (dropNat 8 bks) (advanceBlocksGiant blks)) := by
  have hstep : (if K + 1 - k ≥ 8 then 8 else K + 1 - k) = 8 := by
    have hge : K + 1 - k ≥ 8 := by omega
    simp only [hge, ↓reduceIte]
  have hne : (K + 1 - k == 0) = false := beq_false_of_ne (by omega)
  have hle : ¬(K + 1 - k ≤ 8) := by omega
  conv_lhs => unfold minLoop; simp only [hne, Bool.false_eq_true, ↓reduceIte, hle]
  exact congrArg (fun s =>
    minLoopCombine k (minChunk cd sd K dErr s k rloBase rhiBase bks blks)
      (minLoop cd sd K dErr m (k + 8) (mulLo52 rloBase r0Lo8) (mulHi52 rhiBase r0Hi8)
        (dropNat 8 bks) (advanceBlocksGiant blks))) hstep

private lemma minLoop_step_combine {K k : Nat} {g : Nat → ℝ}
    {Pr : Nat → Prop} {P0 : Int → Int → Nat → Prop}
    {P2 P3 : Int → Int → Int → Int → Nat → Prop}
    {res cur rest : MinRes}
    (hres : res = minLoopCombine k cur rest)
    (hgt8 : 8 < K + 1 - k)
    (hrEnd : Pr rest.rHiEnd)
    (hc0 : k ≤ 0 → 0 < k + 8 → P0 cur.wu0 cur.du0 cur.wErr0)
    (hc2 : k ≤ 2 → 2 < k + 8 → P2 cur.wu2 cur.du2 cur.wv2 cur.dv2 cur.wErr2)
    (hc3 : k ≤ 3 → 3 < k + 8 → P3 cur.wu3 cur.du3 cur.wv3 cur.dv3 cur.wErr3)
    (hcr : (∑ j ∈ Finset.range 8, g (k + j)) ≤ (cur.rFin52 : ℝ) / (S_NAT : ℝ))
    (hrr : (∑ j ∈ Finset.range (K + 1 - (k + 8)), g ((k + 8) + j)) ≤ (rest.rFin52 : ℝ) / (S_NAT : ℝ)) :
    Pr res.rHiEnd ∧
    (k = 0 →
      P0 res.wu0 res.du0 res.wErr0 ∧
      P2 res.wu2 res.du2 res.wv2 res.dv2 res.wErr2 ∧
      P3 res.wu3 res.du3 res.wv3 res.dv3 res.wErr3) ∧
    (∑ j ∈ Finset.range (K + 1 - k), g (k + j)) ≤ (res.rFin52 : ℝ) / (S_NAT : ℝ) := by
  subst hres
  have hsum_split :
      (∑ j ∈ Finset.range (K + 1 - k), g (k + j)) =
      (∑ j ∈ Finset.range 8, g (k + j)) +
      (∑ j ∈ Finset.range (K + 1 - (k + 8)), g ((k + 8) + j)) := by
    have heq : K + 1 - k = 8 + (K + 1 - (k + 8)) := by omega
    rw [heq, Finset.sum_range_add]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have : k + (8 + j) = (k + 8) + j := by omega
    simp only [this]
  have htot : (∑ j ∈ Finset.range (K + 1 - k), g (k + j)) ≤
      ((cur.rFin52 + rest.rFin52 : Nat) : ℝ) / (S_NAT : ℝ) := by
    rw [hsum_split, Nat.cast_add, add_div]; linarith
  unfold minLoopCombine
  by_cases hk0 : k = 0
  · subst hk0
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨hrEnd, fun _ => ⟨hc0 le_rfl (by omega), hc2 (by omega) (by omega), hc3 (by omega) (by omega)⟩, htot⟩
  · have hk0f : (k == 0) = false := beq_false_of_ne hk0
    simp only [hk0f, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hrEnd, fun h => by omega, htot⟩

lemma minLoop_spec {F : ℂ → ℂ} (hF : InBlochClass F) {bkList : List Nat}
    (hbk : checkCauchyList bkList = true) (cd sd : Int)
    (hdir : cd.natAbs * cd.natAbs + sd.natAbs * sd.natAbs ≤ Q_NAT * Q_NAT)
    (K : Nat) (hK4 : 4 ≤ K) (hK : K ≤ maxK) (ptsBlks : List (List DualSample)) :
    let dErr := modeErr52 K (blocksCount ptsBlks) (blocksScIntSum ptsBlks)
    ∀ (blkRem k rloBase rhiBase : Nat) (blks : List (List SampleState)),
    k ≤ K + 1 →
    K + 1 - k ≤ 8 * blkRem →
    (rloBase : ℝ) / (S_NAT : ℝ) ≤ (1 / Real.sqrt 3) ^ (k + 1) →
    (1 / Real.sqrt 3) ^ (k + 1) ≤ (rhiBase : ℝ) / (S_NAT : ℝ) →
    BlocksValid k ptsBlks blks →
    let res := minLoop cd sd K dErr blkRem k rloBase rhiBase (bkList.drop k) blks
    (1 / Real.sqrt 3) ^ (K + 2) ≤ (res.rHiEnd : ℝ) / (S_NAT : ℝ) ∧
    (k = 0 →
      ‖(⟨((res.wu0 + res.du0 : Int) : ℝ), 0⟩ : ℂ) / (S_NAT : ℝ) - (exactObjMode cd sd 0 + blocksExactMode ptsBlks 0).re‖ ≤
        ((res.wErr0 + dErr : Nat) : ℝ) / (S_NAT : ℝ) ∧
      ‖(⟨((res.wu2 + res.du2 : Int) : ℝ), -((res.wv2 + res.dv2 : Int) : ℝ)⟩ : ℂ) / (S_NAT : ℝ) -
        (exactObjMode cd sd 2 + blocksExactMode ptsBlks 2)‖ ≤
        ((res.wErr2 + dErr : Nat) : ℝ) / (S_NAT : ℝ) ∧
      ‖(⟨((res.wu3 + res.du3 : Int) : ℝ), -((res.wv3 + res.dv3 : Int) : ℝ)⟩ : ℂ) / (S_NAT : ℝ) -
        (exactObjMode cd sd 3 + blocksExactMode ptsBlks 3)‖ ≤
        ((res.wErr3 + dErr : Nat) : ℝ) / (S_NAT : ℝ)) ∧
    (∑ j ∈ Finset.range (K + 1 - k),
        if 4 ≤ k + j then ‖exactObjMode cd sd (k + j) + blocksExactMode ptsBlks (k + j)‖ * ‖taylorCoeff (deriv F) (k + j)‖ else 0) ≤
      (res.rFin52 : ℝ) / (S_NAT : ℝ) := by
  intro dErr blkRem
  induction blkRem with
  | zero =>
    intro k rloBase rhiBase blks hk hrem _ hrhi _
    have hz : K + 1 - k = 0 := by omega
    have hkeq : k = K + 1 := by omega
    subst hkeq
    refine ⟨by simpa [minLoop] using hrhi, fun h => by omega, by simp [minLoop]⟩
  | succ m ih =>
    intro k rloBase rhiBase blks hk hrem hrlo hrhi hv
    by_cases hz : K + 1 - k = 0
    · unfold minLoop; dsimp only
      have hkeq : k = K + 1 := by omega
      simp only [hz, beq_self_eq_true, ↓reduceIte, Finset.range_zero, Finset.sum_empty]
      exact ⟨by simpa [hkeq] using hrhi, fun h => by omega, by positivity⟩
    · by_cases hle8 : K + 1 - k ≤ 8
      · unfold minLoop; dsimp only
        have hcond : (K + 1 - k == 0) = false := by simp [hz]
        have hstep_eq : (if K + 1 - k ≥ 8 then 8 else K + 1 - k) = K + 1 - k := by split_ifs <;> omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, hle8, hstep_eq]
        have hc := minChunk_spec hF hbk cd sd hdir K hK ptsBlks (K + 1 - k) k rloBase rhiBase blks
          (by omega) hrlo hrhi hv
        have heq_exp : k + (K + 1 - k) + 1 = K + 2 := by omega
        refine ⟨by simpa [heq_exp] using hc.1, fun hk0 => ?_, hc.2.2.2.2⟩
        subst hk0
        exact ⟨hc.2.1 le_rfl (by omega), hc.2.2.1 (by omega) (by omega), hc.2.2.2.1 (by omega) (by omega)⟩
      · have hgt8 : 8 < K + 1 - k := by omega
        have hdrop8 : dropNat 8 (bkList.drop k) = bkList.drop (k + 8) := by
          rw [dropNat_eq_drop, List.drop_drop, Nat.add_comm]
        have h_eq := minLoop_succ_gt8 cd sd K dErr m k rloBase rhiBase (bkList.drop k) blks hgt8
        rw [hdrop8] at h_eq
        have hc := minChunk_spec hF hbk cd sd hdir K hK ptsBlks 8 k rloBase rhiBase blks
          (by omega) hrlo hrhi hv
        have hv8 := advanceBlocksGiant_valid k ptsBlks blks hv
        have hrlo8 : (mulLo52 rloBase r0Lo8 : ℝ) / (S_NAT : ℝ) ≤ (1 / Real.sqrt 3) ^ (k + 8 + 1) := by
          calc (mulLo52 rloBase r0Lo8 : ℝ) / (S_NAT : ℝ)
              ≤ ((rloBase : ℝ) / (S_NAT : ℝ)) * ((r0Lo8 : ℝ) / (S_NAT : ℝ)) := mulLo52_spec _ _
            _ ≤ (1 / Real.sqrt 3) ^ (k + 1) * (1 / Real.sqrt 3) ^ 8 :=
                mul_le_mul hrlo r0Lo8_spec (by positivity) (by positivity)
            _ = (1 / Real.sqrt 3) ^ (k + 8 + 1) := by rw [← pow_add, show k + 1 + 8 = k + 8 + 1 by omega]
        have hrhi8 : (1 / Real.sqrt 3) ^ (k + 8 + 1) ≤ (mulHi52 rhiBase r0Hi8 : ℝ) / (S_NAT : ℝ) := by
          calc (1 / Real.sqrt 3) ^ (k + 8 + 1) = (1 / Real.sqrt 3) ^ (k + 1) * (1 / Real.sqrt 3) ^ 8 := by
                rw [← pow_add, show k + 1 + 8 = k + 8 + 1 by omega]
            _ ≤ ((rhiBase : ℝ) / (S_NAT : ℝ)) * ((r0Hi8 : ℝ) / (S_NAT : ℝ)) :=
                mul_le_mul hrhi r0Hi8_spec (by positivity) (by positivity)
            _ ≤ (mulHi52 rhiBase r0Hi8 : ℝ) / (S_NAT : ℝ) := mulHi52_spec _ _
        have hr := ih (k + 8) (mulLo52 rloBase r0Lo8) (mulHi52 rhiBase r0Hi8) (advanceBlocksGiant blks)
          (by omega) (by omega) hrlo8 hrhi8 hv8
        exact minLoop_step_combine
          (g := fun i => if 4 ≤ i then ‖exactObjMode cd sd i + blocksExactMode ptsBlks i‖ * ‖taylorCoeff (deriv F) i‖ else 0)
          (Pr := fun r => (1 / Real.sqrt 3) ^ (K + 2) ≤ (r : ℝ) / (S_NAT : ℝ))
          (P0 := fun wu du we =>
            ‖(⟨((wu + du : Int) : ℝ), 0⟩ : ℂ) / (S_NAT : ℝ) - (exactObjMode cd sd 0 + blocksExactMode ptsBlks 0).re‖ ≤
              ((we + dErr : Nat) : ℝ) / (S_NAT : ℝ))
          (P2 := fun wu du wv dv we =>
            ‖(⟨((wu + du : Int) : ℝ), -((wv + dv : Int) : ℝ)⟩ : ℂ) / (S_NAT : ℝ) -
              (exactObjMode cd sd 2 + blocksExactMode ptsBlks 2)‖ ≤
              ((we + dErr : Nat) : ℝ) / (S_NAT : ℝ))
          (P3 := fun wu du wv dv we =>
            ‖(⟨((wu + du : Int) : ℝ), -((wv + dv : Int) : ℝ)⟩ : ℂ) / (S_NAT : ℝ) -
              (exactObjMode cd sd 3 + blocksExactMode ptsBlks 3)‖ ≤
              ((we + dErr : Nat) : ℝ) / (S_NAT : ℝ))
          h_eq hgt8 hr.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hr.2.2

private lemma checkMinorant_obj_tail_lb {F : ℂ → ℂ} (hF : InBlochClass F)
    (cd sd : Int) (hdir : cd.natAbs * cd.natAbs + sd.natAbs * sd.natAbs ≤ Q_NAT * Q_NAT)
    (K rHiEnd : Nat) (hrHi : (1 / Real.sqrt 3) ^ (K + 2) ≤ (rHiEnd : ℝ) / (S_NAT : ℝ)) :
    let omr0Lo := S_NAT - r0Hi52
    let t0_52 := divCeilNat (eHalfNum * (K + 3) * rHiEnd * S_NAT) (eHalfDen * (K + 2) * omr0Lo)
    ∑ k ∈ Finset.range (K + 1), (exactObjMode cd sd k * taylorCoeff (deriv F) k).re -
        (t0_52 : ℝ) / (S_NAT : ℝ) ≤
      (⟨qVal cd, -qVal sd⟩ * F (1 / Real.sqrt 3 : ℂ)).re := by
  intro omr0Lo t0_52
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
  set r0 : ℝ := 1 / Real.sqrt 3
  have hr0_pos : 0 < r0 := by positivity
  have hr0_lt1 : r0 < 1 := by
    have hs3 : (1 : ℝ) < Real.sqrt 3 := by
      have : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    exact (div_lt_one (by positivity)).mpr hs3
  have hr0_ball : (r0 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0_pos.le]; exact hr0_lt1
  set dirC : ℂ := ⟨qVal cd, -qVal sd⟩
  have hdir_norm : ‖dirC‖ ≤ 1 := by
    have heq : ‖dirC‖ = ‖(⟨qVal cd, qVal sd⟩ : ℂ)‖ := by
      have hsq : ‖dirC‖ ^ 2 = ‖(⟨qVal cd, qVal sd⟩ : ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg dirC, norm_nonneg (⟨qVal cd, qVal sd⟩ : ℂ)]
    rw [heq]; exact dir_norm_le_one cd sd hdir
  have hprim := bloch_prim_taylor_sum hF hr0_ball
  have hprim_dir : HasSum (fun k : ℕ => dirC * (taylorCoeff (deriv F) k * (r0 : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)))
      (dirC * F (r0 : ℂ)) := hprim.mul_left dirC
  have hprim_re : HasSum (fun k : ℕ => (dirC * (taylorCoeff (deriv F) k * (r0 : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ))).re)
      (dirC * F (r0 : ℂ)).re := Complex.reCLM.hasSum hprim_dir
  have hobj_tail_sum := (hasSum_nat_add_iff' (K + 1)).mpr hprim_re
  have hobj_term_eq : ∀ k : ℕ,
      (dirC * (taylorCoeff (deriv F) k * (r0 : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ))).re =
      (exactObjMode cd sd k * taylorCoeff (deriv F) k).re := fun k => by
    congr 1; simp only [exactObjMode, dirC, r0]; push_cast; ring
  have hobj_tail_le :
      |(dirC * F (r0 : ℂ)).re - ∑ k ∈ Finset.range (K + 1), (exactObjMode cd sd k * taylorCoeff (deriv F) k).re| ≤
        (Real.exp 1 / 2) * (((K + 3 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ)) * r0 ^ (K + 2) / (1 - r0) := by
    have htend_abs : Tendsto (fun N => |∑ m ∈ Finset.range N,
        (dirC * (taylorCoeff (deriv F) (m + (K + 1)) * (r0 : ℂ) ^ (m + (K + 1) + 1) / ((m + (K + 1) + 1 : ℕ) : ℂ))).re|)
        atTop (𝓝 |(dirC * F (r0 : ℂ)).re - ∑ k ∈ Finset.range (K + 1), (exactObjMode cd sd k * taylorCoeff (deriv F) k).re|) := by
      have h1 := continuous_abs.continuousAt.tendsto.comp hobj_tail_sum.tendsto_sum_nat
      have hsum_eq : ∑ k ∈ Finset.range (K + 1),
          (dirC * (taylorCoeff (deriv F) k * (r0 : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ))).re =
          ∑ k ∈ Finset.range (K + 1), (exactObjMode cd sd k * taylorCoeff (deriv F) k).re :=
        Finset.sum_congr rfl fun k _ => hobj_term_eq k
      rwa [hsum_eq] at h1
    refine le_of_tendsto htend_abs (Eventually.of_forall fun N => ?_)
    have hterm_b : ∀ m : ℕ,
        |(dirC * (taylorCoeff (deriv F) (m + (K + 1)) * (r0 : ℂ) ^ (m + (K + 1) + 1) / ((m + (K + 1) + 1 : ℕ) : ℂ))).re| ≤
          (Real.exp 1 / 2) * (((K + 3 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ)) * r0 ^ (K + 2) * r0 ^ m := by
      intro m
      have hcoeff := bloch_coeff_exp_bound hF (show 1 ≤ m + (K + 1) by omega)
      have hratio_dec : (((m + (K + 1) : ℕ) : ℝ) + 2) / ((m + (K + 1) + 1 : ℕ) : ℝ) ≤
          ((K + 3 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hnorm_t : |(dirC * (taylorCoeff (deriv F) (m + (K + 1)) * (r0 : ℂ) ^ (m + (K + 1) + 1) / ((m + (K + 1) + 1 : ℕ) : ℂ))).re| ≤
          ‖taylorCoeff (deriv F) (m + (K + 1))‖ * (r0 ^ (m + (K + 1) + 1) / ((m + (K + 1) + 1 : ℕ) : ℝ)) := by
        calc _ ≤ ‖dirC * (taylorCoeff (deriv F) (m + (K + 1)) * (r0 : ℂ) ^ (m + (K + 1) + 1) / ((m + (K + 1) + 1 : ℕ) : ℂ))‖ :=
              Complex.abs_re_le_norm _
          _ = ‖dirC‖ * (‖taylorCoeff (deriv F) (m + (K + 1))‖ * (r0 ^ (m + (K + 1) + 1) / ((m + (K + 1) + 1 : ℕ) : ℝ))) := by
              rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0_pos.le, Complex.norm_natCast]
              ring
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hdir_norm (by positivity)
          _ = _ := one_mul _
      have hpow : r0 ^ (m + (K + 1) + 1) = r0 ^ (K + 2) * r0 ^ m := by
        rw [← pow_add]; congr 1; omega
      calc _ ≤ ‖taylorCoeff (deriv F) (m + (K + 1))‖ * (r0 ^ (m + (K + 1) + 1) / ((m + (K + 1) + 1 : ℕ) : ℝ)) := hnorm_t
        _ ≤ ((Real.exp 1 / 2) * (((m + (K + 1) : ℕ) : ℝ) + 2)) * (r0 ^ (K + 2) * r0 ^ m / ((m + (K + 1) + 1 : ℕ) : ℝ)) := by
            rw [hpow]; exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = (Real.exp 1 / 2) * ((((m + (K + 1) : ℕ) : ℝ) + 2) / ((m + (K + 1) + 1 : ℕ) : ℝ)) * r0 ^ (K + 2) * r0 ^ m := by ring
        _ ≤ (Real.exp 1 / 2) * (((K + 3 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ)) * r0 ^ (K + 2) * r0 ^ m := by
            have h1 := mul_le_mul_of_nonneg_left hratio_dec (by positivity : (0 : ℝ) ≤ Real.exp 1 / 2)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
    have hgeom : ∑ m ∈ Finset.range N, r0 ^ m ≤ 1 / (1 - r0) := by
      have h1mr : 0 < 1 - r0 := by linarith
      have hid : (1 - r0) * (∑ m ∈ Finset.range N, r0 ^ m) = 1 - r0 ^ N := by
        have := geom_sum_mul_neg r0 N; linarith
      rw [le_div_iff₀ h1mr]; linarith [pow_nonneg hr0_pos.le N]
    calc |∑ m ∈ Finset.range N, _|
        ≤ ∑ m ∈ Finset.range N, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range N, (Real.exp 1 / 2) * (((K + 3 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ)) * r0 ^ (K + 2) * r0 ^ m :=
          Finset.sum_le_sum fun m _ => hterm_b m
      _ = (Real.exp 1 / 2) * (((K + 3 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ)) * r0 ^ (K + 2) * ∑ m ∈ Finset.range N, r0 ^ m := by
          rw [Finset.mul_sum]
      _ ≤ (Real.exp 1 / 2) * (((K + 3 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ)) * r0 ^ (K + 2) * (1 / (1 - r0)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = _ := by ring
  have ht0_le : (Real.exp 1 / 2) * (((K + 3 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ)) * r0 ^ (K + 2) / (1 - r0) ≤
      (t0_52 : ℝ) / (S_NAT : ℝ) := by
    have hr0Hi_lt_S : r0Hi52 < S_NAT := by unfold r0Hi52 S_NAT; decide
    have homr0_pos : 0 < omr0Lo := Nat.sub_pos_of_lt hr0Hi_lt_S
    have hden_pos : 0 < eHalfDen * (K + 2) * omr0Lo := by
      have heD : 0 < eHalfDen := by unfold eHalfDen; decide
      exact Nat.mul_pos (Nat.mul_pos heD (Nat.succ_pos _)) homr0_pos
    have homr0_le : (omr0Lo : ℝ) / (S_NAT : ℝ) ≤ 1 - r0 := by
      have hsub : (omr0Lo : ℝ) = (S_NAT : ℝ) - (r0Hi52 : ℝ) := Nat.cast_sub hr0Hi_lt_S.le
      rw [hsub, sub_div, div_self hS.ne']; linarith [r0_bounds.2]
    have hnum_le : (Real.exp 1 / 2) * (((K + 3 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ)) * r0 ^ (K + 2) ≤
        ((eHalfNum : ℝ) / (eHalfDen : ℝ)) * (((K + 3 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ)) * ((rHiEnd : ℝ) / (S_NAT : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right eHalf_bound (by positivity : (0 : ℝ) ≤ ((K + 3 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ))
      exact mul_le_mul h1 hrHi (by positivity) (by positivity)
    have hdiv_le : (Real.exp 1 / 2) * (((K + 3 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ)) * r0 ^ (K + 2) / (1 - r0) ≤
        (((eHalfNum : ℝ) / (eHalfDen : ℝ)) * (((K + 3 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ)) * ((rHiEnd : ℝ) / (S_NAT : ℝ))) /
          ((omr0Lo : ℝ) / (S_NAT : ℝ)) :=
      div_le_div₀ (by positivity) hnum_le (div_pos (by exact_mod_cast homr0_pos) hS) homr0_le
    have hceil := divCeilNat_spec (eHalfNum * (K + 3) * rHiEnd * S_NAT) (eHalfDen * (K + 2) * omr0Lo) hden_pos
    have hceil_div : (((eHalfNum : ℝ) / (eHalfDen : ℝ)) * (((K + 3 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ)) * ((rHiEnd : ℝ) / (S_NAT : ℝ))) /
        ((omr0Lo : ℝ) / (S_NAT : ℝ)) ≤ (t0_52 : ℝ) / (S_NAT : ℝ) := by
      have hden_r : (0 : ℝ) < (eHalfDen : ℝ) * ((K + 2 : ℕ) : ℝ) * (omr0Lo : ℝ) := by
        have : (0 : ℝ) < ((eHalfDen * (K + 2) * omr0Lo : Nat) : ℝ) := by exact_mod_cast hden_pos
        simpa [Nat.cast_mul] using this
      have hsimp : (((eHalfNum : ℝ) / (eHalfDen : ℝ)) * (((K + 3 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ)) * ((rHiEnd : ℝ) / (S_NAT : ℝ))) /
          ((omr0Lo : ℝ) / (S_NAT : ℝ)) =
          ((eHalfNum : ℝ) * ((K + 3 : ℕ) : ℝ) * (rHiEnd : ℝ)) / ((eHalfDen : ℝ) * ((K + 2 : ℕ) : ℝ) * (omr0Lo : ℝ)) := by
        have heD : (eHalfDen : ℝ) ≠ 0 := by unfold eHalfDen; norm_num
        have hK2 : ((K + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hom : (omr0Lo : ℝ) ≠ 0 := by exact_mod_cast homr0_pos.ne'
        field_simp [hS.ne', heD, hK2, hom]
      rw [hsimp, div_le_div_iff₀ hden_r hS]
      simpa [Nat.cast_mul] using hceil
    exact le_trans hdiv_le hceil_div
  have habs := le_trans hobj_tail_le ht0_le
  rw [abs_le] at habs
  have hr0_eq : (r0 : ℂ) = (1 / Real.sqrt 3 : ℂ) := by simp [r0]
  rw [← hr0_eq]; linarith

theorem checkMinorant_sound {bkList : List Nat} (hbk : checkCauchyList bkList = true)
    {K : Nat} {cd sd : Int} {ptsBlks : List (List DualSample)} {s : MinorantBound}
    (hchk : checkMinorant bkList K cd sd ptsBlks s = true)
    {F : ℂ → ℂ} (hF : InBlochClass F) (ha3le : ‖taylorCoeff (deriv F) 3‖ ≤ 331 / 100) :
    let a2 := taylorCoeff (deriv F) 2
    let a3 := taylorCoeff (deriv F) 3
    s.cd = cd ∧ s.sd = sd ∧
    ‖(⟨qVal s.cd, qVal s.sd⟩ : ℂ)‖ ≤ 1 ∧
    ‖(⟨qVal s.p2, qVal s.q2⟩ : ℂ)‖ ≤ (s.p2n : ℝ) / (Q_NAT : ℝ) ∧
    ‖(⟨qVal s.p3, qVal s.q3⟩ : ℂ)‖ ≤ (s.p3n : ℝ) / (Q_NAT : ℝ) ∧
    qVal s.e0 + (qVal s.p2 * a2.re + qVal s.q2 * a2.im) +
        (qVal s.p3 * a3.re + qVal s.q3 * a3.im) ≤
      (⟨qVal s.cd, -qVal s.sd⟩ * F (1 / Real.sqrt 3 : ℂ)).re := by
  unfold checkMinorant at hchk
  by_cases hKbad : (K < 4 || K > maxK) = true
  · simp [hKbad] at hchk
  · simp only [hKbad, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hcdbad : (s.cd != cd || s.sd != sd) = true
    · simp [hcdbad] at hchk
    · simp only [hcdbad, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hdirbad : cd.natAbs * cd.natAbs + sd.natAbs * sd.natAbs > Q_NAT * Q_NAT
      · simp [hdirbad] at hchk
      · simp only [hdirbad, ↓reduceIte] at hchk
        have hK4 : 4 ≤ K := by
          have : ¬(K < 4 ∨ K > maxK) := by simpa [Bool.or_eq_true] using hKbad
          omega
        have hKmax : K ≤ maxK := by
          have : ¬(K < 4 ∨ K > maxK) := by simpa [Bool.or_eq_true] using hKbad
          omega
        have hcd_eq : s.cd = cd ∧ s.sd = sd := by
          simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hcdbad
          exact hcdbad
        have hdir : cd.natAbs * cd.natAbs + sd.natAbs * sd.natAbs ≤ Q_NAT * Q_NAT := by omega
        have hinit0 := initSampleBlocks_spec hF K hKmax ptsBlks
        cases hinit_eq : initSampleBlocks K ptsBlks with
        | mk ok r1 =>
          rcases r1 with ⟨blks, lamSum, scIntSum, tail52, mCnt⟩
          rw [hinit_eq] at hchk hinit0; dsimp only at hchk hinit0
          cases ok with
          | false => simp at hchk
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
            have hinit := hinit0 rfl
            have hsc_eq : scIntSum = blocksScIntSum ptsBlks := hinit.2.1
            have hcnt_eq : mCnt = blocksCount ptsBlks := hinit.2.2.1
            set dErr := modeErr52 K mCnt scIntSum
            set nBlocks := (K + 8) / 8
            set acc := minLoop cd sd K dErr nBlocks 0 r0Lo52 r0Hi52 bkList blks
            have hloop := minLoop_spec hF hbk cd sd hdir K hK4 hKmax ptsBlks nBlocks 0 r0Lo52 r0Hi52 blks
              (by omega) (by simp only [nBlocks]; omega)
              (by simpa [pow_one] using r0_bounds.1.le) (by simpa [pow_one] using r0_bounds.2.le) hinit.1
            simp only [List.drop_zero, Nat.sub_zero, Nat.zero_add, ← hsc_eq, ← hcnt_eq] at hloop
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
            have hokE0 := hchk.1.1
            have hokN2 := hchk.1.2
            have hokN3 := hchk.2
            have hS : (0 : ℝ) < (S_NAT : ℝ) := S_NAT_pos_r
            have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
            have hQS : (0 : ℝ) < (QS_VAL : ℝ) := QS_VAL_pos_r
            refine ⟨hcd_eq.1, hcd_eq.2, ?_, ?_, ?_, ?_⟩
            · rw [hcd_eq.1, hcd_eq.2]; exact dir_norm_le_one cd sd hdir
            · have h1 := normCeil_ge_norm s.p2 s.q2
              have h2 : (normCeil s.p2 s.q2 : ℝ) ≤ (s.p2n : ℝ) := by exact_mod_cast hokN2
              have heq : (⟨qVal s.p2, qVal s.q2⟩ : ℂ) = (⟨(s.p2 : ℝ), (s.q2 : ℝ)⟩ : ℂ) / (Q_NAT : ℝ) := by
                apply Complex.ext <;> simp [qVal]
              rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
              exact div_le_div_of_nonneg_right (le_trans h1 h2) hQ.le
            · have h1 := normCeil_ge_norm s.p3 s.q3
              have h2 : (normCeil s.p3 s.q3 : ℝ) ≤ (s.p3n : ℝ) := by exact_mod_cast hokN3
              have heq : (⟨qVal s.p3, qVal s.q3⟩ : ℂ) = (⟨(s.p3 : ℝ), (s.q3 : ℝ)⟩ : ℂ) / (Q_NAT : ℝ) := by
                apply Complex.ext <;> simp [qVal]
              rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
              exact div_le_div_of_nonneg_right (le_trans h1 h2) hQ.le
            · set omr0Lo := S_NAT - r0Hi52
              set t0_52 := divCeilNat (eHalfNum * (K + 3) * acc.rHiEnd * S_NAT) (eHalfDen * (K + 2) * omr0Lo)
              have hobj_lb := checkMinorant_obj_tail_lb hF cd sd hdir K acc.rHiEnd hloop.1
              set a2 := taylorCoeff (deriv F) 2
              set a3 := taylorCoeff (deriv F) 3
              have hcomb_split :
                  (∑ k ∈ Finset.range (K + 1), ((exactObjMode cd sd k + blocksExactMode ptsBlks k) * taylorCoeff (deriv F) k).re) =
                  (exactObjMode cd sd 0 + blocksExactMode ptsBlks 0).re +
                  ((exactObjMode cd sd 2 + blocksExactMode ptsBlks 2) * a2).re +
                  ((exactObjMode cd sd 3 + blocksExactMode ptsBlks 3) * a3).re +
                  (∑ k ∈ Finset.range (K + 1), if 4 ≤ k then ((exactObjMode cd sd k + blocksExactMode ptsBlks k) * taylorCoeff (deriv F) k).re else 0) := by
                simpa [bloch_coeff_zero hF, a2, a3] using
                  sum_split_023 hK4 (fun k => ((exactObjMode cd sd k + blocksExactMode ptsBlks k) * taylorCoeff (deriv F) k).re)
                    (by simp [bloch_coeff_one hF])
              have hsum_add :
                  (∑ k ∈ Finset.range (K + 1), ((exactObjMode cd sd k + blocksExactMode ptsBlks k) * taylorCoeff (deriv F) k).re) =
                  (∑ k ∈ Finset.range (K + 1), (exactObjMode cd sd k * taylorCoeff (deriv F) k).re) +
                  (∑ k ∈ Finset.range (K + 1), (blocksExactMode ptsBlks k * taylorCoeff (deriv F) k).re) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ => by rw [add_mul, Complex.add_re]
              have hrfin_bound :
                  -(∑ k ∈ Finset.range (K + 1), if 4 ≤ k then ((exactObjMode cd sd k + blocksExactMode ptsBlks k) * taylorCoeff (deriv F) k).re else 0) ≤
                    (acc.rFin52 : ℝ) / (S_NAT : ℝ) :=
                le_trans (neg_tail_re_le_norm_sum K (fun k => exactObjMode cd sd k + blocksExactMode ptsBlks k) (taylorCoeff (deriv F))) hloop.2.2
              have h0_lo : ((acc.wu0 + acc.du0 - Int.ofNat (acc.wErr0 + dErr) : Int) : ℝ) / (S_NAT : ℝ) ≤
                  (exactObjMode cd sd 0 + blocksExactMode ptsBlks 0).re := by
                have h0 := (hloop.2.1 trivial).1
                have hceq : (⟨((acc.wu0 + acc.du0 : Int) : ℝ), 0⟩ : ℂ) / (S_NAT : ℝ) -
                    (((exactObjMode cd sd 0 + blocksExactMode ptsBlks 0).re : ℝ) : ℂ) =
                    ((((acc.wu0 + acc.du0 : Int) : ℝ) / (S_NAT : ℝ) - (exactObjMode cd sd 0 + blocksExactMode ptsBlks 0).re : ℝ) : ℂ) := by
                  apply Complex.ext <;> simp
                rw [hceq, Complex.norm_real, Real.norm_eq_abs, abs_le] at h0
                simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, sub_div]; linarith
              set p2Mid := acc.wu2 + acc.du2
              set q2Mid := acc.wv2 + acc.dv2
              set p3Mid := acc.wu3 + acc.du3
              set q3Mid := acc.wv3 + acc.dv3
              set ep2 := normCeil (p2Mid - s.p2 * QS_VAL) (q2Mid - s.q2 * QS_VAL) + acc.wErr2 + dErr
              set ep3 := normCeil (p3Mid - s.p3 * QS_VAL) (q3Mid - s.q3 * QS_VAL) + acc.wErr3 + dErr
              have hp2_diff : (qVal s.p2 * a2.re + qVal s.q2 * a2.im) -
                  ((exactObjMode cd sd 2 + blocksExactMode ptsBlks 2) * a2).re ≤ (ep2 : ℝ) / (S_NAT : ℝ) := by
                set s2C : ℂ := ⟨qVal s.p2, -qVal s.q2⟩
                have hs2_re : (s2C * a2).re = qVal s.p2 * a2.re + qVal s.q2 * a2.im := by simp [s2C, Complex.mul_re]
                have hs2_dist := mode_complex_approx_dist p2Mid q2Mid s.p2 s.q2 acc.wErr2 dErr _ (hloop.2.1 trivial).2.1
                rw [← hs2_re, ← Complex.sub_re, ← sub_mul]
                calc ((s2C - (exactObjMode cd sd 2 + blocksExactMode ptsBlks 2)) * a2).re
                    ≤ ‖(s2C - (exactObjMode cd sd 2 + blocksExactMode ptsBlks 2)) * a2‖ := Complex.re_le_norm _
                  _ = ‖s2C - (exactObjMode cd sd 2 + blocksExactMode ptsBlks 2)‖ * ‖a2‖ := norm_mul _ _
                  _ ≤ ((ep2 : ℝ) / (S_NAT : ℝ)) * 1 := mul_le_mul hs2_dist (bloch_coeff_two_norm_le_one hF) (norm_nonneg _) (by positivity)
                  _ = (ep2 : ℝ) / (S_NAT : ℝ) := mul_one _
              have hp3_diff : (qVal s.p3 * a3.re + qVal s.q3 * a3.im) -
                  ((exactObjMode cd sd 3 + blocksExactMode ptsBlks 3) * a3).re ≤
                    (divCeilNat (ep3 * 331) 100 : ℝ) / (S_NAT : ℝ) := by
                set s3C : ℂ := ⟨qVal s.p3, -qVal s.q3⟩
                have hs3_re : (s3C * a3).re = qVal s.p3 * a3.re + qVal s.q3 * a3.im := by simp [s3C, Complex.mul_re]
                have hs3_dist := mode_complex_approx_dist p3Mid q3Mid s.p3 s.q3 acc.wErr3 dErr _ (hloop.2.1 trivial).2.2
                have hceil := divCeilNat_spec (ep3 * 331) 100 (by decide)
                have hceil_r : (ep3 : ℝ) * (331 / 100 : ℝ) ≤ (divCeilNat (ep3 * 331) 100 : ℝ) := by
                  have h' : (ep3 : ℝ) * 331 ≤ (divCeilNat (ep3 * 331) 100 : ℝ) * 100 := by
                    simpa [Nat.cast_mul] using hceil
                  linarith
                rw [← hs3_re, ← Complex.sub_re, ← sub_mul]
                calc ((s3C - (exactObjMode cd sd 3 + blocksExactMode ptsBlks 3)) * a3).re
                    ≤ ‖(s3C - (exactObjMode cd sd 3 + blocksExactMode ptsBlks 3)) * a3‖ := Complex.re_le_norm _
                  _ = ‖s3C - (exactObjMode cd sd 3 + blocksExactMode ptsBlks 3)‖ * ‖a3‖ := norm_mul _ _
                  _ ≤ ((ep3 : ℝ) / (S_NAT : ℝ)) * (331 / 100) := mul_le_mul hs3_dist ha3le (norm_nonneg _) (by positivity)
                  _ = ((ep3 : ℝ) * (331 / 100)) / (S_NAT : ℝ) := by ring
                  _ ≤ (divCeilNat (ep3 * 331) 100 : ℝ) / (S_NAT : ℝ) := div_le_div_of_nonneg_right hceil_r hS.le
              have hlam_eq : ((lamSum * 65536 : Nat) : ℝ) / (S_NAT : ℝ) = (lamSum : ℝ) / (Q_NAT : ℝ) := by
                have h65536 : (65536 : ℝ) = (QS_VAL : ℝ) := by unfold QS_VAL; norm_num
                rw [Nat.cast_mul, Nat.cast_ofNat, h65536, S_eq_Q_mul_QS]; field_simp [hQ.ne', hQS.ne']
              have he0_r : qVal s.e0 ≤
                  ((acc.wu0 + acc.du0 - Int.ofNat (acc.wErr0 + dErr) : Int) : ℝ) / (S_NAT : ℝ) -
                  (lamSum : ℝ) / (Q_NAT : ℝ) - (acc.rFin52 : ℝ) / (S_NAT : ℝ) - (t0_52 : ℝ) / (S_NAT : ℝ) -
                  (tail52 : ℝ) / (S_NAT : ℝ) - ((ep2 : ℝ) / (S_NAT : ℝ) + (divCeilNat (ep3 * 331) 100 : ℝ) / (S_NAT : ℝ)) := by
                rw [← q_to_s_eq s.e0]
                have h1 : ((s.e0 * QS_VAL : Int) : ℝ) ≤
                    ((acc.wu0 + acc.du0 - Int.ofNat (acc.wErr0 + dErr) - Int.ofNat (lamSum * 65536) -
                      Int.ofNat acc.rFin52 - Int.ofNat t0_52 - Int.ofNat tail52 -
                      Int.ofNat (ep2 + divCeilNat (ep3 * 331) 100) : Int) : ℝ) := by
                  exact_mod_cast hokE0
                have hdiv := div_le_div_of_nonneg_right h1 hS.le
                have hcast : ((acc.wu0 + acc.du0 - Int.ofNat (acc.wErr0 + dErr) - Int.ofNat (lamSum * 65536) -
                    Int.ofNat acc.rFin52 - Int.ofNat t0_52 - Int.ofNat tail52 -
                    Int.ofNat (ep2 + divCeilNat (ep3 * 331) 100) : Int) : ℝ) / (S_NAT : ℝ) =
                    ((acc.wu0 + acc.du0 - Int.ofNat (acc.wErr0 + dErr) : Int) : ℝ) / (S_NAT : ℝ) -
                    (lamSum : ℝ) / (Q_NAT : ℝ) - (acc.rFin52 : ℝ) / (S_NAT : ℝ) - (t0_52 : ℝ) / (S_NAT : ℝ) -
                    (tail52 : ℝ) / (S_NAT : ℝ) - ((ep2 : ℝ) / (S_NAT : ℝ) + (divCeilNat (ep3 * 331) 100 : ℝ) / (S_NAT : ℝ)) := by
                  simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_add, Int.cast_natCast]
                  rw [sub_div, sub_div, sub_div, sub_div, sub_div, hlam_eq]
                  rw [show ((ep2 + divCeilNat (ep3 * 331) 100 : Nat) : ℝ) / (S_NAT : ℝ) =
                    (ep2 : ℝ) / (S_NAT : ℝ) + (divCeilNat (ep3 * 331) 100 : ℝ) / (S_NAT : ℝ) by push_cast; ring]
                linarith
              rw [hcd_eq.1, hcd_eq.2]
              linarith [he0_r, h0_lo, hp2_diff, hp3_diff, hrfin_bound, hinit.2.2.2, hsum_add, hcomb_split, hobj_lb]

theorem checkOriginRadius_sound {bkList : List Nat} (hbk : checkCauchyList bkList = true)
    {minFn : Nat → MinorantBound} {nMins origIdx : Nat}
    (hMins : ∀ i, i < nMins → ∃ K cd sd ptsBlks, checkMinorant bkList K cd sd ptsBlks (minFn i) = true)
    (hOrig : checkOriginRadius minFn nMins origIdx = true)
    {F : ℂ → ℂ} (hF : InBlochClass F) (ha3le : ‖taylorCoeff (deriv F) 3‖ ≤ 331 / 100) :
    ∀ z ∈ sphere (0 : ℂ) (1 / Real.sqrt 3), (rhoOriginScaled : ℝ) / (cDen : ℝ) ≤ ‖F z‖ := by
  unfold checkOriginRadius at hOrig
  by_cases hge : origIdx ≥ nMins
  · simp [hge] at hOrig
  · simp only [hge, ↓reduceIte] at hOrig
    by_cases hcdbad : ((minFn origIdx).cd != Q_INT || (minFn origIdx).sd != 0) = true
    · simp [hcdbad] at hOrig
    · simp only [hcdbad, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hOrig
      have hlt : origIdx < nMins := by omega
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hcdbad
      obtain ⟨K, cd, sd, ptsBlks, hchk⟩ := hMins origIdx hlt
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      set θ : ℝ := Complex.arg z
      obtain ⟨hG, _, hG_c⟩ := bloch_rotate hF θ
      set u : ℂ := Complex.exp ((θ : ℂ) * I)
      set G : ℂ → ℂ := fun w => starRingEnd ℂ u * F (u * w)
      have hnorm_G : ‖G (1 / Real.sqrt 3 : ℂ)‖ = ‖F z‖ := by
        have hu1 : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
        have huz : u * (1 / Real.sqrt 3 : ℂ) = z := by
          have hp := Complex.norm_mul_exp_arg_mul_I z
          rw [hz] at hp
          simpa [u, θ, mul_comm] using hp
        simp only [G, huz, norm_mul, Complex.norm_conj, hu1, one_mul]
      have ha3G : ‖taylorCoeff (deriv G) 3‖ ≤ 331 / 100 := by
        rw [hG_c 3, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]; exact ha3le
      have hmin := checkMinorant_sound hbk hchk hG ha3G
      rcases hmin with ⟨_, _, _, hp2n, hp3n, hineq⟩
      have hdir1 : (⟨qVal (minFn origIdx).cd, -qVal (minFn origIdx).sd⟩ : ℂ) = 1 := by
        rw [hcdbad.1, hcdbad.2]
        apply Complex.ext
        · simp [qVal, Q_INT_eq_Q_NAT, div_self Q_NAT_pos_r.ne']
        · simp [qVal]
      rw [hdir1, one_mul] at hineq
      have hre_le : (G (1 / Real.sqrt 3 : ℂ)).re ≤ ‖F z‖ := by
        rw [← hnorm_G]; exact Complex.re_le_norm _
      have hQ : (0 : ℝ) < (Q_NAT : ℝ) := Q_NAT_pos_r
      have hcD : (0 : ℝ) < (cDen : ℝ) := cDen_pos_r
      set a2 := taylorCoeff (deriv G) 2
      set a3 := taylorCoeff (deriv G) 3
      have hterm2 : -(qVal (minFn origIdx).p2 * a2.re + qVal (minFn origIdx).q2 * a2.im) ≤
          ((minFn origIdx).p2n : ℝ) / (Q_NAT : ℝ) := by
        have hre : (⟨qVal (minFn origIdx).p2, -qVal (minFn origIdx).q2⟩ * a2).re =
            qVal (minFn origIdx).p2 * a2.re + qVal (minFn origIdx).q2 * a2.im := by simp [Complex.mul_re]
        have hnc : ‖(⟨qVal (minFn origIdx).p2, -qVal (minFn origIdx).q2⟩ : ℂ)‖ =
            ‖(⟨qVal (minFn origIdx).p2, qVal (minFn origIdx).q2⟩ : ℂ)‖ := by
          have hsq : ‖(⟨qVal (minFn origIdx).p2, -qVal (minFn origIdx).q2⟩ : ℂ)‖ ^ 2 =
              ‖(⟨qVal (minFn origIdx).p2, qVal (minFn origIdx).q2⟩ : ℂ)‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; ring
          nlinarith [norm_nonneg (⟨qVal (minFn origIdx).p2, -qVal (minFn origIdx).q2⟩ : ℂ),
            norm_nonneg (⟨qVal (minFn origIdx).p2, qVal (minFn origIdx).q2⟩ : ℂ)]
        rw [← hre]
        calc -((⟨qVal (minFn origIdx).p2, -qVal (minFn origIdx).q2⟩ * a2).re)
            ≤ |_| := neg_le_abs _
          _ ≤ ‖⟨qVal (minFn origIdx).p2, -qVal (minFn origIdx).q2⟩ * a2‖ := Complex.abs_re_le_norm _
          _ = ‖(⟨qVal (minFn origIdx).p2, qVal (minFn origIdx).q2⟩ : ℂ)‖ * ‖a2‖ := by rw [norm_mul, hnc]
          _ ≤ (((minFn origIdx).p2n : ℝ) / (Q_NAT : ℝ)) * 1 :=
              mul_le_mul hp2n (bloch_coeff_two_norm_le_one hG) (norm_nonneg _) (by positivity)
          _ = _ := mul_one _
      have hterm3 : -(qVal (minFn origIdx).p3 * a3.re + qVal (minFn origIdx).q3 * a3.im) ≤
          (divCeilNat ((minFn origIdx).p3n * 331) 100 : ℝ) / (Q_NAT : ℝ) := by
        have hre : (⟨qVal (minFn origIdx).p3, -qVal (minFn origIdx).q3⟩ * a3).re =
            qVal (minFn origIdx).p3 * a3.re + qVal (minFn origIdx).q3 * a3.im := by simp [Complex.mul_re]
        have hnc : ‖(⟨qVal (minFn origIdx).p3, -qVal (minFn origIdx).q3⟩ : ℂ)‖ =
            ‖(⟨qVal (minFn origIdx).p3, qVal (minFn origIdx).q3⟩ : ℂ)‖ := by
          have hsq : ‖(⟨qVal (minFn origIdx).p3, -qVal (minFn origIdx).q3⟩ : ℂ)‖ ^ 2 =
              ‖(⟨qVal (minFn origIdx).p3, qVal (minFn origIdx).q3⟩ : ℂ)‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; ring
          nlinarith [norm_nonneg (⟨qVal (minFn origIdx).p3, -qVal (minFn origIdx).q3⟩ : ℂ),
            norm_nonneg (⟨qVal (minFn origIdx).p3, qVal (minFn origIdx).q3⟩ : ℂ)]
        have hceil := divCeilNat_spec ((minFn origIdx).p3n * 331) 100 (by decide)
        have hceil_r : ((minFn origIdx).p3n : ℝ) * (331 / 100 : ℝ) ≤ (divCeilNat ((minFn origIdx).p3n * 331) 100 : ℝ) := by
          have h' : ((minFn origIdx).p3n : ℝ) * 331 ≤ (divCeilNat ((minFn origIdx).p3n * 331) 100 : ℝ) * 100 := by
            simpa [Nat.cast_mul] using hceil
          linarith
        rw [← hre]
        calc -((⟨qVal (minFn origIdx).p3, -qVal (minFn origIdx).q3⟩ * a3).re)
            ≤ |_| := neg_le_abs _
          _ ≤ ‖⟨qVal (minFn origIdx).p3, -qVal (minFn origIdx).q3⟩ * a3‖ := Complex.abs_re_le_norm _
          _ = ‖(⟨qVal (minFn origIdx).p3, qVal (minFn origIdx).q3⟩ : ℂ)‖ * ‖a3‖ := by rw [norm_mul, hnc]
          _ ≤ (((minFn origIdx).p3n : ℝ) / (Q_NAT : ℝ)) * (331 / 100) :=
              mul_le_mul hp3n ha3G (norm_nonneg _) (by positivity)
          _ = (((minFn origIdx).p3n : ℝ) * (331 / 100)) / (Q_NAT : ℝ) := by ring
          _ ≤ (divCeilNat ((minFn origIdx).p3n * 331) 100 : ℝ) / (Q_NAT : ℝ) :=
              div_le_div_of_nonneg_right hceil_r hQ.le
      have hrho : (rhoOriginScaled : ℝ) / (cDen : ℝ) ≤
          qVal (minFn origIdx).e0 - ((minFn origIdx).p2n : ℝ) / (Q_NAT : ℝ) -
          (divCeilNat ((minFn origIdx).p3n * 331) 100 : ℝ) / (Q_NAT : ℝ) := by
        have h1 : (rhoOriginScaled : ℝ) * (Q_NAT : ℝ) ≤
            (((minFn origIdx).e0 : ℝ) - ((minFn origIdx).p2n : ℝ) - (divCeilNat ((minFn origIdx).p3n * 331) 100 : ℝ)) * (cDen : ℝ) := by
          have hcast : ((rhoOriginScaled * Q_INT : Int) : ℝ) ≤
              (((minFn origIdx).e0 - Int.ofNat (minFn origIdx).p2n - Int.ofNat (divCeilNat ((minFn origIdx).p3n * 331) 100)) * cDen : Int) := by
            exact_mod_cast hOrig
          simpa [Int.cast_mul, Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, Q_INT_eq_Q_NAT] using hcast
        simp only [qVal]
        rw [← sub_div, ← sub_div, div_le_div_iff₀ hcD hQ]; linarith
      linarith

end C57a.Bloch
