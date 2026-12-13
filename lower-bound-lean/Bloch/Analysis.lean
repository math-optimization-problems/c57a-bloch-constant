module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.ENNReal.Real

@[expose] public section

namespace C57a

open Complex Metric Set Filter Topology Real


def HasSchlichtDisk (F : ℂ → ℂ) (R : ℝ) : Prop :=
  ∃ (c : ℂ) (U : Set ℂ), IsOpen U ∧ U ⊆ Metric.ball 0 1 ∧ Set.InjOn F U ∧
    Metric.ball c R ⊆ F '' U

noncomputable def blochRadius (F : ℂ → ℂ) : ENNReal :=
  ⨆ (R : ℝ) (_ : HasSchlichtDisk F R), ENNReal.ofReal R

noncomputable def blochConst : ℝ :=
  (⨅ (F : ℂ → ℂ) (_ : DifferentiableOn ℂ F (Metric.ball 0 1)) (_ : deriv F 0 = 1),
    blochRadius F).toReal


def InBlochClass (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F (ball 0 1) ∧
  F 0 = 0 ∧
  deriv F 0 = 1 ∧
  ∀ z ∈ ball 0 1, (1 - ‖z‖ ^ 2) * ‖deriv F z‖ ≤ 1

noncomputable def taylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  ((k.factorial : ℂ)⁻¹) * iteratedDeriv k f 0

noncomputable def mobiusDisk (a w : ℂ) : ℂ :=
  (w + a) / (1 + starRingEnd ℂ a * w)

lemma mobiusDisk_denom_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 + starRingEnd ℂ a * w ≠ 0 := by
  intro h
  have h1 : ‖starRingEnd ℂ a * w‖ = 1 := by
    have : starRingEnd ℂ a * w = -1 := eq_neg_of_add_eq_zero_right h
    rw [this, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  have h2 : ‖a‖ * ‖w‖ < 1 := by
    calc ‖a‖ * ‖w‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg a)
      _ < 1 := by linarith
  linarith

lemma one_sub_norm_sq_mobiusDisk {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - ‖mobiusDisk a w‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 + starRingEnd ℂ a * w‖ ^ 2 := by
  have hd : 1 + starRingEnd ℂ a * w ≠ 0 := mobiusDisk_denom_ne_zero ha hw
  have hd_pos : 0 < ‖1 + starRingEnd ℂ a * w‖ ^ 2 := by positivity
  simp only [mobiusDisk, norm_div, div_pow]
  rw [one_sub_div hd_pos.ne']
  congr 1
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [hsq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
  ring

lemma mobiusDisk_mapsTo_ball {a : ℂ} (ha : ‖a‖ < 1) :
    MapsTo (mobiusDisk a) (ball 0 1) (ball 0 1) := by
  intro w hw
  rw [mem_ball_zero_iff] at hw ⊢
  have h1 := one_sub_norm_sq_mobiusDisk ha hw.le
  have hnum : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    apply mul_pos <;> nlinarith [norm_nonneg a, norm_nonneg w]
  have hden : 0 < ‖1 + starRingEnd ℂ a * w‖ ^ 2 := by
    have := mobiusDisk_denom_ne_zero ha hw.le; positivity
  have hpos : 0 < 1 - ‖mobiusDisk a w‖ ^ 2 := h1 ▸ div_pos hnum hden
  nlinarith [norm_nonneg (mobiusDisk a w)]

lemma mobiusDisk_comp_neg {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    mobiusDisk (-a) (mobiusDisk a w) = w := by
  have hd1 : 1 + starRingEnd ℂ a * w ≠ 0 := mobiusDisk_denom_ne_zero ha hw.le
  have h1a : (1 : ℂ) - starRingEnd ℂ a * a ≠ 0 := by
    intro h
    have : (1 : ℂ) = starRingEnd ℂ a * a := sub_eq_zero.mp h
    have hre := congrArg Complex.re this
    simp only [Complex.one_re, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hre
    have hsq : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg a]
  have hmw : ‖mobiusDisk a w‖ < 1 := by
    simpa [mem_ball_zero_iff] using mobiusDisk_mapsTo_ball ha (mem_ball_zero_iff.mpr hw)
  have hd2 : 1 + starRingEnd ℂ (-a) * mobiusDisk a w ≠ 0 :=
    mobiusDisk_denom_ne_zero (by simpa using ha) hmw.le
  simp only [mobiusDisk, map_neg, neg_mul] at hd2 ⊢
  rw [div_eq_iff hd2]
  have hnum : (w + a) / (1 + starRingEnd ℂ a * w) + -a =
      (w * (1 - starRingEnd ℂ a * a)) / (1 + starRingEnd ℂ a * w) := by
    rw [eq_div_iff hd1, add_mul, div_mul_cancel₀ _ hd1]; ring
  have hden : 1 + -(starRingEnd ℂ a * ((w + a) / (1 + starRingEnd ℂ a * w))) =
      (1 - starRingEnd ℂ a * a) / (1 + starRingEnd ℂ a * w) := by
    rw [eq_div_iff hd1, add_mul, one_mul, neg_mul, mul_assoc, div_mul_cancel₀ _ hd1]; ring
  rw [hnum, hden]; ring

lemma hasDerivAt_mobiusDisk {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    HasDerivAt (mobiusDisk a) ((1 - (‖a‖ ^ 2 : ℂ)) / (1 + starRingEnd ℂ a * w) ^ 2) w := by
  have hd : 1 + starRingEnd ℂ a * w ≠ 0 := mobiusDisk_denom_ne_zero ha hw
  have hnum : HasDerivAt (fun z : ℂ => z + a) 1 w := (hasDerivAt_id w).add_const a
  have hden : HasDerivAt (fun z : ℂ => 1 + starRingEnd ℂ a * z) (starRingEnd ℂ a) w := by
    simpa using (hasDerivAt_id w).const_mul (starRingEnd ℂ a) |>.const_add (1 : ℂ)
  have hq : HasDerivAt (fun z : ℂ => (z + a) / (1 + starRingEnd ℂ a * z))
      ((1 * (1 + starRingEnd ℂ a * w) - (w + a) * starRingEnd ℂ a) /
        (1 + starRingEnd ℂ a * w) ^ 2) w :=
    hnum.fun_div hden hd
  have hnorm : (‖a‖ ^ 2 : ℂ) = a * starRingEnd ℂ a := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hval : (1 * (1 + starRingEnd ℂ a * w) - (w + a) * starRingEnd ℂ a) /
        (1 + starRingEnd ℂ a * w) ^ 2 =
      (1 - (‖a‖ ^ 2 : ℂ)) / (1 + starRingEnd ℂ a * w) ^ 2 := by
    rw [hnorm]; ring
  change HasDerivAt (fun z : ℂ => (z + a) / (1 + starRingEnd ℂ a * z)) _ w
  rwa [← hval]

lemma differentiableOn_mobiusDisk {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (mobiusDisk a) (ball 0 1) := fun _w hw =>
  (hasDerivAt_mobiusDisk ha (mem_ball_zero_iff.mp hw).le).differentiableAt.differentiableWithinAt

lemma isOpen_mobiusDisk_image {a : ℂ} (ha : ‖a‖ < 1) {U : Set ℂ} (hU : IsOpen U)
    (hU_sub : U ⊆ ball 0 1) : IsOpen (mobiusDisk a '' U) := by
  have heq : mobiusDisk a '' U = ball 0 1 ∩ mobiusDisk (-a) ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp (hU_sub hw)
      exact ⟨mobiusDisk_mapsTo_ball ha (hU_sub hw), by
        simpa [mem_preimage, mobiusDisk_comp_neg ha hw1] using hw⟩
    · rintro ⟨hz, hpre⟩
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      refine ⟨mobiusDisk (-a) z, hpre, ?_⟩
      have ha' : ‖-a‖ < 1 := by simpa using ha
      have := mobiusDisk_comp_neg ha' hz1
      simpa using this
  rw [heq]
  have hcont : ContinuousOn (mobiusDisk (-a)) (ball 0 1) :=
    (differentiableOn_mobiusDisk (by simpa using ha)).continuousOn
  exact hcont.isOpen_inter_preimage isOpen_ball hU

theorem hasSchlichtDisk_of_blochClass {R : ℝ} (hR : 0 < R)
    (hB : ∀ G : ℂ → ℂ, InBlochClass G → HasSchlichtDisk G R)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : deriv F 0 = 1)
    {r : ℝ} (hr : r < R) : HasSchlichtDisk F r := by
  by_cases hr0 : r ≤ 0
  · refine ⟨0, ∅, isOpen_empty, empty_subset _, injOn_empty F, ?_⟩
    have : ball (0 : ℂ) r = ∅ := Metric.ball_eq_empty.mpr hr0
    rw [this]; exact empty_subset _
  push Not at hr0
  obtain ⟨ρ, hρ_gt, hρ_lt⟩ := exists_between (show r / R < 1 by rwa [div_lt_one hR])
  have hρ_pos : 0 < ρ := lt_trans (div_pos hr0 hR) hρ_gt
  set Fρ : ℂ → ℂ := fun z => F ((ρ : ℂ) * z) / (ρ : ℂ)
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
  have hFρ_diff : DifferentiableOn ℂ Fρ (ball 0 (1 / ρ)) := by
    intro z hz
    have hρz : (ρ : ℂ) * z ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      calc ρ * ‖z‖ < ρ * (1 / ρ) := mul_lt_mul_of_pos_left hz hρ_pos
        _ = 1 := mul_one_div_cancel hρ_pos.ne'
    have h1 : DifferentiableAt ℂ F ((ρ : ℂ) * z) := hF.differentiableAt (isOpen_ball.mem_nhds hρz)
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (ρ : ℂ) * w) z := differentiableAt_id.const_mul _
    exact ((h1.comp z h2).div_const (ρ : ℂ)).differentiableWithinAt
  have hFρ_deriv : ∀ z ∈ ball 0 (1 / ρ), deriv Fρ z = deriv F ((ρ : ℂ) * z) := by
    intro z hz
    have hρz : (ρ : ℂ) * z ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      calc ρ * ‖z‖ < ρ * (1 / ρ) := mul_lt_mul_of_pos_left hz hρ_pos
        _ = 1 := mul_one_div_cancel hρ_pos.ne'
    have h1 : HasDerivAt F (deriv F ((ρ : ℂ) * z)) ((ρ : ℂ) * z) :=
      (hF.differentiableAt (isOpen_ball.mem_nhds hρz)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => (ρ : ℂ) * w) (ρ : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (ρ : ℂ)
    have h3 := (h1.comp z h2).div_const (ρ : ℂ)
    simpa [Fρ, mul_div_cancel_right₀ _ hρ_ne] using h3.deriv
  have hcl_sub : closedBall (0 : ℂ) 1 ⊆ ball 0 (1 / ρ) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt hz ((one_lt_div hρ_pos).mpr hρ_lt)
  set m : ℂ → ℝ := fun z => (1 - ‖z‖ ^ 2) * ‖deriv Fρ z‖
  have hm_cont : ContinuousOn m (closedBall 0 1) := by
    have hd_cont : ContinuousOn (deriv Fρ) (closedBall 0 1) :=
      ((hFρ_diff.deriv isOpen_ball).continuousOn).mono hcl_sub
    exact ((continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).mul hd_cont.norm)
  obtain ⟨a, ha_cl, ha_max⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn (nonempty_closedBall.mpr zero_le_one) hm_cont
  have h0_mem : (0 : ℂ) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  have hm0 : m 0 = 1 := by
    have h0_ball : (0 : ℂ) ∈ ball 0 (1 / ρ) := hcl_sub h0_mem
    simp [m, hFρ_deriv 0 h0_ball, hF0]
  have hM_ge : 1 ≤ m a := hm0 ▸ ha_max h0_mem
  have ha_norm_lt : ‖a‖ < 1 := by
    have hle : ‖a‖ ≤ 1 := mem_closedBall_zero_iff.mp ha_cl
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso; have : m a = 0 := by simp [m, heq]
      linarith
  have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hFρ'_ne : deriv Fρ a ≠ 0 := by
    intro h0; have : m a = 0 := by simp [m, h0]
    linarith
  set scale : ℂ := ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * deriv Fρ a
  have hscale_ne : scale ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr h1a_pos.ne') hFρ'_ne
  have hscale_norm : ‖scale‖ = m a := by
    simp only [scale, m, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1a_pos.le]
  set G : ℂ → ℂ := fun w => (Fρ (mobiusDisk a w) - Fρ a) / scale
  have hG_deriv : ∀ w ∈ ball 0 1,
      HasDerivAt G (deriv Fρ (mobiusDisk a w) /
        (deriv Fρ a * (1 + starRingEnd ℂ a * w) ^ 2)) w := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hτw : mobiusDisk a w ∈ ball 0 1 := mobiusDisk_mapsTo_ball ha_norm_lt hw
    have hF1 : HasDerivAt Fρ (deriv Fρ (mobiusDisk a w)) (mobiusDisk a w) :=
      (hFρ_diff.differentiableAt (isOpen_ball.mem_nhds (hcl_sub (ball_subset_closedBall hτw)))).hasDerivAt
    have hτ1 := hasDerivAt_mobiusDisk ha_norm_lt hw1.le
    have hcomp := ((hF1.comp w hτ1).sub_const (Fρ a)).div_const scale
    have hval : deriv Fρ (mobiusDisk a w) * ((1 - (‖a‖ ^ 2 : ℂ)) / (1 + starRingEnd ℂ a * w) ^ 2) / scale =
        deriv Fρ (mobiusDisk a w) / (deriv Fρ a * (1 + starRingEnd ℂ a * w) ^ 2) := by
      have h1a_c : (1 - (‖a‖ ^ 2 : ℂ)) ≠ 0 := by
        have := Complex.ofReal_ne_zero.mpr h1a_pos.ne'
        simpa using this
      simp only [scale, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
      field_simp [h1a_c, hFρ'_ne]
    simpa only [G, Function.comp_def, hval] using hcomp
  have hG_bloch : InBlochClass G := by
    refine ⟨fun w hw => (hG_deriv w hw).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩
    · simp [G, mobiusDisk]
    · have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
      have := (hG_deriv 0 h0).deriv
      simp [mobiusDisk, hFρ'_ne] at this ⊢
      exact this
    · intro w hw
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      rw [(hG_deriv w hw).deriv]
      have hd_ne : 1 + starRingEnd ℂ a * w ≠ 0 := mobiusDisk_denom_ne_zero ha_norm_lt hw1.le
      have h1 := one_sub_norm_sq_mobiusDisk ha_norm_lt hw1.le
      have hτ_cl : mobiusDisk a w ∈ closedBall 0 1 :=
        ball_subset_closedBall (mobiusDisk_mapsTo_ball ha_norm_lt hw)
      have hmax_w : m (mobiusDisk a w) ≤ m a := ha_max hτ_cl
      have hrel : (1 - ‖w‖ ^ 2) * ‖deriv Fρ (mobiusDisk a w) /
            (deriv Fρ a * (1 + starRingEnd ℂ a * w) ^ 2)‖ =
          m (mobiusDisk a w) / m a := by
        simp only [m, norm_div, norm_mul, norm_pow]
        rw [h1]
        have hd2 : ‖1 + starRingEnd ℂ a * w‖ ^ 2 ≠ 0 := by positivity
        have hF'_n : ‖deriv Fρ a‖ ≠ 0 := norm_ne_zero_iff.mpr hFρ'_ne
        field_simp [h1a_pos.ne', hd2, hF'_n]
      rw [hrel]
      exact (div_le_one (by linarith)).mpr hmax_w
  rcases hB G hG_bloch with ⟨c, U, hU_open, hU_sub, hG_inj, hball⟩
  set V : Set ℂ := (fun z : ℂ => (ρ : ℂ) * z) '' (mobiusDisk a '' U)
  have hV_open : IsOpen V := by
    have hU' : IsOpen (mobiusDisk a '' U) := isOpen_mobiusDisk_image ha_norm_lt hU_open hU_sub
    exact (Homeomorph.mulLeft₀ (ρ : ℂ) hρ_ne).isOpenMap _ hU'
  have hV_sub : V ⊆ ball 0 1 := by
    rintro _ ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    have hτw : ‖mobiusDisk a w‖ < 1 := mem_ball_zero_iff.mp (mobiusDisk_mapsTo_ball ha_norm_lt (hU_sub hw))
    nlinarith
  have hscale_ρ : (ρ : ℂ) * scale ≠ 0 := mul_ne_zero hρ_ne hscale_ne
  have hF_eq : ∀ w ∈ ball 0 1,
      F ((ρ : ℂ) * mobiusDisk a w) = ((ρ : ℂ) * scale) * G w + (ρ : ℂ) * Fρ a := by
    intro w _; simp only [G, Fρ]; field_simp [hρ_ne, hscale_ne]; ring
  have hV_inj : InjOn F V := by
    rintro _ ⟨_, ⟨w₁, hw₁, rfl⟩, rfl⟩ _ ⟨_, ⟨w₂, hw₂, rfl⟩, rfl⟩ hFeq
    rw [hF_eq w₁ (hU_sub hw₁), hF_eq w₂ (hU_sub hw₂)] at hFeq
    have hGw : G w₁ = G w₂ := mul_left_cancel₀ hscale_ρ (add_right_cancel hFeq)
    rw [hG_inj hw₁ hw₂ hGw]
  refine ⟨((ρ : ℂ) * scale) * c + (ρ : ℂ) * Fρ a, V, hV_open, hV_sub, hV_inj, ?_⟩
  intro y hy
  have hr_le : r ≤ ‖(ρ : ℂ) * scale‖ * R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, hscale_norm]
    have h1 : r < ρ * R := (div_lt_iff₀ hR).mp hρ_gt
    nlinarith
  set y' : ℂ := ((ρ : ℂ) * scale)⁻¹ * (y - (ρ : ℂ) * Fρ a)
  have hy' : y' ∈ ball c R := by
    rw [mem_ball_iff_norm] at hy ⊢
    have hdiff : y' - c = ((ρ : ℂ) * scale)⁻¹ * (y - (((ρ : ℂ) * scale) * c + (ρ : ℂ) * Fρ a)) := by
      simp only [y']; field_simp [hscale_ρ]; ring
    rw [hdiff, norm_mul, norm_inv]
    have hsn : 0 < ‖(ρ : ℂ) * scale‖ := norm_pos_iff.mpr hscale_ρ
    calc ‖(ρ : ℂ) * scale‖⁻¹ * ‖y - (((ρ : ℂ) * scale) * c + (ρ : ℂ) * Fρ a)‖
        < ‖(ρ : ℂ) * scale‖⁻¹ * r := by gcongr
      _ ≤ ‖(ρ : ℂ) * scale‖⁻¹ * (‖(ρ : ℂ) * scale‖ * R) := by gcongr
      _ = R := by field_simp [hsn.ne']
  rcases hball hy' with ⟨w, hw, hGw⟩
  refine ⟨(ρ : ℂ) * mobiusDisk a w, ⟨mobiusDisk a w, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
  rw [hF_eq w (hU_sub hw), hGw]
  simp only [y']; field_simp [hscale_ρ]; ring

theorem blochConst_ge_of_forall_hasSchlichtDisk {R : ℝ} (hR : 0 ≤ R)
    (hAll : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) → deriv F 0 = 1 →
      ∀ r : ℝ, r < R → HasSchlichtDisk F r) :
    R ≤ blochConst := by
  have hid_radius : blochRadius id ≤ 1 := by
    unfold blochRadius
    refine iSup₂_le fun r hr => ?_
    rcases hr with ⟨c, U, _, hU_sub, _, hball⟩
    have hr1 : r ≤ 1 := by
      by_contra hlt
      push Not at hlt
      let δ : ℝ := (r + 1) / 2
      have hδ_def : δ = (r + 1) / 2 := rfl
      have hδ_gt : 1 < δ := by linarith
      have hδ_lt : δ < r := by linarith
      have hδ_pos : 0 ≤ δ := by linarith
      have hp1 : c + (δ : ℂ) ∈ ball c r := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hδ_pos]
        exact hδ_lt
      have hp2 : c - (δ : ℂ) ∈ ball c r := by
        rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hδ_pos]
        exact hδ_lt
      have hm1 : c + (δ : ℂ) ∈ ball (0 : ℂ) 1 := by
        rcases hball hp1 with ⟨w, hw, rfl⟩; exact hU_sub hw
      have hm2 : c - (δ : ℂ) ∈ ball (0 : ℂ) 1 := by
        rcases hball hp2 with ⟨w, hw, rfl⟩; exact hU_sub hw
      rw [mem_ball_zero_iff] at hm1 hm2
      have h2δ : ‖(2 * δ : ℂ)‖ ≤ ‖c + (δ : ℂ)‖ + ‖c - (δ : ℂ)‖ := by
        have : (2 * δ : ℂ) = (c + (δ : ℂ)) - (c - (δ : ℂ)) := by ring
        rw [this]; exact norm_sub_le _ _
      have h2δ' : ‖(2 * δ : ℂ)‖ = 2 * δ := by
        rw [show (2 * δ : ℂ) = ((2 * δ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    exact ENNReal.ofReal_le_one.mpr hr1
  have hinf_ne_top :
      (⨅ (F : ℂ → ℂ) (_ : DifferentiableOn ℂ F (ball 0 1)) (_ : deriv F 0 = 1),
        blochRadius F) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc (⨅ (F : ℂ → ℂ) (_ : DifferentiableOn ℂ F (ball 0 1)) (_ : deriv F 0 = 1), blochRadius F)
        ≤ ⨅ (_ : DifferentiableOn ℂ id (ball 0 1)) (_ : deriv id 0 = 1), blochRadius id :=
          iInf_le _ id
      _ ≤ ⨅ (_ : deriv id 0 = 1), blochRadius id := iInf_le _ differentiableOn_id
      _ ≤ blochRadius id := iInf_le _ (by simp)
      _ ≤ 1 := hid_radius
  have hinf_ge : ENNReal.ofReal R ≤
      ⨅ (F : ℂ → ℂ) (_ : DifferentiableOn ℂ F (ball 0 1)) (_ : deriv F 0 = 1), blochRadius F := by
    refine le_iInf fun F => le_iInf fun hF => le_iInf fun hF0 => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    by_cases hR0 : R = 0
    · simp [hR0]
    have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    by_cases hε_top : ε = ⊤
    · simp [hε_top]
    set δ : ℝ := min (R / 2) (ε.toReal / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hRpos) (half_pos (ENNReal.toReal_pos hε.ne' hε_top))
    have hsch : HasSchlichtDisk F (R - δ) := hAll F hF hF0 (R - δ) (by linarith)
    have hle_rad : ENNReal.ofReal (R - δ) ≤ blochRadius F :=
      le_iSup₂_of_le (R - δ) hsch le_rfl
    have hδ_le_ε : ENNReal.ofReal δ ≤ ε := by
      calc ENNReal.ofReal δ ≤ ENNReal.ofReal ε.toReal :=
            ENNReal.ofReal_le_ofReal (le_trans (min_le_right _ _)
              (by linarith [ENNReal.toReal_nonneg (a := ε)]))
        _ = ε := ENNReal.ofReal_toReal hε_top
    calc ENNReal.ofReal R = ENNReal.ofReal ((R - δ) + δ) := by rw [sub_add_cancel]
      _ = ENNReal.ofReal (R - δ) + ENNReal.ofReal δ :=
          ENNReal.ofReal_add (by linarith [min_le_left (R / 2) (ε.toReal / 2)]) hδ_pos.le
      _ ≤ blochRadius F + ε := add_le_add hle_rad hδ_le_ε
  unfold blochConst
  calc R = (ENNReal.ofReal R).toReal := (ENNReal.toReal_ofReal hR).symm
    _ ≤ _ := ENNReal.toReal_mono hinf_ne_top hinf_ge


lemma deriv_differentiableOn {F : ℂ → ℂ} (hF : InBlochClass F) :
    DifferentiableOn ℂ (deriv F) (ball 0 1) :=
  hF.1.deriv isOpen_ball

lemma iteratedDeriv_differentiableOn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n f) (ball 0 1) := by
  induction n with
  | zero => simpa using hf
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv isOpen_ball

lemma bloch_taylor_sum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {z : ℂ} (hz : z ∈ ball 0 1) :
    HasSum (fun k : ℕ => taylorCoeff f k * z ^ k) (f z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hf hz
  convert h using 1
  ext k
  simp only [taylorCoeff, sub_zero, smul_eq_mul]
  ring

lemma bloch_coeff_zero {F : ℂ → ℂ} (hF : InBlochClass F) :
    taylorCoeff (deriv F) 0 = 1 := by
  simp [taylorCoeff, hF.2.2.1]

lemma bloch_deriv_deriv_zero {F : ℂ → ℂ} (hF : InBlochClass F) :
    deriv (deriv F) 0 = 0 := by
  set f := deriv F
  have hf : DifferentiableOn ℂ f (ball 0 1) := deriv_differentiableOn hF
  have hf0 : f 0 = 1 := hF.2.2.1
  have hbound : ∀ z ∈ ball 0 1, (1 - ‖z‖ ^ 2) * ‖f z‖ ≤ 1 := hF.2.2.2
  by_contra hne
  set u : ℂ := starRingEnd ℂ (deriv f 0) / (‖deriv f 0‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_ne_zero_iff.mpr hne]
  have hprod : deriv f 0 * u = (‖deriv f 0‖ : ℂ) := by
    simp only [u]
    have h1 : deriv f 0 * starRingEnd ℂ (deriv f 0) = (‖deriv f 0‖ ^ 2 : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have hne_r : (‖deriv f 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
    calc deriv f 0 * (starRingEnd ℂ (deriv f 0) / (‖deriv f 0‖ : ℂ))
        = (deriv f 0 * starRingEnd ℂ (deriv f 0)) / (‖deriv f 0‖ : ℂ) := by ring
      _ = (‖deriv f 0‖ ^ 2 : ℂ) / (‖deriv f 0‖ : ℂ) := by rw [h1]
      _ = (‖deriv f 0‖ : ℂ) := by field_simp [hne_r]
  set g : ℂ → ℂ := fun w => f (w * u)
  have hg_deriv : HasDerivAt g (deriv f 0 * u) 0 := by
    have hfd : HasDerivAt f (deriv f 0) (0 * u) := by
      simpa using (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hwu : HasDerivAt (fun w : ℂ => w * u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const u
    simpa [g, Function.comp_def] using hfd.comp (0 : ℂ) hwu
  have hre_deriv : HasDerivAt (fun t : ℝ => (g (t : ℂ)).re) ‖deriv f 0‖ 0 := by
    have h1 : HasDerivAt (fun t : ℝ => g (t : ℂ)) (deriv f 0 * u) 0 := hg_deriv.comp_ofReal
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    simpa [Function.comp_def, hprod] using h2
  set φ : ℝ → ℝ := fun t => (1 - t ^ 2) * (g (t : ℂ)).re
  have hφ_deriv : HasDerivAt φ ‖deriv f 0‖ 0 := by
    have hpoly : HasDerivAt (fun t : ℝ => 1 - t ^ 2) 0 0 := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
      simpa using hsq.const_sub (1 : ℝ)
    have hmul := hpoly.fun_mul hre_deriv
    simpa [φ, g, hf0] using hmul
  have hφ_le : ∀ t ∈ Ioo (-1 : ℝ) 1, φ t ≤ φ 0 := by
    intro t ht
    have htz : (t : ℂ) * u ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hu_norm, mul_one, Real.norm_eq_abs]
      exact abs_lt.mpr ht
    have h1 : (1 - t ^ 2) * ‖f ((t : ℂ) * u)‖ ≤ 1 := by
      have hb := hbound ((t : ℂ) * u) htz
      have hnt : ‖(t : ℂ) * u‖ ^ 2 = t ^ 2 := by
        rw [norm_mul, Complex.norm_real, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
      rwa [hnt] at hb
    have h2 : (1 - t ^ 2) * (f ((t : ℂ) * u)).re ≤ (1 - t ^ 2) * ‖f ((t : ℂ) * u)‖ := by
      apply mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
      nlinarith [ht.1, ht.2]
    simpa [φ, g, hf0] using le_trans h2 h1
  have hloc : IsLocalMax φ 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hφ_le t ht
  have hzero : ‖deriv f 0‖ = 0 := hloc.hasDerivAt_eq_zero hφ_deriv
  exact hne (norm_eq_zero.mp hzero)

lemma bloch_coeff_one {F : ℂ → ℂ} (hF : InBlochClass F) :
    taylorCoeff (deriv F) 1 = 0 := by
  simp [taylorCoeff, bloch_deriv_deriv_zero hF]

lemma bloch_coeff_two_norm_le_one {F : ℂ → ℂ} (hF : InBlochClass F) :
    ‖taylorCoeff (deriv F) 2‖ ≤ 1 := by
  set f := deriv F
  have hf : DifferentiableOn ℂ f (ball 0 1) := deriv_differentiableOn hF
  have hf0 : f 0 = 1 := hF.2.2.1
  have hf'0 : deriv f 0 = 0 := bloch_deriv_deriv_zero hF
  set q1 : ℂ → ℂ := dslope f 0
  have hq1_diff : DifferentiableOn ℂ q1 (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hf
  have hq1_0 : q1 0 = 0 := by simp [q1, dslope_same, hf'0]
  set q2 : ℂ → ℂ := dslope q1 0
  have hq2_diff : DifferentiableOn ℂ q2 (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hq1_diff
  have hf_eq : ∀ z : ℂ, f z = 1 + z ^ 2 * q2 z := by
    intro z
    have h1 : z * q1 z = f z - f 0 := by simpa [q1, smul_eq_mul] using sub_smul_dslope f 0 z
    have h2 : z * q2 z = q1 z - q1 0 := by simpa [q2, smul_eq_mul] using sub_smul_dslope q1 0 z
    rw [hf0] at h1; rw [hq1_0, sub_zero] at h2
    calc f z = 1 + z * q1 z := by linear_combination -h1
      _ = 1 + z * (z * q2 z) := by rw [h2]
      _ = 1 + z ^ 2 * q2 z := by ring
  have hq2_zero : q2 0 = taylorCoeff f 2 := by
    have hderiv_f : ∀ z ∈ ball 0 1, deriv f z = 2 * z * q2 z + z ^ 2 * deriv q2 z := by
      intro z hz
      have hq2a := (hq2_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hsq : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
        simpa [pow_one] using (hasDerivAt_id z).fun_pow 2
      have hf' : HasDerivAt (fun w : ℂ => 1 + w ^ 2 * q2 w) (2 * z * q2 z + z ^ 2 * deriv q2 z) z := by
        simpa using (hsq.fun_mul hq2a).const_add (1 : ℂ)
      have heq_f : f = fun w => 1 + w ^ 2 * q2 w := funext hf_eq
      rw [heq_f]; exact hf'.deriv
    have hderiv_ev : deriv f =ᶠ[𝓝 0] (fun z => 2 * z * q2 z + z ^ 2 * deriv q2 z) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      exact hderiv_f z hz
    have hq2d' : DifferentiableAt ℂ (deriv q2) 0 :=
      (hq2_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hq2a0 := (hq2_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hterm1 : HasDerivAt (fun z : ℂ => 2 * z * q2 z) (2 * q2 0) 0 := by
      have h2z : HasDerivAt (fun z : ℂ => 2 * z) 2 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
      simpa using h2z.fun_mul hq2a0
    have hterm2 : HasDerivAt (fun z : ℂ => z ^ 2 * deriv q2 z) 0 0 := by
      have hsq : HasDerivAt (fun z : ℂ => z ^ 2) 0 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).fun_pow 2
      simpa using hsq.fun_mul hq2d'.hasDerivAt
    have hdd : deriv (deriv f) 0 = 2 * q2 0 := by
      rw [hderiv_ev.deriv_eq]
      simpa using (hterm1.fun_add hterm2).deriv
    rw [taylorCoeff, iteratedDeriv_succ, iteratedDeriv_one, hdd]
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    ring
  rw [← hq2_zero]
  by_cases hq0 : q2 0 = 0
  · simp [hq0]
  set θ : ℝ := -(Complex.arg (q2 0)) / 2
  set u : ℂ := Complex.exp ((θ : ℂ) * I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu_sq : u ^ 2 * q2 0 = (‖q2 0‖ : ℂ) := by
    have h1 : u ^ 2 = Complex.exp ((-(Complex.arg (q2 0)) : ℂ) * I) := by
      simp only [u, ← Complex.exp_nat_mul]
      congr 1; simp only [θ]; push_cast; ring
    rw [h1]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (q2 0)
    calc Complex.exp ((-(Complex.arg (q2 0)) : ℂ) * I) * q2 0
        = Complex.exp ((-(Complex.arg (q2 0)) : ℂ) * I) *
            ((‖q2 0‖ : ℂ) * Complex.exp ((Complex.arg (q2 0) : ℂ) * I)) := by rw [hpolar]
      _ = (‖q2 0‖ : ℂ) * (Complex.exp ((-(Complex.arg (q2 0)) : ℂ) * I) *
            Complex.exp ((Complex.arg (q2 0) : ℂ) * I)) := by ring
      _ = (‖q2 0‖ : ℂ) * Complex.exp 0 := by rw [← Complex.exp_add]; simp
      _ = (‖q2 0‖ : ℂ) := by simp
  have hle_t : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t ^ 2) * (u ^ 2 * q2 ((t : ℂ) * u)).re ≤ 1 := by
    intro t ht
    have htz : (t : ℂ) * u ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hu_norm, mul_one,
        Real.norm_of_nonneg ht.1.le]
      exact ht.2
    have hnt : ‖(t : ℂ) * u‖ ^ 2 = t ^ 2 := by
      rw [norm_mul, Complex.norm_real, hu_norm, mul_one, Real.norm_of_nonneg ht.1.le]
    have hb : (1 - t ^ 2) * (f ((t : ℂ) * u)).re ≤ 1 := by
      have h1 := hF.2.2.2 ((t : ℂ) * u) htz
      rw [hnt] at h1
      exact le_trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by nlinarith [ht.1, ht.2])) h1
    have hre : (f ((t : ℂ) * u)).re = 1 + t ^ 2 * (u ^ 2 * q2 ((t : ℂ) * u)).re := by
      rw [hf_eq ((t : ℂ) * u)]
      have : ((t : ℂ) * u) ^ 2 * q2 ((t : ℂ) * u) = ((t ^ 2 : ℝ) : ℂ) * (u ^ 2 * q2 ((t : ℂ) * u)) := by
        push_cast; ring
      rw [this, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
    rw [hre] at hb
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht.1
    nlinarith
  have htend : Tendsto (fun t : ℝ => (1 - t ^ 2) * (u ^ 2 * q2 ((t : ℂ) * u)).re)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 - 0 ^ 2) * (u ^ 2 * q2 (((0 : ℝ) : ℂ) * u)).re)) := by
    have hq2c : ContinuousAt q2 (((0 : ℝ) : ℂ) * u) := by
      simpa using (hq2_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).continuousAt
    have htu : ContinuousAt (fun t : ℝ => (t : ℂ) * u) 0 :=
      (Complex.continuous_ofReal.mul continuous_const).continuousAt
    have hc1 : ContinuousAt (fun t : ℝ => (u ^ 2 * q2 ((t : ℂ) * u)).re) 0 :=
      Complex.continuous_re.continuousAt.comp
        (continuousAt_const.mul (ContinuousAt.comp (g := q2) (f := fun t : ℝ => (t : ℂ) * u) hq2c htu))
    have hc2 : ContinuousAt (fun t : ℝ => (1 - t ^ 2) * (u ^ 2 * q2 ((t : ℂ) * u)).re) 0 :=
      (continuousAt_const.sub (continuousAt_id.pow 2)).mul hc1
    exact hc2.continuousWithinAt
  have hlim_le : (1 - (0 : ℝ) ^ 2) * (u ^ 2 * q2 (((0 : ℝ) : ℂ) * u)).re ≤ 1 :=
    le_of_tendsto htend (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      exact hle_t t ht)
  simpa [hu_sq] using hlim_le

lemma bloch_coeff_cauchy_sq {F : ℂ → ℂ} (hF : InBlochClass F) {k : ℕ} (hk : 1 ≤ k) :
    ‖taylorCoeff (deriv F) k‖ ^ 2 * (4 * (k : ℝ) ^ k) ≤ ((k + 2 : ℝ) ^ (k + 2)) := by
  set f := deriv F
  have hf : DifferentiableOn ℂ f (ball 0 1) := deriv_differentiableOn hF
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
  set R : ℝ := Real.sqrt ((k : ℝ) / ((k : ℝ) + 2))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos hk_pos hk2_pos)
  have hR_sq : R ^ 2 = (k : ℝ) / ((k : ℝ) + 2) := Real.sq_sqrt (div_nonneg hk_pos.le hk2_pos.le)
  have hR_lt1 : R < 1 := by
    have hlt : (k : ℝ) / ((k : ℝ) + 2) < 1 := (div_lt_one hk2_pos).mpr (by linarith)
    nlinarith [hR_sq, hR_pos]
  have hcl_sub : closedBall (0 : ℂ) R ⊆ ball 0 1 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hz hR_lt1
  have hdiff : DiffContOnCl ℂ f (ball 0 R) := by
    refine ⟨hf.mono (ball_subset_ball hR_lt1.le), ?_⟩
    rw [closure_ball (0 : ℂ) hR_pos.ne']
    exact hf.continuousOn.mono hcl_sub
  have hC : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ ((k : ℝ) + 2) / 2 := by
    intro z hz
    have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
    have hb := hF.2.2.2 z (hcl_sub (sphere_subset_closedBall hz))
    rw [hzn, hR_sq] at hb
    have h1m : 1 - (k : ℝ) / ((k : ℝ) + 2) = 2 / ((k : ℝ) + 2) := by
      field_simp [hk2_pos.ne']; ring
    rw [h1m] at hb
    calc ‖f z‖ = ((k : ℝ) + 2) / 2 * (2 / ((k : ℝ) + 2) * ‖f z‖) := by
          field_simp [hk2_pos.ne']
      _ ≤ ((k : ℝ) + 2) / 2 * 1 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ((k : ℝ) + 2) / 2 := mul_one _
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR_pos hdiff hC
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have ha_le : ‖taylorCoeff f k‖ ≤ (((k : ℝ) + 2) / 2) / R ^ k := by
    rw [taylorCoeff, norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k f 0‖ ≤
        (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * (((k : ℝ) + 2) / 2) / R ^ k) :=
      mul_le_mul_of_nonneg_left hcauchy (inv_nonneg.mpr hfact_pos.le)
    convert h1 using 1
    field_simp [hfact_pos.ne']
  have ha_sq : ‖taylorCoeff f k‖ ^ 2 ≤ ((((k : ℝ) + 2) / 2) / R ^ k) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ha_le 2
  have hRk2 : (R ^ k) ^ 2 = ((k : ℝ) / ((k : ℝ) + 2)) ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul, hR_sq]
  rw [div_pow, hRk2, div_pow, div_pow] at ha_sq
  have hkk_pos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hk_pos k
  have hk2k_pos : (0 : ℝ) < ((k : ℝ) + 2) ^ k := pow_pos hk2_pos k
  have h4kk_pos : (0 : ℝ) < 4 * (k : ℝ) ^ k := by positivity
  have hrhs_eq : (((k : ℝ) + 2) ^ 2 / 2 ^ 2) / ((k : ℝ) ^ k / ((k : ℝ) + 2) ^ k) =
      ((k : ℝ) + 2) ^ (k + 2) / (4 * (k : ℝ) ^ k) := by
    rw [pow_add]
    field_simp [hkk_pos.ne', hk2k_pos.ne']
    ring
  rw [hrhs_eq] at ha_sq
  have hmul := (le_div_iff₀ h4kk_pos).mp ha_sq
  simpa [Nat.cast_add, Nat.cast_ofNat] using hmul

lemma bloch_coeff_exp_bound {F : ℂ → ℂ} (hF : InBlochClass F) {k : ℕ} (hk : 1 ≤ k) :
    ‖taylorCoeff (deriv F) k‖ ≤ (Real.exp 1 / 2) * ((k : ℝ) + 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsq := bloch_coeff_cauchy_sq hF hk
  have hexp_k : ((k : ℝ) + 2) ^ k ≤ (Real.exp 1) ^ 2 * (k : ℝ) ^ k := by
    have h1 : 1 + 2 / (k : ℝ) ≤ Real.exp (2 / (k : ℝ)) := by
      simpa [add_comm] using Real.add_one_le_exp (2 / (k : ℝ))
    have h2 : (1 + 2 / (k : ℝ)) ^ k ≤ (Real.exp (2 / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ (by positivity) h1 k
    have h3 : (Real.exp (2 / (k : ℝ))) ^ k = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; push_cast; field_simp [hk_pos.ne']
    have h4 : (1 + 2 / (k : ℝ)) ^ k = ((k : ℝ) + 2) ^ k / (k : ℝ) ^ k := by
      rw [← div_pow]; congr 1; field_simp [hk_pos.ne']
    rw [h4, h3] at h2
    exact (div_le_iff₀ (pow_pos hk_pos k)).mp h2
  have hkk_pos : (0 : ℝ) < 4 * (k : ℝ) ^ k := by positivity
  have hsq2 : ‖taylorCoeff (deriv F) k‖ ^ 2 ≤ ((Real.exp 1 / 2) * ((k : ℝ) + 2)) ^ 2 := by
    have hnum : ((k : ℝ) + 2) ^ (k + 2) ≤ ((Real.exp 1 / 2) * ((k : ℝ) + 2)) ^ 2 * (4 * (k : ℝ) ^ k) := by
      rw [pow_add]
      calc ((k : ℝ) + 2) ^ k * ((k : ℝ) + 2) ^ 2
          ≤ ((Real.exp 1) ^ 2 * (k : ℝ) ^ k) * ((k : ℝ) + 2) ^ 2 :=
            mul_le_mul_of_nonneg_right hexp_k (by positivity)
        _ = ((Real.exp 1 / 2) * ((k : ℝ) + 2)) ^ 2 * (4 * (k : ℝ) ^ k) := by ring
    exact le_of_mul_le_mul_right (le_trans hsq hnum) hkk_pos
  have hrhs_nn : 0 ≤ (Real.exp 1 / 2) * ((k : ℝ) + 2) := by positivity
  nlinarith [norm_nonneg (taylorCoeff (deriv F) k), hrhs_nn]

lemma bloch_prim_taylor_sum {F : ℂ → ℂ} (hF : InBlochClass F) {z : ℂ} (hz : z ∈ ball 0 1) :
    HasSum (fun k : ℕ => taylorCoeff (deriv F) k * z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) (F z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hF.1 hz
  have h0 : ((0 : ℕ).factorial : ℂ)⁻¹ • z ^ 0 • iteratedDeriv 0 F 0 = 0 := by
    simp [hF.2.1]
  have hshift := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, sub_zero, h0] at hshift
  convert hshift using 1
  ext k
  have hit : iteratedDeriv (k + 1) F 0 = iteratedDeriv k (deriv F) 0 := by
    rw [iteratedDeriv_succ']
  simp only [taylorCoeff, smul_eq_mul, hit, Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk1, hkf]

lemma bloch_rotate {F : ℂ → ℂ} (hF : InBlochClass F) (τ : ℝ) :
    let u : ℂ := Complex.exp ((τ : ℂ) * I)
    let G : ℂ → ℂ := fun z => starRingEnd ℂ u * F (u * z)
    InBlochClass G ∧
    (∀ R : ℝ, HasSchlichtDisk G R → HasSchlichtDisk F R) ∧
    ∀ k : ℕ, taylorCoeff (deriv G) k = u ^ k * taylorCoeff (deriv F) k := by
  intro u G
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I τ
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
  have hu_mul_conj : starRingEnd ℂ u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
  have hG_deriv : ∀ z ∈ ball 0 1, HasDerivAt G (deriv F (u * z)) z := by
    intro z hz
    have huz : u * z ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul, hu_norm, one_mul]; exact hz
    have h1 := (hF.1.differentiableAt (isOpen_ball.mem_nhds huz)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => u * w) u z := by simpa using (hasDerivAt_id z).const_mul u
    have h3 := (h1.comp z h2).const_mul (starRingEnd ℂ u)
    have hval : starRingEnd ℂ u * (deriv F (u * z) * u) = deriv F (u * z) := by
      calc starRingEnd ℂ u * (deriv F (u * z) * u) = (starRingEnd ℂ u * u) * deriv F (u * z) := by ring
        _ = deriv F (u * z) := by rw [hu_mul_conj, one_mul]
    simpa only [G, Function.comp_def, hval] using h3
  have hG_bloch : InBlochClass G := by
    refine ⟨fun z hz => (hG_deriv z hz).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩
    · simp [G, hF.2.1]
    · rw [(hG_deriv 0 (mem_ball_self zero_lt_one)).deriv]; simp [hF.2.2.1]
    · intro z hz
      rw [(hG_deriv z hz).deriv]
      have huz : u * z ∈ ball 0 1 := by
        rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul, hu_norm, one_mul]; exact hz
      have hb := hF.2.2.2 (u * z) huz
      rwa [norm_mul, hu_norm, one_mul] at hb
  have hG_sch : ∀ R : ℝ, HasSchlichtDisk G R → HasSchlichtDisk F R := by
    rintro R ⟨c, U, hU_open, hU_sub, hG_inj, hball⟩
    refine ⟨u * c, (fun z : ℂ => u * z) '' U,
      (Homeomorph.mulLeft₀ u hu_ne).isOpenMap U hU_open, ?_, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]; exact mem_ball_zero_iff.mp (hU_sub hw)
    · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hFeq
      have hGeq : G w₁ = G w₂ := by simp only [G, hFeq]
      rw [hG_inj hw₁ hw₂ hGeq]
    · intro y hy
      have hy' : starRingEnd ℂ u * y ∈ ball c R := by
        rw [mem_ball_iff_norm] at hy ⊢
        have hdiff : starRingEnd ℂ u * y - c = starRingEnd ℂ u * (y - u * c) := by
          calc starRingEnd ℂ u * y - c = starRingEnd ℂ u * y - (starRingEnd ℂ u * u) * c := by
                rw [hu_mul_conj, one_mul]
            _ = starRingEnd ℂ u * (y - u * c) := by ring
        rw [hdiff, norm_mul, Complex.norm_conj, hu_norm, one_mul]; exact hy
      rcases hball hy' with ⟨w, hw, hGw⟩
      refine ⟨u * w, ⟨w, hw, rfl⟩, ?_⟩
      have hu_conj_mul : u * starRingEnd ℂ u = 1 := by rw [mul_comm, hu_mul_conj]
      have hFu : F (u * w) = u * G w := by
        simp only [G]
        calc F (u * w) = (u * starRingEnd ℂ u) * F (u * w) := by rw [hu_conj_mul, one_mul]
          _ = u * (starRingEnd ℂ u * F (u * w)) := by ring
      rw [hFu, hGw]
      calc u * (starRingEnd ℂ u * y) = (u * starRingEnd ℂ u) * y := by ring
        _ = y := by rw [hu_conj_mul, one_mul]
  have hG_coeff : ∀ k : ℕ, taylorCoeff (deriv G) k = u ^ k * taylorCoeff (deriv F) k := by
    intro k
    have hit_eq : ∀ n : ℕ, iteratedDeriv n (deriv G) 0 = u ^ n * iteratedDeriv n (deriv F) 0 := by
      have hgen : ∀ n : ℕ, ∀ z ∈ ball 0 1,
          iteratedDeriv n (deriv G) z = u ^ n * iteratedDeriv n (deriv F) (u * z) := by
        intro n
        induction n with
        | zero => intro z hz; simp [(hG_deriv z hz).deriv]
        | succ m ih =>
          intro z hz
          have hev_m : iteratedDeriv m (deriv G) =ᶠ[𝓝 z]
              fun w => u ^ m * iteratedDeriv m (deriv F) (u * w) := by
            filter_upwards [isOpen_ball.mem_nhds hz] with w hw
            exact ih w hw
          rw [iteratedDeriv_succ, hev_m.deriv_eq, iteratedDeriv_succ]
          have huz : u * z ∈ ball 0 1 := by
            rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul, hu_norm, one_mul]; exact hz
          have hdiff_m := iteratedDeriv_differentiableOn (deriv_differentiableOn hF) m
          have hd1 := (hdiff_m.differentiableAt (isOpen_ball.mem_nhds huz)).hasDerivAt
          have hd2 : HasDerivAt (fun w : ℂ => u * w) u z := by simpa using (hasDerivAt_id z).const_mul u
          have hd3 : HasDerivAt (fun w : ℂ => u ^ m * iteratedDeriv m (deriv F) (u * w))
              (u ^ m * (deriv (iteratedDeriv m (deriv F)) (u * z) * u)) z := by
            simpa only [Function.comp_def] using (hd1.comp z hd2).const_mul (u ^ m)
          rw [hd3.deriv, pow_succ]; ring
      intro n
      simpa using hgen n 0 (mem_ball_self zero_lt_one)
    simp only [taylorCoeff, hit_eq k]; ring
  exact ⟨hG_bloch, hG_sch, hG_coeff⟩

lemma hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' (starRingEnd ℂ z)) :
    HasDerivAt (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ f') z := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hslope : ∀ w : ℂ, slope (fun ξ => starRingEnd ℂ (f (starRingEnd ℂ ξ))) z w =
      starRingEnd ℂ (slope f (starRingEnd ℂ z) (starRingEnd ℂ w)) := by
    intro w
    simp only [slope_def_field, map_div₀, map_sub, starRingEnd_self_apply]
  have hconj_tend : Tendsto (starRingEnd ℂ) (𝓝[≠] z) (𝓝[≠] (starRingEnd ℂ z)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    intro heq
    have := congrArg (starRingEnd ℂ) heq
    simp only [starRingEnd_self_apply] at this
    exact hw this
  have ht := (Complex.continuous_conj.continuousAt.tendsto.comp (hf.comp hconj_tend))
  refine ht.congr (fun w => (hslope w).symm)

lemma bloch_conjugate {F : ℂ → ℂ} (hF : InBlochClass F) :
    let G : ℂ → ℂ := fun z => starRingEnd ℂ (F (starRingEnd ℂ z))
    InBlochClass G ∧
    (∀ R : ℝ, HasSchlichtDisk G R → HasSchlichtDisk F R) ∧
    ∀ k : ℕ, taylorCoeff (deriv G) k = starRingEnd ℂ (taylorCoeff (deriv F) k) := by
  intro G
  have hG_deriv : ∀ z ∈ ball 0 1, HasDerivAt G (starRingEnd ℂ (deriv F (starRingEnd ℂ z))) z := by
    intro z hz
    have hzc : starRingEnd ℂ z ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hz ⊢; rwa [Complex.norm_conj]
    have h1 := (hF.1.differentiableAt (isOpen_ball.mem_nhds hzc)).hasDerivAt
    exact hasDerivAt_conj_comp_conj h1
  have hG_bloch : InBlochClass G := by
    refine ⟨fun z hz => (hG_deriv z hz).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩
    · simp [G, hF.2.1]
    · rw [(hG_deriv 0 (mem_ball_self zero_lt_one)).deriv]; simp [hF.2.2.1]
    · intro z hz
      rw [(hG_deriv z hz).deriv, Complex.norm_conj]
      have hzc : starRingEnd ℂ z ∈ ball 0 1 := by
        rw [mem_ball_zero_iff] at hz ⊢; rwa [Complex.norm_conj]
      have hb := hF.2.2.2 (starRingEnd ℂ z) hzc
      rwa [Complex.norm_conj] at hb
  have hG_sch : ∀ R : ℝ, HasSchlichtDisk G R → HasSchlichtDisk F R := by
    rintro R ⟨c, U, hU_open, hU_sub, hG_inj, hball⟩
    have hconj_open : IsOpenMap (starRingEnd ℂ) := Complex.conjCLE.toHomeomorph.isOpenMap
    refine ⟨starRingEnd ℂ c, starRingEnd ℂ '' U, hconj_open U hU_open, ?_, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [mem_ball_zero_iff, Complex.norm_conj]; exact mem_ball_zero_iff.mp (hU_sub hw)
    · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hFeq
      have hGeq : G w₁ = G w₂ := by simp only [G, hFeq]
      rw [hG_inj hw₁ hw₂ hGeq]
    · intro y hy
      have hy' : starRingEnd ℂ y ∈ ball c R := by
        rw [mem_ball_iff_norm] at hy ⊢
        have : starRingEnd ℂ y - c = starRingEnd ℂ (y - starRingEnd ℂ c) := by simp
        rw [this, Complex.norm_conj]; exact hy
      rcases hball hy' with ⟨w, hw, hGw⟩
      refine ⟨starRingEnd ℂ w, ⟨w, hw, rfl⟩, ?_⟩
      have := congrArg (starRingEnd ℂ) hGw
      simpa [G] using this
  have hG_coeff : ∀ k : ℕ, taylorCoeff (deriv G) k = starRingEnd ℂ (taylorCoeff (deriv F) k) := by
    have hgen : ∀ n : ℕ, ∀ z ∈ ball 0 1,
        iteratedDeriv n (deriv G) z = starRingEnd ℂ (iteratedDeriv n (deriv F) (starRingEnd ℂ z)) := by
      intro n
      induction n with
      | zero => intro z hz; simp [(hG_deriv z hz).deriv]
      | succ m ih =>
        intro z hz
        have hev_m : iteratedDeriv m (deriv G) =ᶠ[𝓝 z]
            fun w => starRingEnd ℂ (iteratedDeriv m (deriv F) (starRingEnd ℂ w)) := by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw
          exact ih w hw
        rw [iteratedDeriv_succ, hev_m.deriv_eq, iteratedDeriv_succ]
        have hzc : starRingEnd ℂ z ∈ ball 0 1 := by
          rw [mem_ball_zero_iff] at hz ⊢; rwa [Complex.norm_conj]
        have hdiff_m := iteratedDeriv_differentiableOn (deriv_differentiableOn hF) m
        have hd1 := (hdiff_m.differentiableAt (isOpen_ball.mem_nhds hzc)).hasDerivAt
        exact (hasDerivAt_conj_comp_conj hd1).deriv
    intro k
    have hk0 := hgen k 0 (mem_ball_self zero_lt_one)
    simp only [taylorCoeff, hk0, map_zero, map_mul, map_inv₀, map_natCast]
  exact ⟨hG_bloch, hG_sch, hG_coeff⟩

theorem bloch_symmetry_normalize {F : ℂ → ℂ} (hF : InBlochClass F) :
    ∃ G : ℂ → ℂ, InBlochClass G ∧
      (∀ R : ℝ, HasSchlichtDisk G R → HasSchlichtDisk F R) ∧
      (taylorCoeff (deriv G) 2).im = 0 ∧
      -1 ≤ (taylorCoeff (deriv G) 2).re ∧ (taylorCoeff (deriv G) 2).re ≤ 0 ∧
      0 ≤ (taylorCoeff (deriv G) 3).re ∧ 0 ≤ (taylorCoeff (deriv G) 3).im := by
  set a2 := taylorCoeff (deriv F) 2
  set τ1 : ℝ := if a2 = 0 then 0 else (Real.pi - Complex.arg a2) / 2
  set u1 : ℂ := Complex.exp ((τ1 : ℂ) * I)
  set G1 : ℂ → ℂ := fun z => starRingEnd ℂ u1 * F (u1 * z)
  obtain ⟨hG1_B, hG1_S, hG1_c⟩ := bloch_rotate hF τ1
  have hG1_a2_eq : taylorCoeff (deriv G1) 2 = -(‖a2‖ : ℂ) := by
    rw [hG1_c 2]
    by_cases ha : a2 = 0
    · simp [a2, ha]
    · simp only [τ1, ha, ↓reduceIte]
      have h1 : Complex.exp ((((Real.pi - Complex.arg a2) / 2 : ℝ) : ℂ) * I) ^ 2 =
          -Complex.exp ((-(Complex.arg a2) : ℂ) * I) := by
        rw [← Complex.exp_nat_mul]
        have hexp : (2 : ℕ) * ((((Real.pi - Complex.arg a2) / 2 : ℝ) : ℂ) * I) =
            (Real.pi : ℂ) * I + (-(Complex.arg a2) : ℂ) * I := by push_cast; ring
        rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      have h2 : Complex.exp ((-(Complex.arg a2) : ℂ) * I) * a2 = (‖a2‖ : ℂ) := by
        have hp := Complex.norm_mul_exp_arg_mul_I a2
        calc Complex.exp ((-(Complex.arg a2) : ℂ) * I) * a2
            = Complex.exp ((-(Complex.arg a2) : ℂ) * I) *
                ((‖a2‖ : ℂ) * Complex.exp ((Complex.arg a2 : ℂ) * I)) := by
                exact congrArg (Complex.exp ((-(Complex.arg a2) : ℂ) * I) * ·) hp.symm
          _ = (‖a2‖ : ℂ) * (Complex.exp ((-(Complex.arg a2) : ℂ) * I) *
                Complex.exp ((Complex.arg a2 : ℂ) * I)) := by ring
          _ = (‖a2‖ : ℂ) * Complex.exp 0 := by rw [← Complex.exp_add]; simp
          _ = (‖a2‖ : ℂ) := by simp
      change Complex.exp ((((Real.pi - Complex.arg a2) / 2 : ℝ) : ℂ) * I) ^ 2 * a2 = -(‖a2‖ : ℂ)
      rw [h1, neg_mul, h2]
  have hG1_a2_im : (taylorCoeff (deriv G1) 2).im = 0 := by rw [hG1_a2_eq]; simp
  have hG1_a2_le : (taylorCoeff (deriv G1) 2).re ≤ 0 := by rw [hG1_a2_eq]; simp [norm_nonneg]
  set τ2 : ℝ := if 0 ≤ (taylorCoeff (deriv G1) 3).re then 0 else Real.pi
  set u2 : ℂ := Complex.exp ((τ2 : ℂ) * I)
  set G2 : ℂ → ℂ := fun z => starRingEnd ℂ u2 * G1 (u2 * z)
  obtain ⟨hG2_B, hG2_S, hG2_c⟩ := bloch_rotate hG1_B τ2
  have hG2_a2 : taylorCoeff (deriv G2) 2 = taylorCoeff (deriv G1) 2 := by
    rw [hG2_c 2]
    by_cases h : 0 ≤ (taylorCoeff (deriv G1) 3).re
    · simp only [τ2, h, ↓reduceIte, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_pow, one_mul]
      rfl
    · simp only [τ2, h, ↓reduceIte, Complex.exp_pi_mul_I, even_two, Even.neg_pow, one_pow, one_mul]
      rfl
  have hG2_u3 : 0 ≤ (taylorCoeff (deriv G2) 3).re := by
    rw [hG2_c 3]
    by_cases h : 0 ≤ (taylorCoeff (deriv G1) 3).re
    · simp only [τ2, h, ↓reduceIte, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_pow, one_mul]
      exact h
    · simp only [τ2, h, ↓reduceIte, Complex.exp_pi_mul_I]
      have : ((-1 : ℂ) ^ 3 * taylorCoeff (deriv G1) 3).re = -(taylorCoeff (deriv G1) 3).re := by
        norm_num
      change 0 ≤ ((-1 : ℂ) ^ 3 * taylorCoeff (deriv G1) 3).re
      rw [this]; linarith
  by_cases hv : 0 ≤ (taylorCoeff (deriv G2) 3).im
  · refine ⟨G2, hG2_B, fun R h => hG1_S R (hG2_S R h), ?_, ?_, ?_, hG2_u3, hv⟩
    · rw [hG2_a2]; exact hG1_a2_im
    · have hn := bloch_coeff_two_norm_le_one hG2_B
      linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm _) hn)).1]
    · rw [hG2_a2]; exact hG1_a2_le
  · set G3 : ℂ → ℂ := fun z => starRingEnd ℂ (G2 (starRingEnd ℂ z))
    obtain ⟨hG3_B, hG3_S, hG3_c⟩ := bloch_conjugate hG2_B
    refine ⟨G3, hG3_B, fun R h => hG1_S R (hG2_S R (hG3_S R h)), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hG3_c 2, Complex.conj_im, hG2_a2, hG1_a2_im, neg_zero]
    · have hn := bloch_coeff_two_norm_le_one hG3_B
      linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm _) hn)).1]
    · rw [hG3_c 2, Complex.conj_re, hG2_a2]; exact hG1_a2_le
    · rw [hG3_c 3, Complex.conj_re]; exact hG2_u3
    · rw [hG3_c 3, Complex.conj_im]; linarith


private lemma bonk_aux_g_props {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball 0 1)) (hf0 : f 0 = 1) (hf'0 : deriv f 0 = 0)
    (hf_bnd : ∀ ζ ∈ ball 0 1, (1 - ‖ζ‖ ^ 2) * ‖f ζ‖ ≤ 1)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    let zmap : ℂ → ℂ := fun w => ((Real.sqrt 3 / 4 : ℝ) : ℂ) * (1 - w)
    let g : ℂ → ℂ := fun w => ((3 + w) / 4) ^ 2 * f ((ρ : ℂ) * zmap w)
    DifferentiableOn ℂ g (ball 0 (11 / 10)) ∧
    g 1 = 1 ∧
    deriv g 1 = 1 / 2 ∧
    (∀ w ∈ sphere (0 : ℂ) 1, w ≠ 1 → ‖g w‖ < 1) ∧
    (∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ < 1) := by
  intro zmap g
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hzmap_in : ∀ w ∈ ball (0 : ℂ) (11 / 10), zmap w ∈ ball 0 1 := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    simp only [zmap, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 4)]
    have h1w : ‖1 - w‖ ≤ 1 + ‖w‖ := by simpa using norm_sub_le (1 : ℂ) w
    have hs3_lt : Real.sqrt 3 < 18 / 10 := by nlinarith [hs3_sq, hs3_pos]
    nlinarith
  have hg_diff : DifferentiableOn ℂ g (ball 0 (11 / 10)) := by
    intro w hw
    have hzw : (ρ : ℂ) * zmap w ∈ ball 0 1 := by
      have hz1 : ‖zmap w‖ < 1 := mem_ball_zero_iff.mp (hzmap_in w hw)
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
      nlinarith [hρ.2, norm_nonneg (zmap w)]
    have hfd := hf_diff.differentiableAt (isOpen_ball.mem_nhds hzw)
    have hzmd : DifferentiableAt ℂ (fun ξ : ℂ => (ρ : ℂ) * zmap ξ) w := by
      simp only [zmap]
      exact ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_mul _ |>.const_mul _
    have hpre : DifferentiableAt ℂ (fun ξ : ℂ => ((3 + ξ) / 4) ^ 2) w :=
      (((differentiableAt_const (3 : ℂ)).add differentiableAt_id).div_const 4).pow 2
    exact (hpre.mul (hfd.comp w hzmd)).differentiableWithinAt
  have hcirc_id : ∀ w : ℂ, ‖w‖ = 1 → ‖(3 + w) / 4‖ ^ 2 = 1 - ‖zmap w‖ ^ 2 := by
    intro w hw
    have hwsq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hw
      rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
    have hsq : ∀ ζ : ℂ, ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := fun ζ => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hL : ‖(3 + w) / 4‖ ^ 2 = (5 + 3 * w.re) / 8 := by
      rw [norm_div, div_pow, hsq (3 + w)]
      have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
      rw [h4]; simp only [Complex.add_re, Complex.add_im]
      norm_num; linarith
    have hR : 1 - ‖zmap w‖ ^ 2 = (5 + 3 * w.re) / 8 := by
      simp only [zmap, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 4), mul_pow, div_pow, hs3_sq]
      rw [hsq (1 - w)]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      linarith
    rw [hL, hR]
  have hg_sphere_lt : ∀ w ∈ sphere (0 : ℂ) 1, w ≠ 1 → ‖g w‖ < 1 := by
    intro w hw hw1
    have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hz_ne : zmap w ≠ 0 := by
      simp only [zmap]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (sub_ne_zero.mpr hw1.symm)
    have hz_pos : 0 < ‖zmap w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
    have hz1 : ‖zmap w‖ < 1 := mem_ball_zero_iff.mp (hzmap_in w (by
      rw [mem_ball_zero_iff, hwn]; norm_num))
    have hzw_in : (ρ : ℂ) * zmap w ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
      nlinarith [hρ.2, norm_nonneg (zmap w)]
    have hb := hf_bnd ((ρ : ℂ) * zmap w) hzw_in
    have hρz : ‖(ρ : ℂ) * zmap w‖ ^ 2 = ρ ^ 2 * ‖zmap w‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le, mul_pow]
    rw [hρz] at hb
    have hstrict : 1 - ‖zmap w‖ ^ 2 < 1 - ρ ^ 2 * ‖zmap w‖ ^ 2 := by
      have hρ2 : ρ ^ 2 < 1 := by nlinarith [hρ.1, hρ.2]
      nlinarith
    have hgw : ‖g w‖ = (1 - ‖zmap w‖ ^ 2) * ‖f ((ρ : ℂ) * zmap w)‖ := by
      simp only [g, norm_mul, norm_pow, hcirc_id w hwn]
    rw [hgw]
    by_cases hf0' : ‖f ((ρ : ℂ) * zmap w)‖ = 0
    · simp [hf0']
    · have hfpos : 0 < ‖f ((ρ : ℂ) * zmap w)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0')
      calc (1 - ‖zmap w‖ ^ 2) * ‖f ((ρ : ℂ) * zmap w)‖
          < (1 - ρ ^ 2 * ‖zmap w‖ ^ 2) * ‖f ((ρ : ℂ) * zmap w)‖ :=
            mul_lt_mul_of_pos_right hstrict hfpos
        _ ≤ 1 := hb
  have hg1 : g 1 = 1 := by simp [g, zmap, hf0]; norm_num
  have hg_sphere_le : ∀ w ∈ sphere (0 : ℂ) 1, ‖g w‖ ≤ 1 := by
    intro w hw
    by_cases hw1 : w = 1
    · simp [hw1, hg1]
    · exact (hg_sphere_lt w hw hw1).le
  have hg_dc : DiffContOnCl ℂ g (ball 0 1) := by
    refine ⟨hg_diff.mono (ball_subset_ball (by norm_num)), ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact hg_diff.continuousOn.mono (closedBall_subset_ball (by norm_num))
  have hg_ball_le : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ 1 := fun w hw =>
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg_dc
      (fun ξ hξ => hg_sphere_le ξ (frontier_ball_subset_sphere hξ)) (subset_closure hw)
  have hg_ball_lt : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ < 1 := by
    intro w hw
    rcases lt_or_eq_of_le (hg_ball_le w hw) with hlt | heq
    · exact hlt
    · exfalso
      have hmax : IsMaxOn (norm ∘ g) (ball (0 : ℂ) 1) w := fun ξ hξ => by
        simpa [heq] using hg_ball_le ξ hξ
      have hconst := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg_dc hw hmax
      have hm1 : (-1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
        rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]; simp
      have hgm1 : ‖g (-1)‖ = 1 := by simpa [heq] using hconst hm1
      have hlt1 : ‖g (-1)‖ < 1 := hg_sphere_lt (-1) (by simp) (by norm_num)
      linarith
  have hg'_1 : deriv g 1 = 1 / 2 := by
    have hpre : HasDerivAt (fun w : ℂ => ((3 + w) / 4) ^ 2) (1 / 2) 1 := by
      have h1 : HasDerivAt (fun w : ℂ => (3 + w) / 4) (1 / 4) 1 := by
        simpa using ((hasDerivAt_id (1 : ℂ)).const_add (3 : ℂ)).div_const 4
      have h2 := h1.fun_pow 2
      convert h2 using 1; norm_num
    have hfd0 : HasDerivAt f 0 ((ρ : ℂ) * zmap 1) := by
      have h0 : (ρ : ℂ) * zmap 1 = 0 := by simp [zmap]
      rw [h0]
      have := (hf_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
      rwa [hf'0] at this
    have hzm1 : HasDerivAt (fun w : ℂ => (ρ : ℂ) * zmap w)
        (-((ρ : ℂ) * ((Real.sqrt 3 / 4 : ℝ) : ℂ))) 1 := by
      have h1 : HasDerivAt (fun w : ℂ => (1 : ℂ) - w) (-1) 1 := by
        simpa using (hasDerivAt_id (1 : ℂ)).const_sub (1 : ℂ)
      simpa [zmap] using (h1.const_mul ((Real.sqrt 3 / 4 : ℝ) : ℂ)).const_mul (ρ : ℂ)
    have hfc : HasDerivAt (fun w : ℂ => f ((ρ : ℂ) * zmap w)) 0 1 := by
      simpa [Function.comp_def] using hfd0.comp 1 hzm1
    have hprod := hpre.fun_mul hfc
    have hg_val : f ((ρ : ℂ) * zmap 1) = 1 := by simp [zmap, hf0]
    simpa [g, hg_val] using hprod.deriv
  exact ⟨hg_diff, hg1, hg'_1, hg_sphere_lt, hg_ball_lt⟩

private lemma bonk_cayley_re_nonneg {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball 0 (11 / 10))) (hg1 : g 1 = 1) (hg'_1 : deriv g 1 = 1 / 2)
    (hg_sphere_lt : ∀ w ∈ sphere (0 : ℂ) 1, w ≠ 1 → ‖g w‖ < 1)
    (hg_ball_lt : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ < 1)
    {w0 : ℂ} (hw0 : w0 ∈ ball (0 : ℂ) 1) :
    0 ≤ ((1 + g w0) / (1 - g w0) - 2 * (1 + w0) / (1 - w0)).re := by
  set h : ℂ → ℂ := dslope g 1
  have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) (11 / 10) := by rw [mem_ball_zero_iff]; norm_num
  have hh_diff : DifferentiableOn ℂ h (ball 0 (11 / 10)) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h1_mem)).mpr hg_diff
  have hh1 : h 1 = 1 / 2 := by simp [h, dslope_same, hg'_1]
  have hh_ne : ∀ w ∈ closedBall (0 : ℂ) 1, h w ≠ 0 := by
    intro w hw
    by_cases hw1 : w = 1
    · rw [hw1, hh1]; norm_num
    · simp only [h, dslope_of_ne _ hw1, slope_def_field, hg1]
      have hgw_lt : ‖g w‖ < 1 := by
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hw) with hlt | heq
        · exact hg_ball_lt w (mem_ball_zero_iff.mpr hlt)
        · exact hg_sphere_lt w (mem_sphere_zero_iff_norm.mpr heq) hw1
      have hnum_ne : g w - 1 ≠ 0 := by
        intro he; rw [sub_eq_zero.mp he, norm_one] at hgw_lt; linarith
      exact div_ne_zero hnum_ne (sub_ne_zero.mpr hw1)
  set dh : ℂ → ℂ := dslope h 1
  have hdh_diff : DifferentiableOn ℂ dh (ball 0 (11 / 10)) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h1_mem)).mpr hh_diff
  set u_fn : ℂ → ℂ := fun w => 4 * dh w / h w + 1
  have hu_diff_cl : DifferentiableOn ℂ u_fn (closedBall 0 1) := fun w hw => by
    have hwb : w ∈ ball (0 : ℂ) (11 / 10) := closedBall_subset_ball (by norm_num) hw
    have h1 := (hdh_diff.differentiableAt (isOpen_ball.mem_nhds hwb)).const_mul 4
    have h2 := hh_diff.differentiableAt (isOpen_ball.mem_nhds hwb)
    exact ((h1.div h2 (hh_ne w hw)).add_const 1).differentiableWithinAt
  have hu_eq : ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ 1 →
      u_fn w = (1 + g w) / (1 - g w) - 2 * (1 + w) / (1 - w) := by
    intro w hw hw1
    have h1w_ne : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
    have hhw : h w ≠ 0 := hh_ne w hw
    have hg_id : g w = 1 + (w - 1) * h w := by
      have := sub_smul_dslope g 1 w
      simp only [smul_eq_mul, hg1] at this
      linear_combination -this
    have hh_id : h w = 1 / 2 + (w - 1) * dh w := by
      have := sub_smul_dslope h 1 w
      simp only [smul_eq_mul, hh1] at this
      linear_combination -this
    have h1g : 1 - g w = (1 - w) * h w := by linear_combination -hg_id
    have hpg : 1 + g w = 2 + (w - 1) * h w := by linear_combination hg_id
    have hdh_val : 2 * (1 - w) * dh w = 1 - 2 * h w := by linear_combination 2 * hh_id
    simp only [u_fn]
    rw [h1g, hpg]
    field_simp [hhw, h1w_ne]
    linear_combination 2 * hdh_val
  have hu_re_sphere_gt : ∀ w ∈ sphere (0 : ℂ) 1, w ≠ 1 → 0 ≤ (u_fn w).re := by
    intro w hw hw1
    rw [hu_eq w (sphere_subset_closedBall hw) hw1, Complex.sub_re]
    have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have h1w_ne : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
    have hre_cayley : ∀ ζ : ℂ, 1 - ζ ≠ 0 →
        ((1 + ζ) / (1 - ζ)).re = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 := by
      intro ζ _hζ
      rw [Complex.div_re, Complex.normSq_eq_norm_sq]
      have hsq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      rw [hsq]; ring
    have hw_re0 : (2 * (1 + w) / (1 - w)).re = 0 := by
      rw [show 2 * (1 + w) / (1 - w) = ((2 : ℝ) : ℂ) * ((1 + w) / (1 - w)) by push_cast; ring,
        Complex.re_ofReal_mul, hre_cayley w h1w_ne, hwn]; ring
    have hgw_lt : ‖g w‖ < 1 := hg_sphere_lt w hw hw1
    have h1g_ne : 1 - g w ≠ 0 := by
      intro he
      have hge1 : g w = 1 := (sub_eq_zero.mp he).symm
      rw [hge1, norm_one] at hgw_lt; linarith
    rw [hw_re0, sub_zero, hre_cayley (g w) h1g_ne]
    exact div_nonneg (by nlinarith [norm_nonneg (g w)]) (sq_nonneg _)
  have hu_re_sphere : ∀ w ∈ sphere (0 : ℂ) 1, 0 ≤ (u_fn w).re := by
    intro w hw
    by_cases hw1 : w = 1
    · subst hw1
      have htend_e : Tendsto (fun n : ℕ => Complex.exp (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I))
          atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
          have hr : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul_const I
        simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp h0
      have h1_cl : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff]; simp
      have hc_u : ContinuousWithinAt (fun ξ => (u_fn ξ).re) (closedBall 0 1) 1 :=
        Complex.continuous_re.continuousAt.comp_continuousWithinAt (hu_diff_cl.continuousOn 1 h1_cl)
      have htend_re : Tendsto (fun n : ℕ => (u_fn (Complex.exp (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I))).re)
          atTop (𝓝 (u_fn 1).re) := by
        refine hc_u.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_e ?_)
        exact Eventually.of_forall fun n => by
          rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
      refine ge_of_tendsto htend_re (Eventually.of_forall fun n => ?_)
      refine hu_re_sphere_gt _ ?_ ?_
      · rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
      · intro heq
        have hcos : Real.cos (1 / ((n : ℝ) + 1)) = 1 := by
          have hre := congrArg Complex.re heq
          rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
          exact hre
        have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        have hlt : (1 : ℝ) / ((n : ℝ) + 1) < Real.pi := by
          have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith [Real.two_le_pi]
        have hlt1 : Real.cos (1 / ((n : ℝ) + 1)) < 1 := by
          have := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
            ⟨hpos.le, hlt.le⟩ hpos
          simpa using this
        linarith
    · exact hu_re_sphere_gt w hw hw1
  have hexp_dc : DiffContOnCl ℂ (fun w => Complex.exp (-u_fn w)) (ball 0 1) := by
    refine ⟨fun w hw => ?_, ?_⟩
    · have hmem : closedBall (0 : ℂ) 1 ∈ 𝓝 w :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall
      exact ((hu_diff_cl.differentiableAt hmem).neg.cexp).differentiableWithinAt
    · rw [closure_ball (0 : ℂ) one_ne_zero]
      exact Complex.continuous_exp.comp_continuousOn hu_diff_cl.continuousOn.neg
  have hu0 : 0 ≤ (u_fn w0).re := by
    have hle1 : ‖Complex.exp (-u_fn w0)‖ ≤ 1 :=
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hexp_dc
        (fun ξ hξ => by
          rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
          linarith [hu_re_sphere ξ (frontier_ball_subset_sphere hξ)]) (subset_closure hw0)
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff] at hle1
    linarith
  have hw0_ne1 : w0 ≠ 1 := by
    intro h; rw [h, mem_ball_zero_iff, norm_one] at hw0; linarith
  rwa [hu_eq w0 (ball_subset_closedBall hw0) hw0_ne1] at hu0

private lemma bonk_cayley_real_lower {g_val : ℂ} {w0 : ℝ}
    (hg_lt : ‖g_val‖ < 1) (hw0_gt : -1 < w0) (hw0_lt : w0 < 1)
    (hu0 : 0 ≤ ((1 + g_val) / (1 - g_val) - 2 * (1 + (w0 : ℂ)) / (1 - (w0 : ℂ))).re) :
    (1 + 3 * w0) / (3 + w0) ≤ g_val.re := by
  have h1gw_ne : 1 - g_val ≠ 0 := by
    intro he
    have hge1 : g_val = 1 := (sub_eq_zero.mp he).symm
    rw [hge1, norm_one] at hg_lt; linarith
  have hM_pos : 0 < 2 * (1 + w0) / (1 - w0) := div_pos (by linarith) (by linarith)
  set M : ℝ := 2 * (1 + w0) / (1 - w0)
  have hre_cayley_g : ((1 + g_val) / (1 - g_val)).re =
      (1 - ‖g_val‖ ^ 2) / ‖1 - g_val‖ ^ 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq]
    have hsq : ‖g_val‖ ^ 2 = g_val.re ^ 2 + g_val.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    rw [hsq]; ring
  have hre_w0 : (2 * (1 + (w0 : ℂ)) / (1 - (w0 : ℂ))).re = M := by
    have : (2 * (1 + (w0 : ℂ)) / (1 - (w0 : ℂ))) = (M : ℂ) := by
      simp only [M]; push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [Complex.sub_re, hre_cayley_g, hre_w0] at hu0
  have hden_pos : 0 < ‖1 - g_val‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1gw_ne)
  have hM_ineq : M * ‖1 - g_val‖ ^ 2 ≤ 1 - ‖g_val‖ ^ 2 :=
    (le_div_iff₀ hden_pos).mp (by linarith)
  have hnorm_expand : ‖1 - g_val‖ ^ 2 = (1 - g_val.re) ^ 2 + g_val.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hnorm_g : ‖g_val‖ ^ 2 = g_val.re ^ 2 + g_val.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hnorm_expand, hnorm_g] at hM_ineq
  have hx_ge : (M - 1) / (M + 1) ≤ g_val.re := by
    set x := g_val.re
    have hy2 : 0 ≤ (M + 1) * g_val.im ^ 2 := by positivity
    have hquad : (M + 1) * x ^ 2 - 2 * M * x + (M - 1) ≤ 0 := by nlinarith
    have hfac : ((M + 1) * x - (M - 1)) * (x - 1) ≤ 0 := by linarith
    have hx_lt1 : x < 1 := lt_of_le_of_lt (Complex.re_le_norm _) hg_lt
    have hge0 : 0 ≤ (M + 1) * x - (M - 1) := by nlinarith
    exact (div_le_iff₀ (by linarith : 0 < M + 1)).mpr (by linarith)
  have hstep1 : (M - 1) / (M + 1) = (1 + 3 * w0) / (3 + w0) := by
    have h1w : 1 - w0 ≠ 0 := by linarith
    have hdenM : 2 * (1 + w0) / (1 - w0) + 1 ≠ 0 := by linarith
    have h3w : 3 + w0 ≠ 0 := by linarith
    simp only [M]
    rw [div_eq_div_iff hdenM h3w]
    field_simp [h1w]; ring
  rwa [hstep1] at hx_ge

theorem bonk_re_deriv_pos {F : ℂ → ℂ} (hF : InBlochClass F)
    {z : ℂ} (hz : z ∈ ball 0 (1 / Real.sqrt 3)) :
    0 < (deriv F z).re := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  by_cases hz0 : z = 0
  · simp [hz0, hF.2.2.1]
  set t : ℝ := ‖z‖
  have ht_pos : 0 < t := norm_pos_iff.mpr hz0
  have ht_lt : t < 1 / Real.sqrt 3 := mem_ball_zero_iff.mp hz
  set u : ℂ := z / (t : ℂ)
  have hu_norm : ‖u‖ = 1 := by simp [u, t, norm_ne_zero_iff.mpr hz0]
  have huz : u * (t : ℂ) = z := by
    simp only [u]; field_simp [Complex.ofReal_ne_zero.mpr ht_pos.ne']
  set f : ℂ → ℂ := fun ζ => deriv F (u * ζ)
  have hf_diff : DifferentiableOn ℂ f (ball 0 1) := by
    intro ζ hζ
    have h1 : u * ζ ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hζ ⊢; rw [norm_mul, hu_norm, one_mul]; exact hζ
    have hd := (deriv_differentiableOn hF).differentiableAt (isOpen_ball.mem_nhds h1)
    exact (hd.comp ζ (differentiableAt_id.const_mul u)).differentiableWithinAt
  have hf0 : f 0 = 1 := by simp [f, hF.2.2.1]
  have hf'0 : deriv f 0 = 0 := by
    have hd : HasDerivAt (deriv F) (deriv (deriv F) 0) (u * 0) := by
      simpa using (deriv_differentiableOn hF).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) |>.hasDerivAt
    have hc := hd.comp (0 : ℂ) (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul u)
    simpa [f, Function.comp_def, bloch_deriv_deriv_zero hF] using hc.deriv
  have hf_bnd : ∀ ζ ∈ ball 0 1, (1 - ‖ζ‖ ^ 2) * ‖f ζ‖ ≤ 1 := by
    intro ζ hζ
    have h1 : u * ζ ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hζ ⊢; rw [norm_mul, hu_norm, one_mul]; exact hζ
    have hb := hF.2.2.2 (u * ζ) h1
    rwa [norm_mul, hu_norm, one_mul] at hb
  suffices hge : (1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) ^ 3 ≤ (f (t : ℂ)).re by
    have hnum : 0 < 1 - Real.sqrt 3 * t := by
      have : Real.sqrt 3 * t < 1 := by
        calc Real.sqrt 3 * t < Real.sqrt 3 * (1 / Real.sqrt 3) := by gcongr
          _ = 1 := mul_one_div_cancel hs3_pos.ne'
      linarith
    have hden : 0 < 1 - t / Real.sqrt 3 := by
      have h1 : t / Real.sqrt 3 < 1 / 3 := by
        calc t / Real.sqrt 3 < (1 / Real.sqrt 3) / Real.sqrt 3 := by gcongr
          _ = 1 / 3 := by field_simp [hs3_pos.ne']; linarith [hs3_sq]
      linarith
    have hpos : 0 < (1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) ^ 3 := div_pos hnum (pow_pos hden 3)
    have hfz : f (t : ℂ) = deriv F z := by simp [f, huz]
    rw [hfz] at hge
    exact lt_of_lt_of_le hpos hge
  have hρ_bound : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      (1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) ^ 3 ≤ (f ((ρ : ℂ) * (t : ℂ))).re := by
    intro ρ hρ
    set zmap : ℂ → ℂ := fun w => ((Real.sqrt 3 / 4 : ℝ) : ℂ) * (1 - w)
    set g : ℂ → ℂ := fun w => ((3 + w) / 4) ^ 2 * f ((ρ : ℂ) * zmap w)
    obtain ⟨hg_diff, hg1, hg'_1, hg_sphere_lt, hg_ball_lt⟩ := bonk_aux_g_props hf_diff hf0 hf'0 hf_bnd hρ
    set w0 : ℝ := 1 - 4 * t / Real.sqrt 3
    have hw0_lt1 : w0 < 1 := by
      have : 0 < 4 * t / Real.sqrt 3 := by positivity
      linarith
    have hw0_gt_m1 : -1 < w0 := by
      have h1 : 4 * t / Real.sqrt 3 < 4 / 3 := by
        calc 4 * t / Real.sqrt 3 < 4 * (1 / Real.sqrt 3) / Real.sqrt 3 := by gcongr
          _ = 4 / 3 := by field_simp [hs3_pos.ne']; linarith [hs3_sq]
      linarith
    have hw0_ball : (w0 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨hw0_gt_m1, hw0_lt1⟩
    have hu0 := bonk_cayley_re_nonneg hg_diff hg1 hg'_1 hg_sphere_lt hg_ball_lt hw0_ball
    have hx_ge := bonk_cayley_real_lower (hg_ball_lt (w0 : ℂ) hw0_ball) hw0_gt_m1 hw0_lt1 hu0
    have h1mt_pos : 0 < 1 - t / Real.sqrt 3 := by
      have : t / Real.sqrt 3 < 1 := by
        calc t / Real.sqrt 3 < (1 / Real.sqrt 3) / Real.sqrt 3 := by gcongr
          _ = 1 / 3 := by field_simp [hs3_pos.ne']; linarith [hs3_sq]
          _ < 1 := by norm_num
      linarith
    have hM_simp : (1 + 3 * w0) / (3 + w0) = (1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) := by
      have h3w0 : 3 + w0 = 4 * (1 - t / Real.sqrt 3) := by simp only [w0]; ring
      have h13w0 : 1 + 3 * w0 = 4 * (1 - Real.sqrt 3 * t) := by
        simp only [w0]
        field_simp [hs3_pos.ne']
        nlinarith [hs3_sq]
      rw [h3w0, h13w0]
      field_simp [h1mt_pos.ne']
    have hzmap_w0 : zmap (w0 : ℂ) = (t : ℂ) := by
      simp only [zmap, w0]
      push_cast
      have hs3c : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3_pos.ne'
      field_simp [hs3c]; ring
    have hpre_w0 : ((3 + (w0 : ℂ)) / 4) = ((1 - t / Real.sqrt 3 : ℝ) : ℂ) := by
      simp only [w0]; push_cast; ring
    have hgw0_re : (g (w0 : ℂ)).re = (1 - t / Real.sqrt 3) ^ 2 * (f ((ρ : ℂ) * (t : ℂ))).re := by
      simp only [g, hzmap_w0, hpre_w0]
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rw [hM_simp, hgw0_re] at hx_ge
    have hden_pos2 : 0 < (1 - t / Real.sqrt 3) ^ 2 := sq_pos_of_pos h1mt_pos
    calc (1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) ^ 3
        = ((1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3)) / (1 - t / Real.sqrt 3) ^ 2 := by
          field_simp [h1mt_pos.ne']
      _ ≤ (f ((ρ : ℂ) * (t : ℂ))).re := (div_le_iff₀ hden_pos2).mpr (by linarith)
  have ht_in : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have : 1 / Real.sqrt 3 < 1 := by
      rw [div_lt_one hs3_pos]; nlinarith [hs3_sq, hs3_pos]
    exact lt_trans ht_lt this
  have hf_cont : ContinuousAt (fun ρ : ℝ => (f ((ρ : ℂ) * (t : ℂ))).re) 1 := by
    have h1 : ContinuousAt f (((1 : ℝ) : ℂ) * (t : ℂ)) := by
      simpa using (hf_diff.differentiableAt (isOpen_ball.mem_nhds ht_in)).continuousAt
    have h2 : ContinuousAt (fun ρ : ℝ => (ρ : ℂ) * (t : ℂ)) 1 :=
      (Complex.continuous_ofReal.mul continuous_const).continuousAt
    exact Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (g := f) (f := fun ρ : ℝ => (ρ : ℂ) * (t : ℂ)) h1 h2)
  have htend : Tendsto (fun ρ : ℝ => (f ((ρ : ℂ) * (t : ℂ))).re) (𝓝[<] (1 : ℝ)) (𝓝 (f (t : ℂ)).re) := by
    have := hf_cont.continuousWithinAt (s := Iio (1 : ℝ))
    simpa [ContinuousWithinAt] using this
  exact ge_of_tendsto htend (by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    exact hρ_bound ρ hρ)


theorem noshiro_warschawski_injOn {F : ℂ → ℂ} (hF : InBlochClass F) :
    InjOn F (ball 0 (1 / Real.sqrt 3)) := by
  intro z₁ hz₁ z₂ hz₂ hEq
  by_contra hne
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr0_lt1 : 1 / Real.sqrt 3 < 1 := by
    rw [div_lt_one hs3_pos]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  set d : ℂ := z₂ - z₁
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  set γ : ℝ → ℂ := fun s => z₁ + (s : ℂ) * d
  have hγ_in : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ ball 0 (1 / Real.sqrt 3) := by
    intro s hs
    have hconv := convex_ball (0 : ℂ) (1 / Real.sqrt 3)
    have hcomb : γ s = (1 - s) • z₁ + s • z₂ := by
      simp only [γ, d, Complex.real_smul]; push_cast; ring
    rw [hcomb]
    exact hconv hz₁ hz₂ (sub_nonneg.mpr hs.2) hs.1 (by ring)
  set ψ : ℝ → ℝ := fun s => ((F (γ s) - F z₁) / d).re
  have hψ_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (deriv F (γ s)).re s := by
    intro s hs
    have hγb : γ s ∈ ball 0 1 := ball_subset_ball hr0_lt1.le (hγ_in s hs)
    have hF1 := (hF.1.differentiableAt (isOpen_ball.mem_nhds hγb)).hasDerivAt
    have hγ_c : HasDerivAt (fun w : ℂ => z₁ + w * d) d (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const d).const_add z₁
    have hcomp_c : HasDerivAt (fun w : ℂ => (F (z₁ + w * d) - F z₁) / d) (deriv F (γ s)) (s : ℂ) := by
      have h1 := ((hF1.comp (s : ℂ) hγ_c).sub_const (F z₁)).div_const d
      have hval : deriv F (γ s) * d / d = deriv F (γ s) := mul_div_cancel_right₀ _ hd_ne
      simpa only [Function.comp_def, hval] using h1
    have hcomp_r := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hcomp_c.comp_ofReal
    simpa only [ψ, γ, Function.comp_def, Complex.reCLM_apply] using hcomp_r
  have hmono : StrictMonoOn ψ (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    · exact fun s hs => (hψ_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hψ_deriv s (Ioo_subset_Icc_self hs)).deriv]
      exact bonk_re_deriv_pos hF (hγ_in s (Ioo_subset_Icc_self hs))
  have hlt : ψ 0 < ψ 1 := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  have hψ0 : ψ 0 = 0 := by simp [ψ, γ]
  have hψ1 : ψ 1 = 0 := by simp [ψ, γ, d, hEq]
  linarith


lemma ball_subset_image_ball_of_sphere_bound {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1))
    {r₀ : ℝ} (_hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1)
    (hF_nc : ¬ (∃ w : ℂ, ∀ z ∈ ball 0 r₀, F z = w))
    {p : ℂ} (hp : p ∈ F '' ball 0 r₀)
    {R : ℝ} (hR_pos : 0 < R)
    (hbd : ∀ z ∈ sphere (0 : ℂ) r₀, R ≤ ‖F z - p‖) :
    ball p R ⊆ F '' ball 0 r₀ := by
  have hF_an : AnalyticOnNhd ℂ F (ball 0 r₀) :=
    (hF.mono (ball_subset_ball hr₀_lt.le)).analyticOnNhd isOpen_ball
  have hIm_open : IsOpen (F '' ball 0 r₀) :=
    (hF_an.is_constant_or_isOpen (convex_ball 0 r₀).isPreconnected).resolve_left hF_nc
      (ball 0 r₀) subset_rfl isOpen_ball
  have hcl_sub : closedBall (0 : ℂ) r₀ ⊆ ball 0 1 := fun z hz =>
    mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hr₀_lt)
  have hIm_cl_closed : IsClosed (F '' closedBall 0 r₀) :=
    ((isCompact_closedBall (0 : ℂ) r₀).image_of_continuousOn
      (hF.continuousOn.mono hcl_sub)).isClosed
  have hclos_sub : closure (F '' ball 0 r₀) ⊆ F '' closedBall 0 r₀ :=
    closure_minimal (image_mono ball_subset_closedBall) hIm_cl_closed
  have hdisj : Disjoint (ball p R) (F '' sphere 0 r₀) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨z, hz, rfl⟩
    rw [mem_ball_iff_norm] at hy
    linarith [hbd z hz]
  have hcompl_eq : ball p R \ (F '' ball 0 r₀) = ball p R \ closure (F '' ball 0 r₀) := by
    ext y
    constructor
    · rintro ⟨hy, hnot⟩
      refine ⟨hy, fun hcl => ?_⟩
      rcases hclos_sub hcl with ⟨z, hz_cl, rfl⟩
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz_cl) with hlt | heq
      · exact hnot ⟨z, mem_ball_zero_iff.mpr hlt, rfl⟩
      · exact Set.disjoint_left.mp hdisj hy ⟨z, mem_sphere_zero_iff_norm.mpr heq, rfl⟩
    · rintro ⟨hy, hnot⟩
      exact ⟨hy, fun hmem => hnot (subset_closure hmem)⟩
  have hconn : IsPreconnected (ball p R) := (convex_ball p R).isPreconnected
  have hU1_open : IsOpen (F '' ball 0 r₀) := hIm_open
  have hU2_open : IsOpen (closure (F '' ball 0 r₀))ᶜ := isClosed_closure.isOpen_compl
  have hcov : ball p R ⊆ (F '' ball 0 r₀) ∪ (closure (F '' ball 0 r₀))ᶜ := by
    intro y hy
    by_cases hm : y ∈ F '' ball 0 r₀
    · exact Or.inl hm
    · right
      have hy_diff : y ∈ ball p R \ closure (F '' ball 0 r₀) := by
        rw [← hcompl_eq]; exact ⟨hy, hm⟩
      exact hy_diff.2
  have hdisj_U : ball p R ∩ ((F '' ball 0 r₀) ∩ (closure (F '' ball 0 r₀))ᶜ) = ∅ := by
    ext y; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ hm hnc; exact hnc (subset_closure hm)
  have hnonempty1 : (ball p R ∩ (F '' ball 0 r₀)).Nonempty :=
    ⟨p, mem_ball_self hR_pos, hp⟩
  by_contra hnsub
  rw [not_subset] at hnsub
  rcases hnsub with ⟨q, hq_ball, hq_not⟩
  have hq_u2 : q ∈ (closure (F '' ball 0 r₀))ᶜ := by
    have hq_diff : q ∈ ball p R \ closure (F '' ball 0 r₀) := by
      rw [← hcompl_eq]; exact ⟨hq_ball, hq_not⟩
    exact hq_diff.2
  have hnonempty2 : (ball p R ∩ (closure (F '' ball 0 r₀))ᶜ).Nonempty := ⟨q, hq_ball, hq_u2⟩
  have hinter := hconn (F '' ball 0 r₀) (closure (F '' ball 0 r₀))ᶜ hU1_open hU2_open hcov
    hnonempty1 hnonempty2
  rcases hinter with ⟨y, hy⟩
  rw [hdisj_U] at hy
  exact hy

theorem schlicht_disk_of_sphere_bounds {F : ℂ → ℂ} (hF : InBlochClass F)
    {c : ℂ} {ρ₀ R : ℝ} (hρ₀ : 0 < ρ₀) (hR : 0 < R) (hc_lt : ‖c‖ < ρ₀)
    (hOrig : ∀ z ∈ sphere (0 : ℂ) (1 / Real.sqrt 3), ρ₀ ≤ ‖F z‖)
    (hDist : ∀ z ∈ sphere (0 : ℂ) (1 / Real.sqrt 3), R ≤ ‖F z - c‖) :
    HasSchlichtDisk F R := by
  set r₀ : ℝ := 1 / Real.sqrt 3
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt : r₀ < 1 := by
    rw [div_lt_one hs3_pos]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hinj : InjOn F (ball 0 r₀) := noshiro_warschawski_injOn hF
  have hnc : ¬ (∃ w : ℂ, ∀ z ∈ ball 0 r₀, F z = w) := by
    rintro ⟨w, hw⟩
    have h0 : (0 : ℂ) ∈ ball 0 r₀ := mem_ball_self hr₀_pos
    have hhalf : ((r₀ / 2 : ℝ) : ℂ) ∈ ball 0 r₀ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    have heq : F 0 = F ((r₀ / 2 : ℝ) : ℂ) := by rw [hw 0 h0, hw _ hhalf]
    have h0eq := hinj h0 hhalf heq
    have : (r₀ / 2 : ℝ) = 0 := by
      have := congrArg Complex.re h0eq; simpa using this.symm
    linarith
  have h0_mem : (0 : ℂ) ∈ F '' ball 0 r₀ := ⟨0, mem_ball_self hr₀_pos, hF.2.1⟩
  have hball_orig : ball (0 : ℂ) ρ₀ ⊆ F '' ball 0 r₀ :=
    ball_subset_image_ball_of_sphere_bound hF.1 hr₀_pos hr₀_lt hnc h0_mem hρ₀
      (fun z hz => by simpa using hOrig z hz)
  have hc_mem : c ∈ F '' ball 0 r₀ := hball_orig (mem_ball_zero_iff.mpr hc_lt)
  have hball_c : ball c R ⊆ F '' ball 0 r₀ :=
    ball_subset_image_ball_of_sphere_bound hF.1 hr₀_pos hr₀_lt hnc hc_mem hR hDist
  exact ⟨c, ball 0 r₀, isOpen_ball, ball_subset_ball hr₀_lt.le, hinj, hball_c⟩


theorem concave_chord_bound {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {θ₀ θ₁ K₂ : ℝ} (hθ : θ₀ ≤ θ₁) (hK₂ : 0 ≤ K₂)
    (hdd : ∀ θ ∈ Icc θ₀ θ₁, |deriv (deriv g) θ| ≤ K₂)
    {θ : ℝ} (hmem : θ ∈ Icc θ₀ θ₁) :
    min (g θ₀) (g θ₁) - K₂ / 2 * ((θ₁ - θ₀) / 2) ^ 2 ≤ g θ := by
  let φ : ℝ → ℝ := fun t => g t + K₂ / 2 * ((t - θ₀) * (θ₁ - t))
  have hφ_def : ∀ t, φ t = g t + K₂ / 2 * ((t - θ₀) * (θ₁ - t)) := fun _ => rfl
  have hφ_cont : ContinuousOn φ (Icc θ₀ θ₁) :=
    (hg.continuous.add (continuous_const.mul ((continuous_id.sub continuous_const).mul
      (continuous_const.sub continuous_id)))).continuousOn
  have hφ_d1 : ∀ t : ℝ, HasDerivAt φ (deriv g t + K₂ / 2 * (θ₀ + θ₁ - 2 * t)) t := by
    intro t
    have hgd := (hg.differentiable (by norm_num) t).hasDerivAt
    have hq : HasDerivAt (fun x : ℝ => (x - θ₀) * (θ₁ - x)) (θ₀ + θ₁ - 2 * t) t := by
      have h1 : HasDerivAt (fun x : ℝ => x - θ₀) 1 t := (hasDerivAt_id t).sub_const θ₀
      have h2 : HasDerivAt (fun x : ℝ => θ₁ - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub θ₁
      have hm := h1.fun_mul h2
      have hval : 1 * (θ₁ - t) + (t - θ₀) * (-1) = θ₀ + θ₁ - 2 * t := by ring
      simpa only [hval] using hm
    exact hgd.fun_add (hq.const_mul (K₂ / 2))
  have hφ_d2 : ∀ t : ℝ, HasDerivAt (deriv φ) (deriv (deriv g) t - K₂) t := by
    intro t
    have heq : deriv φ = fun x => deriv g x + K₂ / 2 * (θ₀ + θ₁ - 2 * x) :=
      funext fun x => (hφ_d1 x).deriv
    rw [heq]
    have hg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
    have hgd2 := (hg1.differentiable (by norm_num) t).hasDerivAt
    have hl : HasDerivAt (fun x : ℝ => K₂ / 2 * (θ₀ + θ₁ - 2 * x)) (-K₂) t := by
      have h1 : HasDerivAt (fun x : ℝ => θ₀ + θ₁ - 2 * x) (-2) t := by
        simpa using ((hasDerivAt_id t).const_mul 2).const_sub (θ₀ + θ₁)
      have h2 := h1.const_mul (K₂ / 2)
      have hval : K₂ / 2 * (-2) = -K₂ := by ring
      simpa only [hval] using h2
    simpa only [sub_eq_add_neg] using hgd2.fun_add hl
  have hφ_min : min (φ θ₀) (φ θ₁) ≤ φ θ := by
    obtain ⟨m, hm_mem, hm_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨θ₀, left_mem_Icc.mpr hθ⟩ hφ_cont
    suffices h_end : min (φ θ₀) (φ θ₁) ≤ φ m from le_trans h_end (hm_min hmem)
    by_cases h0 : m = θ₀
    · rw [h0]; exact min_le_left _ _
    by_cases h1 : m = θ₁
    · rw [h1]; exact min_le_right _ _
    have hm_oo : m ∈ Ioo θ₀ θ₁ := ⟨lt_of_le_of_ne hm_mem.1 (Ne.symm h0), lt_of_le_of_ne hm_mem.2 h1⟩
    have hloc : IsLocalMin φ m :=
      hm_min.isLocalMin (Icc_mem_nhds hm_oo.1 hm_oo.2)
    have hd_zero : deriv φ m = 0 := hloc.deriv_eq_zero
    have hd_anti : AntitoneOn (deriv φ) (Icc θ₀ θ₁) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc θ₀ θ₁)
      · exact fun t _ => (hφ_d2 t).continuousAt.continuousWithinAt
      · exact fun t _ => (hφ_d2 t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hφ_d2 t).deriv]
        have hle := (abs_le.mp (hdd t (interior_subset ht))).2
        linarith
    have hφ_mono : MonotoneOn φ (Icc θ₀ m) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc θ₀ m)
      · exact hφ_cont.mono (Icc_subset_Icc_right hm_mem.2)
      · exact fun t _ => (hφ_d1 t).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_icc : t ∈ Icc θ₀ θ₁ := Icc_subset_Icc_right hm_mem.2 (interior_subset ht)
        have hle_m : t ≤ m := (interior_subset ht).2
        linarith [hd_anti ht_icc hm_mem hle_m, hd_zero]
    have hle0 : φ θ₀ ≤ φ m :=
      hφ_mono (left_mem_Icc.mpr hm_mem.1) (right_mem_Icc.mpr hm_mem.1) hm_mem.1
    exact le_trans (min_le_left _ _) hle0
  have hφ0 : φ θ₀ = g θ₀ := by simp [φ]
  have hφ1 : φ θ₁ = g θ₁ := by simp [φ]
  have hquad_le : (θ - θ₀) * (θ₁ - θ) ≤ ((θ₁ - θ₀) / 2) ^ 2 := by
    have : ((θ₁ - θ₀) / 2) ^ 2 - (θ - θ₀) * (θ₁ - θ) = (θ - (θ₀ + θ₁) / 2) ^ 2 := by ring
    nlinarith [sq_nonneg (θ - (θ₀ + θ₁) / 2)]
  rw [hφ0, hφ1, hφ_def θ] at hφ_min
  have hmul : K₂ / 2 * ((θ - θ₀) * (θ₁ - θ)) ≤ K₂ / 2 * ((θ₁ - θ₀) / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hquad_le (by linarith)
  linarith

lemma half_angle_sq_le_one_sub_cos_div {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < Real.pi / 2) :
    h ^ 2 ≤ (1 - Real.cos (2 * h)) / (1 + Real.cos (2 * h)) := by
  have hcos_pos : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hh1⟩
  have htan_deriv : ∀ x : ℝ, Real.cos x ≠ 0 → HasDerivAt Real.tan (1 / Real.cos x ^ 2) x := by
    intro x hcx
    have hdiv := (Real.hasDerivAt_sin x).fun_div (Real.hasDerivAt_cos x) hcx
    have hfn : (fun y : ℝ => Real.sin y / Real.cos y) = Real.tan :=
      funext fun y => (Real.tan_eq_sin_div_cos y).symm
    have hval : (Real.cos x * Real.cos x - Real.sin x * -Real.sin x) / Real.cos x ^ 2 =
        1 / Real.cos x ^ 2 := by
      congr 1; linarith [Real.sin_sq_add_cos_sq x]
    rwa [hfn, hval] at hdiv
  have htan : h ≤ Real.tan h := by
    set f : ℝ → ℝ := fun x => Real.tan x - x
    have hmono : MonotoneOn f (Icc 0 h) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
      · intro x hx
        have hcx : Real.cos x ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], lt_of_le_of_lt hx.2 hh1⟩).ne'
        exact ((htan_deriv x hcx).fun_sub (hasDerivAt_id x)).continuousAt.continuousWithinAt
      · intro x hx
        have hx' := interior_subset hx
        have hcx : Real.cos x ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx'.1, Real.pi_pos], lt_of_le_of_lt hx'.2 hh1⟩).ne'
        exact ((htan_deriv x hcx).fun_sub (hasDerivAt_id x)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        have hcx : Real.cos x ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx'.1, Real.pi_pos], lt_of_le_of_lt hx'.2 hh1⟩).ne'
        have hf_d : HasDerivAt f (1 / Real.cos x ^ 2 - 1) x := (htan_deriv x hcx).fun_sub (hasDerivAt_id x)
        rw [hf_d.deriv]
        have hle1 : Real.cos x ^ 2 ≤ 1 := by
          nlinarith [Real.cos_sq_add_sin_sq x, sq_nonneg (Real.sin x)]
        have hpos : 0 < Real.cos x ^ 2 := sq_pos_of_ne_zero hcx
        have : 1 ≤ 1 / Real.cos x ^ 2 := (one_le_div hpos).mpr hle1
        linarith
    have h0 : f 0 ≤ f h := hmono (left_mem_Icc.mpr hh0) (right_mem_Icc.mpr hh0) hh0
    simp only [f, Real.tan_zero, sub_zero] at h0
    linarith
  have hsq : h ^ 2 ≤ Real.tan h ^ 2 := pow_le_pow_left₀ hh0 htan 2
  have htrig : Real.tan h ^ 2 = (1 - Real.cos (2 * h)) / (1 + Real.cos (2 * h)) := by
    rw [Real.tan_eq_sin_div_cos, div_pow, Real.cos_two_mul]
    have hc2 : Real.cos h ^ 2 ≠ 0 := (sq_pos_of_pos hcos_pos).ne'
    have h1c : 1 + (2 * Real.cos h ^ 2 - 1) = 2 * Real.cos h ^ 2 := by ring
    have h1s : 1 - (2 * Real.cos h ^ 2 - 1) = 2 * Real.sin h ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq h]
    rw [h1c, h1s]
    field_simp [hc2]
  rwa [← htrig]

end C57a
