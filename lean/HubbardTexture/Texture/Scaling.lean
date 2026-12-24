module

public import HubbardTexture.Texture.Defs
public import HubbardTexture.Pair.Certificate

/-! # The pair function for the level `μ` -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory
open scoped ENNReal

/-- `Φ(p) = √μ Φ₀(p / √μ)`. -/
def PhiMu (μ : ℝ) (p : Mom 3) : Mom 3 := Real.sqrt μ • Phi0 ((Real.sqrt μ)⁻¹ • p)

private lemma measurable_xi_aux : Measurable xi := by
  unfold xi
  apply Measurable.ite (measurableSet_le measurable_const measurable_id)
  · fun_prop
  · fun_prop

private lemma measurable_Phi0_aux : Measurable Phi0 := by
  change Measurable (fun p : Mom 3 => (xi ‖p‖ / ‖p‖) • p)
  exact ((measurable_xi_aux.comp measurable_norm).div measurable_norm).smul
    measurable_id

private lemma wSq_sqrt_smul_aux {d : ℕ} (μ : ℝ) (hμ : 0 ≤ μ) (p : Mom d) :
    wSq (Real.sqrt μ • p) = μ * wSq p := by
  simp only [wSq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg μ), mul_pow, Real.sq_sqrt hμ]

private lemma wSq_rescale_aux {d : ℕ} (μ : ℝ) (hμ : 0 < μ) (p : Mom d) :
    wSq p = μ * wSq ((Real.sqrt μ)⁻¹ • p) := by
  have ht : Real.sqrt μ ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hμ)
  calc
    wSq p = wSq (Real.sqrt μ • ((Real.sqrt μ)⁻¹ • p)) := by
      rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
    _ = μ * wSq ((Real.sqrt μ)⁻¹ • p) :=
      wSq_sqrt_smul_aux μ hμ.le _

private lemma pairU_PhiMu_scale_aux (μ : ℝ) (hμ : 0 < μ) (p p' : Mom 3) :
    pairU wSq μ (PhiMu μ) p p' =
      μ * pairU wSq 1 Phi0 ((Real.sqrt μ)⁻¹ • p) ((Real.sqrt μ)⁻¹ • p') := by
  have hw (q : Mom 3) :
      wSq q = μ * wSq ((Real.sqrt μ)⁻¹ • q) :=
    wSq_rescale_aux μ hμ q
  have habs (q : Mom 3) :
      |wSq q - μ| = μ * |wSq ((Real.sqrt μ)⁻¹ • q) - 1| := by
    have he :
        wSq q - μ = μ * (wSq ((Real.sqrt μ)⁻¹ • q) - 1) := by
      rw [hw q]
      ring
    rw [he, abs_mul, abs_of_pos hμ]
  have hn :
      ‖PhiMu μ p - PhiMu μ p'‖ ^ 2 =
        μ * ‖Phi0 ((Real.sqrt μ)⁻¹ • p) -
          Phi0 ((Real.sqrt μ)⁻¹ • p')‖ ^ 2 := by
    simp only [PhiMu, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg μ), mul_pow, Real.sq_sqrt hμ.le]
  unfold pairU
  rw [habs p, habs p', hn]
  ring

private lemma negE_scale_aux (μ : ℝ) (hμ : 0 < μ) (p : Mom 3) :
    negE wSq μ p = μ * negE wSq 1 ((Real.sqrt μ)⁻¹ • p) := by
  unfold negE
  rw [wSq_rescale_aux μ hμ p]
  by_cases hp : wSq ((Real.sqrt μ)⁻¹ • p) ≤ 1
  · have hl : 0 ≤ μ - μ * wSq ((Real.sqrt μ)⁻¹ • p) := by
      nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr hp)]
    rw [max_eq_right hl, max_eq_right (sub_nonneg.mpr hp)]
    ring
  · have hp' : 1 ≤ wSq ((Real.sqrt μ)⁻¹ • p) :=
      (lt_of_not_ge hp).le
    have hl : μ - μ * wSq ((Real.sqrt μ)⁻¹ • p) ≤ 0 := by
      nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr hp')]
    rw [max_eq_left hl, max_eq_left (sub_nonpos.mpr hp'), mul_zero]

private lemma pairE_scale_aux (θ μ : ℝ) (hμ : 0 < μ) (p p' : Mom 3) :
    pairE θ wSq μ p p' =
      μ * pairE θ wSq 1 ((Real.sqrt μ)⁻¹ • p) ((Real.sqrt μ)⁻¹ • p') := by
  unfold pairE
  rw [wSq_rescale_aux μ hμ p, wSq_rescale_aux μ hμ p',
    wSq_rescale_aux μ hμ (p - p'), smul_sub]
  ring

private lemma pairBeta_PhiMu_scale_aux
    (θ μ : ℝ) (hμ : 0 < μ) (p p' : Mom 3) :
    pairBeta θ wSq μ (PhiMu μ) p p' =
      μ * pairBeta θ wSq 1 Phi0
        ((Real.sqrt μ)⁻¹ • p) ((Real.sqrt μ)⁻¹ • p') := by
  have hdiv (u e : ℝ) :
      (μ * u - μ * e) ^ 2 / (4 * (μ * u)) =
        μ * ((u - e) ^ 2 / (4 * u)) := by
    by_cases hu : u = 0
    · simp [hu]
    · field_simp [hu, ne_of_gt hμ] <;> ring
  unfold pairBeta
  rw [negE_scale_aux μ hμ p, negE_scale_aux μ hμ p',
    pairU_PhiMu_scale_aux μ hμ p p', pairE_scale_aux θ μ hμ p p',
    hdiv]
  ring

private lemma pairBeta_PhiMu_shift_aux
    (μ : ℝ) (hμ : 0 < μ) (K p : Mom 3) :
    pairBeta theta0 wSq μ (PhiMu μ) p (p + K) =
      μ * beta0 ((Real.sqrt μ)⁻¹ • K) ((Real.sqrt μ)⁻¹ • p) := by
  rw [pairBeta_PhiMu_scale_aux theta0 μ hμ p (p + K)]
  simp only [smul_add, beta0]

private lemma pairU0_nonneg_aux (p p' : Mom 3) :
    0 ≤ pairU wSq 1 Phi0 p p' := by
  have hc : 0 ≤ 0.134 * (|wSq p - 1| + |wSq p' - 1|) := by
    positivity
  exact hc.trans (lemma_5_4 p p')

private lemma pairU0_pos_aux (p p' : Mom 3) (hp : wSq p ≠ 1) :
    0 < pairU wSq 1 Phi0 p p' := by
  have habs : 0 < |wSq p - 1| :=
    abs_pos.mpr (sub_ne_zero.mpr hp)
  have hc : 0 < 0.134 * (|wSq p - 1| + |wSq p' - 1|) :=
    mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg habs (abs_nonneg _))
  exact hc.trans_le (lemma_5_4 p p')

private lemma pairU_PhiMu_nonneg_aux (μ : ℝ) (hμ : 0 < μ) (p p' : Mom 3) :
    0 ≤ pairU wSq μ (PhiMu μ) p p' := by
  rw [pairU_PhiMu_scale_aux μ hμ p p']
  exact mul_nonneg hμ.le (pairU0_nonneg_aux _ _)

private lemma pairU_PhiMu_pos_aux
    (μ : ℝ) (hμ : 0 < μ) (p p' : Mom 3) (hp : wSq p ≠ μ) :
    0 < pairU wSq μ (PhiMu μ) p p' := by
  have hq : wSq ((Real.sqrt μ)⁻¹ • p) ≠ 1 := by
    intro h
    apply hp
    rw [wSq_rescale_aux μ hμ p, h, mul_one]
  rw [pairU_PhiMu_scale_aux μ hμ p p']
  exact mul_pos hμ (pairU0_pos_aux _ _ hq)

/-- The map `Φ` is measurable, has at most linear growth, and `𝒰 ≥ 0`. -/
theorem phiMu_admissible (μ : ℝ) (hμ : 0 < μ) : Measurable (PhiMu μ) ∧ (∃ C, ∀ p, ‖PhiMu μ p‖ ≤ C * (1 + ‖p‖)) ∧
    ∀ p p', 0 ≤ pairU wSq μ (PhiMu μ) p p' := by
  refine ⟨?_, ?_, pairU_PhiMu_nonneg_aux μ hμ⟩
  · change Measurable
      (fun p : Mom 3 => Real.sqrt μ • Phi0 ((Real.sqrt μ)⁻¹ • p))
    exact (measurable_const :
        Measurable (fun _ : Mom 3 => Real.sqrt μ)).smul
      (measurable_Phi0_aux.comp
        ((measurable_const :
          Measurable (fun _ : Mom 3 => (Real.sqrt μ)⁻¹)).smul measurable_id))
  · refine ⟨μ + 2, ?_⟩
    intro p
    have hzero : PhiMu μ (0 : Mom 3) = 0 := by
      simp [PhiMu, Phi0]
    have hu :
        0 ≤ |‖p‖ ^ 2 - μ| + μ - ‖PhiMu μ p‖ ^ 2 := by
      simpa [pairU, wSq, hzero, abs_of_pos hμ] using
        (pairU_PhiMu_nonneg_aux μ hμ p 0)
    have habs : |‖p‖ ^ 2 - μ| ≤ ‖p‖ ^ 2 + μ := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ‖p‖]
    have hquad : ‖PhiMu μ p‖ ^ 2 ≤ ‖p‖ ^ 2 + 2 * μ := by
      linarith
    have hsquared :
        ‖PhiMu μ p‖ ^ 2 ≤ (‖p‖ + μ + 1) ^ 2 := by
      nlinarith [sq_nonneg μ, mul_nonneg (norm_nonneg p) hμ.le,
        norm_nonneg p]
    have hlinear : ‖PhiMu μ p‖ ≤ ‖p‖ + μ + 1 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsquared
    calc
      ‖PhiMu μ p‖ ≤ ‖p‖ + μ + 1 := hlinear
      _ ≤ (μ + 2) * (1 + ‖p‖) := by
        nlinarith [mul_nonneg hμ.le (norm_nonneg p), norm_nonneg p]

private lemma J0_nonneg_aux (K : Mom 3) (hK : K ≠ 0) :
    0 ≤ J0 K := by
  obtain ⟨h₀, hh₀, hprop⟩ := prop_5_5
  have hm : 0 ≤ min (1 : ℝ) (‖K‖⁻¹ ^ 2) :=
    le_min (by norm_num) (sq_nonneg _)
  have hH : 0 ≤ Hfun K :=
    (mul_nonneg hh₀.le hm).trans ((hprop K hK).2)
  have hden :
      0 < (1 / 2 : ℝ) * (1 / (6 * Real.pi ^ 2)) * ‖K‖ ^ 2 := by
    have hn : 0 < ‖K‖ := norm_pos_iff.mpr hK
    positivity
  have hprod := mul_nonneg hH hden.le
  simpa only [Hfun, div_mul_cancel₀ _ (ne_of_gt hden)] using hprod

private lemma ae_wSq_ne_aux (μ : ℝ) (hμ : 0 < μ) :
    ∀ᵐ p : Mom 3 ∂momMeasure 3, wSq p ≠ μ := by
  have hs :
      (volume : Measure (Mom 3)) {p : Mom 3 | wSq p = μ} = 0 := by
    have hset :
        {p : Mom 3 | wSq p = μ} =
          Metric.sphere (0 : Mom 3) (Real.sqrt μ) := by
      ext p
      simp only [Set.mem_setOf_eq, Metric.mem_sphere, dist_zero_right, wSq]
      constructor
      · intro h
        have hh := congrArg Real.sqrt h
        simpa only [Real.sqrt_sq (norm_nonneg p)] using hh
      · intro h
        rw [h, Real.sq_sqrt hμ.le]
    rw [hset]
    exact Measure.addHaar_sphere volume _ _
  rw [ae_iff]
  simp only [not_not]
  unfold momMeasure
  simp [Measure.smul_apply, hs]

private lemma pairBetaE_PhiMu_ae_aux
    (μ : ℝ) (hμ : 0 < μ) (K : Mom 3) :
    ∀ᵐ p : Mom 3 ∂momMeasure 3,
      pairBetaE theta0 wSq μ (PhiMu μ) p (p + K) =
        (pairBeta theta0 wSq μ (PhiMu μ) p (p + K) : EReal) := by
  filter_upwards [ae_wSq_ne_aux μ hμ] with p hp
  have hu : pairU wSq μ (PhiMu μ) p (p + K) ≠ 0 :=
    ne_of_gt (pairU_PhiMu_pos_aux μ hμ p (p + K) hp)
  simp [pairBetaE, hu]

private lemma eintegral_congr_ae_aux
    {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {f g : α → EReal} (h : f =ᵐ[ν] g) :
    eintegral ν f = eintegral ν g := by
  have hp :
      (∫⁻ a, (f a).toENNReal ∂ν) =
        ∫⁻ a, (g a).toENNReal ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [h] with a ha
    rw [ha]
  have hn :
      (∫⁻ a, (-f a).toENNReal ∂ν) =
        ∫⁻ a, (-g a).toENNReal ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [h] with a ha
    rw [ha]
  unfold eintegral
  rw [hp, hn]

private lemma integrable_lintegral_ofReal_ne_top_aux
    {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {f : α → ℝ} (hf : Integrable f ν) :
    (∫⁻ a, ENNReal.ofReal (f a) ∂ν) ≠ ⊤ := by
  have hbound :
      (∫⁻ a, ENNReal.ofReal (f a) ∂ν) ≤
        ∫⁻ a, ‖f a‖ₑ ∂ν := by
    apply lintegral_mono
    intro a
    calc
      ENNReal.ofReal (f a) ≤ ENNReal.ofReal ‖f a‖ :=
        ENNReal.ofReal_le_ofReal (by
          simpa only [Real.norm_eq_abs] using le_abs_self (f a))
      _ = ‖f a‖ₑ := by
        change ENNReal.ofReal (‖f a‖₊ : ℝ) = (‖f a‖₊ : ℝ≥0∞)
        simp only [ENNReal.ofReal_coe_nnreal]
  exact ne_of_lt (hbound.trans_lt hf.hasFiniteIntegral)

private lemma eintegral_coe_integrable_aux
    {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {f : α → ℝ} (hf : Integrable f ν) :
    eintegral ν (fun a => (f a : EReal)) =
      ((∫ a, f a ∂ν : ℝ) : EReal) := by
  have hp := integrable_lintegral_ofReal_ne_top_aux ν hf
  have hn : (∫⁻ a, ENNReal.ofReal (-f a) ∂ν) ≠ ⊤ :=
    integrable_lintegral_ofReal_ne_top_aux ν hf.neg
  unfold eintegral
  simp only [← EReal.coe_neg, EReal.real_coe_toENNReal]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    EReal.coe_sub, EReal.coe_ennreal_toReal hp, EReal.coe_ennreal_toReal hn]

private lemma pairJ_PhiMu_scale_aux
    (μ : ℝ) (hμ : 0 < μ) (K : Mom 3) (hK : K ≠ 0) :
    pairJ (momMeasure 3) theta0 wSq μ (PhiMu μ) K =
      ((μ * (Real.sqrt μ) ^ 3 *
        J0 ((Real.sqrt μ)⁻¹ • K) : ℝ) : EReal) := by
  let K' : Mom 3 := (Real.sqrt μ)⁻¹ • K
  have ht : Real.sqrt μ ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hμ)
  have hK' : K' ≠ 0 := smul_ne_zero (inv_ne_zero ht) hK
  obtain ⟨h₀, hh₀, hprop⟩ := prop_5_5
  have hb : Integrable (beta0 K') (momMeasure 3) := (hprop K' hK').1
  have hc :
      ENNReal.ofReal (((2 * Real.pi) ^ (3 : ℕ))⁻¹) ≠ 0 := by
    positivity
  have hbvol : Integrable (beta0 K') (volume : Measure (Mom 3)) := by
    unfold momMeasure at hb
    exact (integrable_smul_measure hc ENNReal.ofReal_ne_top).mp hb
  have hbscaledvol :
      Integrable
        (fun p : Mom 3 => beta0 K' ((Real.sqrt μ)⁻¹ • p))
        (volume : Measure (Mom 3)) :=
    hbvol.comp_smul (inv_ne_zero ht)
  have hbscaled :
      Integrable
        (fun p : Mom 3 => beta0 K' ((Real.sqrt μ)⁻¹ • p))
        (momMeasure 3) := by
    unfold momMeasure
    exact hbscaledvol.smul_measure ENNReal.ofReal_ne_top
  have hi :
      Integrable
        (fun p : Mom 3 =>
          (1 / 2 : ℝ) * (μ * beta0 K' ((Real.sqrt μ)⁻¹ • p)))
        (momMeasure 3) :=
    (hbscaled.const_mul μ).const_mul (1 / 2 : ℝ)
  have hchange :
      (∫ p : Mom 3, beta0 K' ((Real.sqrt μ)⁻¹ • p) ∂momMeasure 3) =
        (Real.sqrt μ) ^ 3 *
          ∫ p : Mom 3, beta0 K' p ∂momMeasure 3 := by
    simp only [momMeasure, integral_smul_measure]
    rw [Measure.integral_comp_inv_smul_of_nonneg
      (volume : Measure (Mom 3)) (beta0 K') (Real.sqrt_nonneg μ)]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    ring
  have hae :
      (fun p : Mom 3 =>
        ((1 / 2 : ℝ) : EReal) *
          pairBetaE theta0 wSq μ (PhiMu μ) p (p + K)) =ᵐ[momMeasure 3]
      (fun p : Mom 3 =>
        (((1 / 2 : ℝ) * (μ * beta0 K' ((Real.sqrt μ)⁻¹ • p)) : ℝ) :
          EReal)) := by
    filter_upwards [pairBetaE_PhiMu_ae_aux μ hμ K] with p hp
    rw [hp, pairBeta_PhiMu_shift_aux μ hμ K p, ← EReal.coe_mul]
  unfold pairJ
  rw [eintegral_congr_ae_aux (momMeasure 3) hae,
    eintegral_coe_integrable_aux (momMeasure 3) hi]
  rw [integral_const_mul, integral_const_mul, hchange]
  apply congrArg (fun x : ℝ => (x : EReal))
  dsimp only [J0, K']
  ring

/-- `Ξ(K) ≥ 0` for all `K ≠ 0`. -/
theorem phiMu_nonneg (μ : ℝ) (hμ : 0 < μ) (K : Mom 3) (hK : K ≠ 0) :
    0 ≤ pairJ (momMeasure 3) theta0 wSq μ (PhiMu μ) K := by
  rw [pairJ_PhiMu_scale_aux μ hμ K hK]
  have ht : (Real.sqrt μ)⁻¹ ≠ 0 :=
    inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 hμ))
  have hK' : (Real.sqrt μ)⁻¹ • K ≠ 0 := smul_ne_zero ht hK
  have hJ : 0 ≤ J0 ((Real.sqrt μ)⁻¹ • K) :=
    J0_nonneg_aux _ hK'
  have hn :
      0 ≤ μ * (Real.sqrt μ) ^ 3 * J0 ((Real.sqrt μ)⁻¹ • K) :=
    mul_nonneg
      (mul_nonneg hμ.le (pow_nonneg (Real.sqrt_nonneg μ) 3)) hJ
  exact_mod_cast hn

private lemma negE_compactSupport_aux (μ : ℝ) (hμ : 0 < μ) :
    HasCompactSupport (negE (wSq (d := 3)) μ) := by
  change IsCompact
    (closure (Function.support (negE (wSq (d := 3)) μ)))
  refine (isCompact_closedBall (0 : Mom 3) (Real.sqrt μ)).of_isClosed_subset
    isClosed_closure ?_
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  have ht : Real.sqrt μ < ‖p‖ := lt_of_not_ge h
  have hp2 : μ ≤ ‖p‖ ^ 2 := by
    calc
      μ = (Real.sqrt μ) ^ 2 := (Real.sq_sqrt hμ.le).symm
      _ ≤ ‖p‖ ^ 2 :=
        (sq_le_sq₀ (Real.sqrt_nonneg μ) (norm_nonneg p)).2 ht.le
  change max 0 (μ - ‖p‖ ^ 2) ≠ 0 at hp
  exact hp (max_eq_left (sub_nonpos.mpr hp2))

private lemma negE_integrable_aux (μ : ℝ) (hμ : 0 < μ) :
    Integrable (negE (wSq (d := 3)) μ) (momMeasure 3) := by
  have hcont : Continuous (negE (wSq (d := 3)) μ) := by
    change Continuous (fun p : Mom 3 => max 0 (μ - ‖p‖ ^ 2))
    exact continuous_const.max (continuous_const.sub (continuous_norm.pow 2))
  have hi :
      Integrable (negE (wSq (d := 3)) μ) (volume : Measure (Mom 3)) :=
    hcont.integrable_of_hasCompactSupport (negE_compactSupport_aux μ hμ)
  unfold momMeasure
  exact hi.smul_measure ENNReal.ofReal_ne_top

private lemma sqrt_pow_five_aux (μ : ℝ) (hμ : 0 < μ) :
    (Real.sqrt μ) ^ 5 = μ ^ (5 / 2 : ℝ) := by
  calc
    (Real.sqrt μ) ^ 5 = (μ ^ (1 / 2 : ℝ)) ^ (5 : ℕ) := by
      rw [Real.sqrt_eq_rpow]
    _ = (μ ^ (1 / 2 : ℝ)) ^ (5 : ℝ) :=
      (Real.rpow_natCast (μ ^ (1 / 2 : ℝ)) (5 : ℕ)).symm
    _ = μ ^ ((1 / 2 : ℝ) * 5) := by
      rw [Real.rpow_mul hμ.le]
    _ = μ ^ (5 / 2 : ℝ) := by norm_num

private lemma radial_negE_integral_aux (μ : ℝ) (hμ : 0 < μ) :
    (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * max 0 (μ - r ^ 2)) =
      (2 / 15 : ℝ) * (Real.sqrt μ) ^ 5 := by
  have ht : 0 ≤ Real.sqrt μ := Real.sqrt_nonneg μ
  have htrunc :
      (Set.Ioi (0 : ℝ)).indicator
          (fun r : ℝ => r ^ 2 * max 0 (μ - r ^ 2)) =
        (Set.Ioc (0 : ℝ) (Real.sqrt μ)).indicator
          (fun r : ℝ => r ^ 2 * (μ - r ^ 2)) := by
    funext r
    by_cases hr : 0 < r
    · by_cases hrt : r ≤ Real.sqrt μ
      · have hrsq : r ^ 2 ≤ μ := by
          calc
            r ^ 2 ≤ (Real.sqrt μ) ^ 2 :=
              (sq_le_sq₀ hr.le ht).2 hrt
            _ = μ := Real.sq_sqrt hμ.le
        simp [Set.mem_Ioi, Set.mem_Ioc, hr, hrt,
          max_eq_right (sub_nonneg.mpr hrsq)]
      · have hrt' : Real.sqrt μ ≤ r := (lt_of_not_ge hrt).le
        have hrsq : μ ≤ r ^ 2 := by
          calc
            μ = (Real.sqrt μ) ^ 2 := (Real.sq_sqrt hμ.le).symm
            _ ≤ r ^ 2 := (sq_le_sq₀ ht hr.le).2 hrt'
        simp [Set.mem_Ioi, Set.mem_Ioc, hr, hrt,
          max_eq_left (sub_nonpos.mpr hrsq)]
    · simp [Set.mem_Ioi, Set.mem_Ioc, hr]
  have hI :
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * max 0 (μ - r ^ 2)) =
        ∫ r in Set.Ioc (0 : ℝ) (Real.sqrt μ), r ^ 2 * (μ - r ^ 2) := by
    rw [← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc, htrunc]
  have hfun :
      (fun r : ℝ => r ^ 2 * (μ - r ^ 2)) =
        (fun r : ℝ => μ * r ^ 2 - r ^ 4) := by
    funext r
    ring
  have h1 :
      IntervalIntegrable (fun r : ℝ => μ * r ^ 2) volume 0 (Real.sqrt μ) :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  have h2 :
      IntervalIntegrable (fun r : ℝ => r ^ 4) volume 0 (Real.sqrt μ) :=
    (continuous_id.pow 4).intervalIntegrable _ _
  rw [hI, ← intervalIntegral.integral_of_le ht, hfun,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  have hcalc :
      μ * ((Real.sqrt μ) ^ 3 / 3) - (Real.sqrt μ) ^ 5 / 5 =
        (2 / 15 : ℝ) * (Real.sqrt μ) ^ 5 := by
    calc
      μ * ((Real.sqrt μ) ^ 3 / 3) - (Real.sqrt μ) ^ 5 / 5 =
          (Real.sqrt μ) ^ 2 * ((Real.sqrt μ) ^ 3 / 3) -
            (Real.sqrt μ) ^ 5 / 5 := by
        rw [Real.sq_sqrt hμ.le]
      _ = (2 / 15 : ℝ) * (Real.sqrt μ) ^ 5 := by ring
  convert hcalc using 1 <;> norm_num

private lemma radial_negE_volume_formula_aux (μ : ℝ) :
    (∫ p : Mom 3, negE wSq μ p) =
      (3 : ℝ) * (volume (Metric.ball (0 : Mom 3) 1)).toReal *
        (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * max 0 (μ - r ^ 2)) := by
  simpa [negE, wSq, finrank_euclideanSpace_fin, nsmul_eq_mul,
    smul_eq_mul, mul_assoc, Measure.real] using
    (integral_fun_norm_addHaar (μ := (volume : Measure (Mom 3)))
      (fun r : ℝ => max 0 (μ - r ^ 2)))

private lemma integral_negE_volume_aux (μ : ℝ) (hμ : 0 < μ) :
    (∫ p : Mom 3, negE wSq μ p) =
      (8 * Real.pi / 15) * μ ^ (5 / 2 : ℝ) := by
  have hball :
      (volume (Metric.ball (0 : Mom 3) 1)).toReal =
        4 * Real.pi / 3 := by
    rw [EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [radial_negE_volume_formula_aux μ, hball,
    radial_negE_integral_aux μ hμ, sqrt_pow_five_aux μ hμ]
  ring

/-- `∫ (|p|² - μ)_- dp = L_{1,3} μ^{5/2}`. -/
theorem integral_negE (μ : ℝ) (hμ : 0 < μ) : Integrable (negE wSq μ) (momMeasure 3) ∧
    ∫ p, negE (wSq (d := 3)) μ p ∂momMeasure 3 = L13 * μ ^ (5 / 2 : ℝ) := by
  refine ⟨negE_integrable_aux μ hμ, ?_⟩
  rw [momMeasure, integral_smul_measure, integral_negE_volume_aux μ hμ]
  have hcalc :
      ((2 * Real.pi) ^ (3 : ℕ))⁻¹ *
          ((8 * Real.pi / 15) * μ ^ (5 / 2 : ℝ)) =
        L13 * μ ^ (5 / 2 : ℝ) := by
    unfold L13
    field_simp [ne_of_gt Real.pi_pos] <;> ring
  simpa only [ENNReal.toReal_inv,
    ENNReal.toReal_ofReal
      (show 0 ≤ ((2 * Real.pi) ^ (3 : ℕ))⁻¹ by positivity),
    ENNReal.toReal_ofReal
      (show 0 ≤ (2 * Real.pi) ^ (3 : ℕ) by positivity),
    smul_eq_mul] using hcalc

end HubbardTexture
