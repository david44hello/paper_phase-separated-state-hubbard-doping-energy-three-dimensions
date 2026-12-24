-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Defs
public import HubbardTexture.Main.Kinetic
import HubbardCoexistence.Phys.PhaseSplit.Energy

/-! # Theorem 1.1 -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardDoping HubbardDoping.InfiniteVolume
open HubbardDoping.Weyl (weylK)

/-- With `m = (6π²)^{2/3}` one has `L_{1,3} m^{5/2} = (2/5) m`. -/
lemma L13_mul_rpow :
    L13 * ((6 * Real.pi ^ 2) ^ (2 / 3 : ℝ)) ^ (5 / 2 : ℝ) = 2 / 5 * (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ) := by
  have h6 : (0 : ℝ) < 6 * Real.pi ^ 2 := by positivity
  have h1 : ((6 * Real.pi ^ 2) ^ (2 / 3 : ℝ)) ^ (5 / 2 : ℝ) =
      6 * Real.pi ^ 2 * (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_mul h6.le, show (2 / 3 : ℝ) * (5 / 2) = 1 + 2 / 3 by norm_num, Real.rpow_add h6, Real.rpow_one]
  rw [h1]
  unfold L13
  have hpi := Real.pi_pos.ne'
  field_simp
  ring

/-- The lower bound of Theorem 1.1 in finite volume. -/
theorem kineticMin_lower_sharp (ε : ℝ) (hε : 0 < ε) : ∃ ρ₀ C₁ : ℝ, 0 < ρ₀ ∧ 0 < C₁ ∧
    ∀ (L : ℕ) [NeZero L] (h : ℕ), IsEvenTorusSize L → 1 ≤ h → h ≤ torusSites .d3 L → holeDensity .d3 L h ≤ ρ₀ →
      C₁ ≤ h → (K3 - ε) * holeDensity .d3 L h ^ (5 / 3 : ℝ) ≤ kineticMin .d3 L h / torusSites .d3 L := by
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ) := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmdef]; positivity
  have hK : K3 = 3 / 5 * m := by rw [hmdef]; rfl
  have hLm : L13 * m ^ (5 / 2 : ℝ) = 2 / 5 * m := by rw [hmdef]; exact L13_mul_rpow
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : ℝ, ζ = min (1 / 2) (ε / (1 + 2 / 5 * m)) := ⟨_, rfl⟩
  have hB : 0 < 1 + 2 / 5 * m := by positivity
  have hζ : 0 < ζ := by rw [hζdef]; exact lt_min (by norm_num) (by positivity)
  have hζ1 : ζ < 1 := by rw [hζdef]; exact (min_le_left _ _).trans_lt (by norm_num)
  have hζε : ζ * (1 + 2 / 5 * m) ≤ ε := by
    rw [← le_div_iff₀ hB, hζdef]
    exact min_le_right _ _
  obtain ⟨ε₀, C₁, Q₀, hε₀, hC₁, -, H⟩ := kinetic_sharp (max 1 m) ζ (le_max_left _ _) hζ hζ1
  refine ⟨ε₀ ^ (3 : ℝ), C₁ ^ (3 : ℝ), by positivity, by positivity, ?_⟩
  intro L _ h hL h1 hh hρ hC
  have hN := sites_pos .d3 L
  have hh0 : (0 : ℝ) < h := by exact_mod_cast h1
  have hhρ : (h : ℝ) = holeDensity .d3 L h * torusSites .d3 L := by unfold holeDensity; field_simp
  have hρ0 : 0 < holeDensity .d3 L h := by unfold holeDensity; positivity
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = holeDensity .d3 L h := ⟨_, rfl⟩
  rw [← hρdef] at hρ hhρ hρ0 ⊢
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = ρ ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have he : 0 < e := by rw [hedef]; positivity
  have he2 : e ^ 2 = ρ ^ (2 / 3 : ℝ) := by
    rw [hedef, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    norm_num
  have hroot : ∀ x : ℝ, 0 ≤ x → (x ^ (3 : ℝ)) ^ (1 / 3 : ℝ) = x := fun x hx => by
    rw [← Real.rpow_mul hx, mul_one_div_cancel (by norm_num), Real.rpow_one]
  have hee : e ≤ ε₀ := by
    rw [← hroot ε₀ hε₀.le, hedef]
    exact Real.rpow_le_rpow hρ0.le hρ (by positivity)
  have hsites : (torusSites .d3 L : ℝ) ^ (1 / 3 : ℝ) = L := by
    have h3 := sites_rpow .d3 L 1
    rw [Real.rpow_one] at h3
    exact h3
  have hCe : C₁ / e ≤ L := by
    rw [div_le_iff₀ he, ← hroot C₁ hC₁.le]
    calc (C₁ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤ (h : ℝ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hC (by positivity)
      _ = L * e := by rw [hhρ, Real.mul_rpow hρ0.le hN.le, hsites, hedef, mul_comm]
  -- the chemical potential at which the Legendre transform has its maximum
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = m * e ^ 2 := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμdef]; positivity
  have hμM : μ ≤ max 1 m * e ^ 2 := by
    rw [hμdef]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hX : e ^ 2 * ρ = ρ ^ (5 / 3 : ℝ) := by
    rw [he2, show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, Real.rpow_add hρ0, Real.rpow_one]
  have hμ52 : L13 * μ ^ (5 / 2 : ℝ) = 2 / 5 * m * ρ ^ (5 / 3 : ℝ) := by
    have a1 : (e ^ 2) ^ (5 / 2 : ℝ) = ρ ^ (5 / 3 : ℝ) := by
      rw [he2, ← Real.rpow_mul hρ0.le]
      norm_num
    rw [hμdef, Real.mul_rpow hm.le (sq_nonneg _), a1, ← mul_assoc, hLm]
  rw [le_div_iff₀ hN]
  refine le_kineticMin .d3 L hL h hh fun ψ hs hn => ?_
  have hcard : ((Finset.univ : Finset (Site 3 L)).card : ℝ) = torusSites .d3 L := by
    exact_mod_cast card_site_dim .d3 L
  have hsum : ∑ x : Site 3 L, vacProb x ψ = h * nsq ψ := Split.sum_vacProb h hs
  have hk : (μ - ζ * e ^ 2) * ∑ x : Site 3 L, vacProb x ψ -
      (1 + ζ) * L13 * μ ^ (5 / 2 : ℝ) * (Finset.univ : Finset (Site 3 L)).card * nsq ψ ≤
        kin (stdSign (Site 3 L)) (torusGraph 3 L) ψ + Q₀ * e ^ 2 * ∑ x ∈ (Finset.univ : Finset (Site 3 L))ᶜ, vacProb x ψ :=
    H e L μ Finset.univ ψ he hee hCe hμ hμM
  rw [hsum, hcard, hn, Finset.compl_univ, Finset.sum_empty, mul_zero, add_zero, mul_one, mul_one] at hk
  refine le_trans ?_ hk
  have e1 : (μ - ζ * e ^ 2) * h = (m - ζ) * ρ ^ (5 / 3 : ℝ) * torusSites .d3 L := by
    rw [← hX, hμdef, hhρ]; ring
  have e2 : (1 + ζ) * L13 * μ ^ (5 / 2 : ℝ) * torusSites .d3 L =
      (1 + ζ) * (2 / 5 * m * ρ ^ (5 / 3 : ℝ)) * torusSites .d3 L := by
    rw [← hμ52]; ring
  rw [e1, e2, hK]
  have hX0 : 0 < ρ ^ (5 / 3 : ℝ) := by positivity
  have e3 : 0 ≤ (ε - ζ * (1 + 2 / 5 * m)) * (ρ ^ (5 / 3 : ℝ) * torusSites .d3 L) :=
    mul_nonneg (sub_nonneg.2 hζε) (by positivity)
  linarith

/-- The upper bound of Theorem 1.1 in finite volume, from the polarized states. -/
theorem kineticMin_upper_three (ε : ℝ) (hε : 0 < ε) : ∃ ρ₀ C₁ : ℝ, 0 < ρ₀ ∧ 0 < C₁ ∧
    ∀ (L : ℕ) [NeZero L] (h : ℕ), IsEvenTorusSize L → 1 ≤ h → h ≤ torusSites .d3 L → holeDensity .d3 L h ≤ ρ₀ →
      C₁ ≤ h → kineticMin .d3 L h / torusSites .d3 L ≤ (K3 + ε) * holeDensity .d3 L h ^ (5 / 3 : ℝ) := by
  have hK : weylK Dim.d3.toNat = K3 := Weyl.weylK_three
  have hp : 1 + 2 / Dim.d3.toReal = 5 / 3 := by norm_num [Dim.toReal]
  have H := kineticMin_upper .d3 ε hε
  rwa [hK, hp] at H

/-- Both bounds for the lower and for the upper limit. -/
theorem eInfty_bounds_sharp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (K3 - ε) * ρ ^ (5 / 3 : ℝ) ≤ eInfty .d3 ρ ∧ eInfty .d3 ρ ≤ eInftySup .d3 ρ ∧
      eInftySup .d3 ρ ≤ (K3 + ε) * ρ ^ (5 / 3 : ℝ) := by
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, H1⟩ := kineticMin_lower_sharp ε hε
  obtain ⟨ρ₂, C₂, hρ₂, hC₂, H2⟩ := kineticMin_upper_three ε hε
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < min (min ρ₁ ρ₂) 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min (lt_min hρ₁ hρ₂) one_pos))
  filter_upwards [hsmall, self_mem_nhdsWithin] with ρ hρ hρ0
  replace hρ0 : 0 < ρ := hρ0
  have : Fact (0 ≤ ρ) := ⟨hρ0.le⟩
  have hρ1 : ρ < 1 := hρ.trans_le (min_le_right _ _)
  have hρ' : ρ < min ρ₁ ρ₂ := hρ.trans_le (min_le_left _ _)
  have ht := density_tendsto .d3 ρ
  have hpow : ∀ c : ℝ, Tendsto (fun p : ℕ × ℕ => c * holeDensity .d3 (2 * p.1 + 4) p.2 ^ (5 / 3 : ℝ))
      (densityLimit .d3 ρ) (𝓝 (c * ρ ^ (5 / 3 : ℝ))) := fun c =>
    (ht.rpow_const (Or.inl hρ0.ne')).const_mul c
  have hlow : ∀ᶠ p : ℕ × ℕ in densityLimit .d3 ρ,
      (K3 - ε) * holeDensity .d3 (2 * p.1 + 4) p.2 ^ (5 / 3 : ℝ) ≤
        kineticMin .d3 (2 * p.1 + 4) p.2 / torusSites .d3 (2 * p.1 + 4) := by
    filter_upwards [eventually_admissible .d3 (C := C₁) hρ0 (hρ'.trans_le (min_le_left _ _)) hρ1] with p hp
    exact H1 _ _ (isEven_size _) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hupp : ∀ᶠ p : ℕ × ℕ in densityLimit .d3 ρ,
      kineticMin .d3 (2 * p.1 + 4) p.2 / torusSites .d3 (2 * p.1 + 4) ≤
        (K3 + ε) * holeDensity .d3 (2 * p.1 + 4) p.2 ^ (5 / 3 : ℝ) := by
    filter_upwards [eventually_admissible .d3 (C := C₂) hρ0 (hρ'.trans_le (min_le_right _ _)) hρ1] with p hp
    exact H2 _ _ (isEven_size _) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hbdd : IsBoundedUnder (· ≤ ·) (densityLimit .d3 ρ) fun p : ℕ × ℕ =>
      kineticMin .d3 (2 * p.1 + 4) p.2 / torusSites .d3 (2 * p.1 + 4) :=
    (hpow _).isBoundedUnder_le.mono_le hupp
  have hbdd' : IsBoundedUnder (· ≥ ·) (densityLimit .d3 ρ) fun p : ℕ × ℕ =>
      kineticMin .d3 (2 * p.1 + 4) p.2 / torusSites .d3 (2 * p.1 + 4) :=
    (hpow _).isBoundedUnder_ge.mono_ge hlow
  refine ⟨?_, liminf_le_limsup hbdd hbdd', ?_⟩
  · rw [← (hpow (K3 - ε)).liminf_eq]
    exact liminf_le_liminf hlow (hpow _).isBoundedUnder_ge hbdd.isCoboundedUnder_ge
  · rw [← (hpow (K3 + ε)).limsup_eq]
    exact limsup_le_limsup hupp hbdd'.isCoboundedUnder_le (hpow _).isBoundedUnder_le

/-- Two bounds with an arbitrary error give the limit. -/
lemma tendsto_of_bounds {F : ℝ → ℝ} (H : ∀ ε : ℝ, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (K3 - ε) * ρ ^ (5 / 3 : ℝ) ≤ F ρ ∧ F ρ ≤ (K3 + ε) * ρ ^ (5 / 3 : ℝ)) :
    Tendsto (fun ρ : ℝ => F ρ / ρ ^ (5 / 3 : ℝ)) (𝓝[>] 0) (𝓝 K3) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [H (ε / 2) (half_pos hε), self_mem_nhdsWithin] with ρ h hρ
  have hp : 0 < ρ ^ (5 / 3 : ℝ) := Real.rpow_pos_of_pos hρ _
  have h1 := (le_div_iff₀ hp).2 h.1
  have h2 := (div_le_iff₀ hp).2 h.2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Theorem 1.1.** For `d = 3`, `lim_{ρ → 0} ρ^{-5/3} e_∞(ρ) = K_3`. The same is true with the upper limit in the
definition of `e_∞`. -/
theorem theorem_1_1 :
    Tendsto (fun ρ : ℝ => eInfty .d3 ρ / ρ ^ (5 / 3 : ℝ)) (𝓝[>] 0) (𝓝 K3) ∧
      Tendsto (fun ρ : ℝ => eInftySup .d3 ρ / ρ ^ (5 / 3 : ℝ)) (𝓝[>] 0) (𝓝 K3) :=
  ⟨tendsto_of_bounds fun ε hε => (eInfty_bounds_sharp ε hε).mono fun _ h => ⟨h.1, h.2.1.trans h.2.2⟩,
    tendsto_of_bounds fun ε hε => (eInfty_bounds_sharp ε hε).mono fun _ h => ⟨h.1.trans h.2.1, h.2.2⟩⟩

end HubbardTexture
