-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Main.Kinetic
public import HubbardDoping.Main.Phases
import Mathlib

/-! # Two phases with the sharp constant in three dimensions

The states of almost minimal energy split into cells with almost no singlets and cells with almost the maximal number of
singlets. The fraction `p` of the first kind enters the lower bound for the energy, now with the constant `K_3` of free
fermions. The set `Ω` in the kinetic bound consists of the sites where the reading of the singlet density is small. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardDoping HubbardDoping.Body
open HubbardDoping.Weyl (weylK)
open scoped BigOperators

/-- **The kinetic energy for a fixed `m`.** Here `μ = m R⁻²`, and `hkin` is the sharp bound for this `μ`. The set `Ω`
consists of the sites with a reading below `η₁`. Outside of it there are few holes because of `hS`, and its volume is
bounded with `hdef`. -/
theorem kinetic_fixed_m {D L l n : ℕ} [NeZero L] {J R a m ζ η η₁ p h N g Q₀ : ℝ} (hR : 0 < R) (hJ : 0 < J)
    (hJR : J * (R ^ D * R ^ 2) = 1) (hη₁ : 0 < η₁) (hη₁a : η₁ < a) (hm : 0 < m) (hζ : 0 < ζ) (hζm : ζ ≤ m)
    (hg : 0 ≤ g) (hQ₀ : 0 ≤ Q₀)
    (hkin : ∀ (Ω : Finset (Site D L)) (ψ : TJConf (Site D L) → ℂ),
      (m / R ^ 2 - ζ * (1 / R) ^ 2) * ∑ x, vacProb x ψ -
          (1 + ζ) * g * (m / R ^ 2) ^ (1 + (D : ℝ) / 2) * Ω.card * nsq ψ ≤
        kin (stdSign _) (torusGraph D L) ψ + Q₀ * (1 / R) ^ 2 * ∑ x ∈ Ωᶜ, vacProb x ψ)
    (Ψ : Fin n → TJConf (Site D L) → ℂ) (r : Fin n → (Fin D → Fin (L + 1)) → ℝ) (hr : ∀ ω i, 0 ≤ r ω i)
    (hV : h ≤ ∑ ω, ∑ x, vacProb x (Ψ ω))
    (hS : (∑ ω, ∑ x, vacProb x (Ψ ω) * r ω (torCell l x)) ≤ η * (R ^ 2 * (J * N)))
    (hdef : (∑ ω, ∑ x : Site D L, max 0 (a - r ω (torCell l x)) * nsq (Ψ ω)) ≤ (a * p + η) * N) :
    (m - ζ) * (h / R ^ 2) - (1 + ζ) * (g * m ^ (1 + (D : ℝ) / 2) / (a - η₁)) * ((a * p + η) * (J * N)) ≤
      (∑ ω, kin (stdSign _) (torusGraph D L) (Ψ ω)) + Q₀ / η₁ * η * (J * N) := by
  classical
  have hb : 0 < a - η₁ := by linarith
  obtain ⟨G, hG⟩ : ∃ G, G = g * m ^ (1 + (D : ℝ) / 2) / (a - η₁) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hGb : g * m ^ (1 + (D : ℝ) / 2) = G * (a - η₁) := by rw [hG]; field_simp
  have hone : ∀ ω, (m - ζ) / R ^ 2 * (∑ x, vacProb x (Ψ ω)) -
      (1 + ζ) * (G * J) * (∑ x : Site D L, max 0 (a - r ω (torCell l x)) * nsq (Ψ ω)) ≤
      kin (stdSign _) (torusGraph D L) (Ψ ω) +
        Q₀ / η₁ / R ^ 2 * ∑ x, vacProb x (Ψ ω) * r ω (torCell l x) := by
    intro ω
    obtain ⟨Ω, hΩ⟩ : ∃ Ω : Finset (Site D L), Ω = Finset.univ.filter fun x => r ω (torCell l x) < η₁ := ⟨_, rfl⟩
    have h1 := hkin Ω (Ψ ω)
    rw [PhasesAux.scaled_rpow hm hR hJR] at h1
    have hv : ∀ x, 0 ≤ vacProb x (Ψ ω) := Split.vacProb_nonneg (Ψ ω)
    -- the volume of `Ω`
    have h2 : (Ω.card : ℝ) * (a - η₁) ≤ ∑ x : Site D L, max 0 (a - r ω (torCell l x)) := by
      calc (Ω.card : ℝ) * (a - η₁) = ∑ _x ∈ Ω, (a - η₁) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Ω, max 0 (a - r ω (torCell l x)) := Finset.sum_le_sum fun x hx => by
            rw [hΩ, Finset.mem_filter] at hx
            exact le_max_of_le_right (by linarith [hx.2])
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => le_max_left _ _
    -- the holes outside of `Ω`
    have h3 : ∑ x ∈ Ωᶜ, vacProb x (Ψ ω) ≤ 1 / η₁ * ∑ x, vacProb x (Ψ ω) * r ω (torCell l x) := by
      calc ∑ x ∈ Ωᶜ, vacProb x (Ψ ω) ≤ ∑ x ∈ Ωᶜ, 1 / η₁ * (vacProb x (Ψ ω) * r ω (torCell l x)) :=
            Finset.sum_le_sum fun x hx => by
              have hx' : η₁ ≤ r ω (torCell l x) := by
                rw [Finset.mem_compl, hΩ, Finset.mem_filter] at hx
                by_contra hcon
                exact hx ⟨Finset.mem_univ _, not_le.mp hcon⟩
              rw [one_div, inv_mul_eq_div, le_div_iff₀ hη₁]
              exact mul_le_mul_of_nonneg_left hx' (hv x)
        _ ≤ ∑ x, 1 / η₁ * (vacProb x (Ψ ω) * r ω (torCell l x)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
              mul_nonneg (by positivity) (mul_nonneg (hv x) (hr ω _))
        _ = _ := by rw [Finset.mul_sum]
    have h4 : (1 + ζ) * g * (m ^ (1 + (D : ℝ) / 2) * J) * Ω.card * nsq (Ψ ω) ≤
        (1 + ζ) * (G * J) * ∑ x : Site D L, max 0 (a - r ω (torCell l x)) * nsq (Ψ ω) := by
      have hn := nsq_nonneg (Ψ ω)
      calc (1 + ζ) * g * (m ^ (1 + (D : ℝ) / 2) * J) * Ω.card * nsq (Ψ ω)
          = (1 + ζ) * (g * m ^ (1 + (D : ℝ) / 2)) * J * Ω.card * nsq (Ψ ω) := by ring
        _ = (1 + ζ) * (G * J) * ((Ω.card * (a - η₁)) * nsq (Ψ ω)) := by rw [hGb]; ring
        _ ≤ (1 + ζ) * (G * J) * ((∑ x : Site D L, max 0 (a - r ω (torCell l x))) * nsq (Ψ ω)) := by gcongr
        _ = _ := by rw [Finset.sum_mul]
    have h5 : Q₀ * (1 / R) ^ 2 * ∑ x ∈ Ωᶜ, vacProb x (Ψ ω) ≤
        Q₀ / η₁ / R ^ 2 * ∑ x, vacProb x (Ψ ω) * r ω (torCell l x) := by
      calc _ ≤ Q₀ * (1 / R) ^ 2 * (1 / η₁ * ∑ x, vacProb x (Ψ ω) * r ω (torCell l x)) := by gcongr
        _ = _ := by ring
    have h7 : m / R ^ 2 - ζ * (1 / R) ^ 2 = (m - ζ) / R ^ 2 := by field_simp
    rw [h7] at h1
    linarith
  have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hone ω
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have k1 : (m - ζ) * (h / R ^ 2) ≤ (m - ζ) / R ^ 2 * ∑ ω, ∑ x, vacProb x (Ψ ω) := by
    have h0 : 0 ≤ (m - ζ) / R ^ 2 := div_nonneg (by linarith) (by positivity)
    calc (m - ζ) * (h / R ^ 2) = (m - ζ) / R ^ 2 * h := by ring
      _ ≤ _ := by gcongr
  have k2 : (1 + ζ) * (G * J) * ∑ ω, ∑ x : Site D L, max 0 (a - r ω (torCell l x)) * nsq (Ψ ω) ≤
      (1 + ζ) * G * ((a * p + η) * (J * N)) := by
    calc _ ≤ (1 + ζ) * (G * J) * ((a * p + η) * N) := by gcongr
      _ = _ := by ring
  have k3 : Q₀ / η₁ / R ^ 2 * ∑ ω, ∑ x, vacProb x (Ψ ω) * r ω (torCell l x) ≤ Q₀ / η₁ * η * (J * N) := by
    calc _ ≤ Q₀ / η₁ / R ^ 2 * (η * (R ^ 2 * (J * N))) := by gcongr
      _ = _ := by field_simp
  rw [← hG]
  linarith

/-- The best `m` for the fraction `p` is `(6 π² c / p)^{2/3}`, and these values stay in a compact set. The maximum of
`m c - L_{1,3} m^{5/2} p` is `K_3 (c / p)^{2/3} c`. -/
lemma best_m {c pmin : ℝ} (hc : 0 < c) (hp0 : 0 < pmin) : ∃ m₁ m₂ : ℝ, 0 < m₁ ∧ 0 < m₂ ∧
    ∀ p : ℝ, pmin ≤ p → p ≤ 1 → ∃ m : ℝ, m₁ ≤ m ∧ m ≤ m₂ ∧
      weylK 3 * (c / p) ^ (2 / 3 : ℝ) * c = m * c - L13 * m ^ (5 / 2 : ℝ) * p := by
  have hπ := Real.pi_pos
  refine ⟨(6 * Real.pi ^ 2 * c) ^ (2 / 3 : ℝ), (6 * Real.pi ^ 2 * (c / pmin)) ^ (2 / 3 : ℝ), by positivity,
    by positivity, fun p hp hp1 => ⟨(6 * Real.pi ^ 2 * (c / p)) ^ (2 / 3 : ℝ), ?_, ?_, ?_⟩⟩
  · have hpp : 0 < p := hp0.trans_le hp
    gcongr
    rw [le_div_iff₀ hpp]
    nlinarith
  · have hpp : 0 < p := hp0.trans_le hp
    gcongr
  · have hpp : 0 < p := hp0.trans_le hp
    have hy : 0 < 6 * Real.pi ^ 2 * (c / p) := by positivity
    obtain ⟨m, hm⟩ : ∃ m, m = (6 * Real.pi ^ 2 * (c / p)) ^ (2 / 3 : ℝ) := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have h1 : m ^ (5 / 2 : ℝ) = m * (6 * Real.pi ^ 2 * (c / p)) := by
      have h2 : m ^ (3 / 2 : ℝ) = 6 * Real.pi ^ 2 * (c / p) := by
        rw [hm, ← Real.rpow_mul hy.le]
        norm_num
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hm0, Real.rpow_one, h2]
    have h3 : weylK 3 * (c / p) ^ (2 / 3 : ℝ) = 3 / 5 * m := by
      rw [HubbardDoping.Weyl.weylK_three, hm,
        Real.mul_rpow (x := 6 * Real.pi ^ 2) (y := c / p) (by positivity) (by positivity)]
      ring
    rw [← hm, h1, h3]
    unfold L13
    field_simp
    ring

/-- The loss in the kinetic bound is a factor `1 + ζ`. -/
lemma loss_le {ζ a g : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (ha : 0 < a) (hg : 0 ≤ g) :
    (1 + ζ / 4) * (g / (a - a * ζ / 4)) ≤ (1 + ζ) * (g / a) := by
  have h1 : 0 < 1 - ζ / 4 := by linarith
  have e : (1 + ζ / 4) * (g / (a - a * ζ / 4)) = (1 + ζ / 4) / (1 - ζ / 4) * (g / a) := by
    rw [show a - a * ζ / 4 = a * (1 - ζ / 4) by ring]
    field_simp
  have h2 : (1 + ζ / 4) / (1 - ζ / 4) ≤ 1 + ζ := by
    rw [div_le_iff₀ h1]
    nlinarith
  rw [e]
  gcongr

/-- The sharp kinetic bound with the exponent in the form `1 + d / 2`. -/
lemma kinetic_sharp_dim (M₀ ζ : ℝ) (hM : 1 ≤ M₀) (hζ : 0 < ζ) (hζ' : ζ < 1) :
    ∃ ε₀ C₁ Q₀ : ℝ, 0 < ε₀ ∧ 0 < C₁ ∧ 0 < Q₀ ∧ ∀ (ε : ℝ) (L : ℕ) [NeZero L] (μ : ℝ)
      (Ω : Finset (Site Dim.d3.toNat L)) (ψ : TJConf (Site Dim.d3.toNat L) → ℂ),
      0 < ε → ε ≤ ε₀ → C₁ / ε ≤ L → 0 < μ → μ ≤ M₀ * ε ^ 2 →
      (μ - ζ * ε ^ 2) * ∑ x, vacProb x ψ -
          (1 + ζ) * L13 * μ ^ (1 + ((Dim.d3.toNat : ℕ) : ℝ) / 2) * Ω.card * nsq ψ ≤
        kin (stdSign _) (torusGraph Dim.d3.toNat L) ψ + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, vacProb x ψ := by
  have e : 1 + ((Dim.d3.toNat : ℕ) : ℝ) / 2 = 5 / 2 := by norm_num [Dim.toNat]
  rw [e]
  exact kinetic_sharp M₀ ζ hM hζ hζ'

/-- The splitting into two phases together with the sharp lower bound for the energy in terms of the fraction `p`. -/
theorem phase_lower_sharp (c η : ℝ) (hc : 0 < c) (hc' : c < rhoStar .d3) (hη : 0 < η) :
    ∃ R₀ M₀ δ₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧ 0 < δ₀ ∧
      ∀ (L : ℕ) [NeZero L] (U : ℝ) (h n : ℕ) (Φ : Fin n → TJConf (Site Dim.d3.toNat L) → ℂ) (k : Fin n → ℕ),
        IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR .d3 U → M₀ * polaronR .d3 U ≤ L →
        h ≤ torusSites .d3 L → |holeDensity .d3 L h * polaronR .d3 U ^ Dim.d3.toReal - c| ≤ δ₀ →
        (∀ ω, SuppOn (fun η => (holes η).card = h + k ω) (Φ ω)) → ∑ ω, nsq (Φ ω) = 1 →
        (∑ ω, qf (tjMat (stdSign _) (torusGraph Dim.d3.toNat L) (exchangeJ U)) (Φ ω)) ≤
          ∑ ω, eTJ (torusGraph Dim.d3.toNat L) (exchangeJ U) (h + k ω) * nsq (Φ ω) +
            δ₀ * exchangeJ U * (L : ℝ) ^ Dim.d3.toNat →
        (∑ ω, (qf (tjMat (stdSign _) (torusGraph Dim.d3.toNat L) (exchangeJ U)) (Φ ω) +
            2 * Dim.d3.toNat * k ω * nsq (Φ ω))) ≤
          eTJ (torusGraph Dim.d3.toNat L) (exchangeJ U) h + δ₀ * exchangeJ U * (L : ℝ) ^ Dim.d3.toNat →
        (∑ ω, k ω * nsq (Φ ω)) ≤ δ₀ * h →
        ∃ (l n' : ℕ) (Ψ : Fin n' → TJConf (Site Dim.d3.toNat L) → ℂ)
          (low : Fin n' → Finset (Fin Dim.d3.toNat → Fin (L + 1))) (p : ℝ),
          1 / η ≤ l ∧ (l : ℝ) ≤ η * L ∧ 0 < p ∧ p ≤ 1 ∧
          weylK 3 * (c / p) ^ (2 / 3 : ℝ) + exchangeDensity Dim.d3.toNat * p / c ≤
            polaronR .d3 U ^ 2 * torusY .d3 L U h / h + η ∧
          IsPhaseSplit Dim.d3.toNat L l η p Ψ low ∧
          ∀ (x : Site Dim.d3.toNat L) (W : Window Dim.d3.toNat) (σ τ : W → Fin 2),
            (Function.Injective fun i : W => toTorus L i.1) → (W.card : ℝ) ≤ 1 / η →
            ‖∑ ω, windowMat (Ψ ω) x W σ τ - ∑ ω, windowMat (Φ ω) x W σ τ‖ ≤ η := by
  have ha := (exchange_density_tendsto Dim.d3.toNat (by decide)).2
  have hκ := (rhoStar_pos .d3 ha).2
  -- the upper bound for the energy, and the splitting with its readings
  obtain ⟨Ru, Mu, δu, hRu, hMu, hδu, Hup⟩ := torusY_upper .d3 c 1 hc hc' one_pos
  obtain ⟨pmin, hpmin, Hcore⟩ := PhasesAux.split_core .d3 (2 * (kappa .d3 + 1)) c (by linarith) hc
  obtain ⟨m₁, m₂, hm₁, hm₂, Hm⟩ := best_m hc hpmin
  -- the parameters
  have hL13 : 0 < L13 := by unfold L13; have := Real.pi_pos; positivity
  obtain ⟨g₂, hg₂⟩ : ∃ g, g = L13 * m₂ ^ (5 / 2 : ℝ) := ⟨_, rfl⟩
  have hg₂0 : 0 < g₂ := by rw [hg₂]; positivity
  obtain ⟨ζ, hζ, hζ1, hζm, hζs⟩ : ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧ ζ ≤ m₁ ∧ ζ * (c + g₂) ≤ c * η / 2 := by
    refine ⟨min 1 (min m₁ (c * η / 2 / (c + g₂))), by positivity,
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε₀, C₁, Q₀, hε₀, hC₁, hQ₀, Hkin⟩ :=
    kinetic_sharp_dim (max 1 m₂) (ζ / 4) (le_max_left _ _) (by positivity) (by linarith)
  obtain ⟨S, hS⟩ : ∃ S, S = m₂ + 2 * g₂ / exchangeDensity Dim.d3.toNat + 1 +
      2 * m₂ / exchangeDensity Dim.d3.toNat + (kappa .d3 + 1) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  obtain ⟨ξ', hξ', hξη', hξc', hξs'⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ η ∧ ξ ≤ c / 2 ∧ ξ * S ≤ c * η / 2 := by
    refine ⟨min η (min (c / 2) (c * η / 2 / S)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    rw [← le_div_iff₀ hS0]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η₁, hη₁⟩ : ∃ η₁, η₁ = exchangeDensity Dim.d3.toNat * ζ / 4 := ⟨_, rfl⟩
  have hη₁0 : 0 < η₁ := by rw [hη₁]; positivity
  have hη₁a : η₁ < exchangeDensity Dim.d3.toNat := by rw [hη₁]; nlinarith
  obtain ⟨ξ, hξ, hξe⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ξ + Q₀ / η₁ * ξ = ξ' :=
    ⟨ξ' / (1 + Q₀ / η₁), by positivity, by field_simp⟩
  have hq0 : 0 ≤ Q₀ / η₁ * ξ := by positivity
  have hξξ' : ξ ≤ ξ' := by linarith
  have hξη : ξ ≤ η := hξξ'.trans hξη'
  obtain ⟨Rc, δc, hRc, hδc, hδξ, hδc2, Hsplit⟩ := Hcore ξ hξ
  refine ⟨max (max Ru Rc) (1 / ε₀), max (max Mu 100) C₁, min δu δc,
    lt_of_lt_of_le hRu ((le_max_left _ _).trans (le_max_left _ _)),
    lt_of_lt_of_le hMu ((le_max_left _ _).trans (le_max_left _ _)), lt_min hδu hδc, ?_⟩
  intro L _ U h n Φ k hL hU hR hLR hhN hdens hsupp hn hE1 hE2 hk
  have hRp := Split.polaronR_pos .d3 hU
  have hJ := Split.exchangeJ_pos hU
  have hJR := Split.exchangeJ_mul .d3 hU
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hN : (0 : ℝ) < (L : ℝ) ^ Dim.d3.toNat := by positivity
  have hLu : Mu * polaronR .d3 U ≤ L :=
    le_trans (by gcongr; exact (le_max_left _ _).trans (le_max_left _ _)) hLR
  have hL100 : 100 * polaronR .d3 U ≤ L :=
    le_trans (by gcongr; exact (le_max_right _ _).trans (le_max_left _ _)) hLR
  have hLC : C₁ * polaronR .d3 U ≤ L := le_trans (by gcongr; exact le_max_right _ _) hLR
  have hRε : 1 / polaronR .d3 U ≤ ε₀ := by
    rw [div_le_iff₀ hRp]
    have := (le_max_right _ _).trans hR
    rwa [div_le_iff₀' hε₀] at this
  have hupper := Hup L U h hL hU (((le_max_left _ _).trans (le_max_left _ _)).trans hR) hLu hhN
    (hdens.trans (min_le_left _ _))
  have hdc := hdens.trans (min_le_right _ _)
  have hdens' : |(h : ℝ) * polaronR .d3 U ^ Dim.d3.toNat / (L : ℝ) ^ Dim.d3.toNat - c| ≤ δc := by
    have e : holeDensity .d3 L h * polaronR .d3 U ^ Dim.d3.toReal =
        (h : ℝ) * polaronR .d3 U ^ Dim.d3.toNat / (L : ℝ) ^ Dim.d3.toNat := by
      unfold holeDensity torusSites
      rw [Split.toReal_eq, Real.rpow_natCast]; push_cast; ring
    rwa [e] at hdc
  have hY : torusY .d3 L U h = eTJ (torusGraph Dim.d3.toNat L) (exchangeJ U) h +
      exchangeJ U * exMax (torusGraph Dim.d3.toNat L) + 2 * Dim.d3.toNat * h := by
    rw [torusY_eq .d3 L hL U h hhN, eTJ_zero _ _ hJ, Split.toReal_eq]
    unfold maxExchange exMax
    ring
  -- the energies in units of `J N`
  have hP : 0 < exchangeJ U * (L : ℝ) ^ Dim.d3.toNat := by positivity
  have hPN : exchangeJ U * (L : ℝ) ^ Dim.d3.toNat * (polaronR .d3 U ^ Dim.d3.toNat * polaronR .d3 U ^ 2) =
      (L : ℝ) ^ Dim.d3.toNat := by
    calc _ = exchangeJ U * (polaronR .d3 U ^ Dim.d3.toNat * polaronR .d3 U ^ 2) * (L : ℝ) ^ Dim.d3.toNat := by ring
      _ = _ := by rw [hJR, one_mul]
  obtain ⟨-, -, hh1, hhR⟩ := Split.hole_count hc hδc2 hN hRp hPN hdens'
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
  obtain ⟨X, hX⟩ : ∃ X, X = (h : ℝ) * polaronR .d3 U ^ Dim.d3.toNat / (L : ℝ) ^ Dim.d3.toNat := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  have hXP : (h : ℝ) / polaronR .d3 U ^ 2 = X * (exchangeJ U * (L : ℝ) ^ Dim.d3.toNat) := by
    have e : exchangeJ U = 1 / (polaronR .d3 U ^ Dim.d3.toNat * polaronR .d3 U ^ 2) := by
      rw [eq_div_iff (by positivity)]; exact hJR
    rw [hX, e]
    field_simp
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = polaronR .d3 U ^ 2 * torusY .d3 L U h / h := ⟨_, rfl⟩
  have hYZ : torusY .d3 L U h = X * Z * (exchangeJ U * (L : ℝ) ^ Dim.d3.toNat) := by
    calc torusY .d3 L U h = Z * (h / polaronR .d3 U ^ 2) := by rw [hZ]; field_simp
      _ = _ := by rw [hXP]; ring
  rw [← hZ] at hupper
  rw [← hX] at hdens'
  have hYup : torusY .d3 L U h ≤ 2 * (kappa .d3 + 1) * c * (exchangeJ U * (L : ℝ) ^ Dim.d3.toNat) := by
    have h1 : (h : ℝ) / polaronR .d3 U ^ 2 ≤ 2 * c * (exchangeJ U * (L : ℝ) ^ Dim.d3.toNat) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc torusY .d3 L U h = Z * (h / polaronR .d3 U ^ 2) := by rw [hZ]; field_simp
      _ ≤ (kappa .d3 + 1) * (h / polaronR .d3 U ^ 2) := by gcongr
      _ ≤ (kappa .d3 + 1) * (2 * c * (exchangeJ U * (L : ℝ) ^ Dim.d3.toNat)) := by gcongr
      _ = _ := by ring
  have hδJ : min δu δc * exchangeJ U * (L : ℝ) ^ Dim.d3.toNat ≤ δc * exchangeJ U * (L : ℝ) ^ Dim.d3.toNat := by
    gcongr
    exact min_le_right _ _
  obtain ⟨l, n', Ψ, r, low, p, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ :=
    Hsplit L U h n Φ k hL hU (((le_max_right _ _).trans (le_max_left _ _)).trans hR) hL100 hdc
      (by rw [hY] at hYup; linarith) hsupp hn (hE1.trans (by linarith)) (hE2.trans (by linarith))
      (hk.trans (by gcongr; exact min_le_right _ _))
  have hp0 : 0 < p := hpmin.trans_le b3
  obtain ⟨m, hm1, hm2, hleg⟩ := Hm p b3 b4
  have hm0 : 0 < m := hm₁.trans_le hm1
  -- the lower bound for the kinetic energy with this `m`
  have hK := kinetic_fixed_m hRp hJ hJR hη₁0 hη₁a hm0 (by positivity : 0 < ζ / 4)
    (by linarith : ζ / 4 ≤ m) hL13.le hQ₀.le
    (fun Ω ψ => Hkin (1 / polaronR .d3 U) L (m / polaronR .d3 U ^ 2) Ω ψ
      (by positivity) hRε (by rw [div_div_eq_mul_div, div_one]; exact hLC) (by positivity) (by
        have h2 : m / polaronR .d3 U ^ 2 ≤ m₂ / polaronR .d3 U ^ 2 := by gcongr
        have h3 : m₂ * (1 / polaronR .d3 U) ^ 2 = m₂ / polaronR .d3 U ^ 2 := by field_simp
        have h4 : m₂ * (1 / polaronR .d3 U) ^ 2 ≤ max 1 m₂ * (1 / polaronR .d3 U) ^ 2 := by
          gcongr
          exact le_max_right _ _
        linarith))
    Ψ r b7 b8 b9 b10
  rw [show 1 + ((Dim.d3.toNat : ℕ) : ℝ) / 2 = 5 / 2 by norm_num [Dim.toNat]] at hK
  obtain ⟨κΨ, hκΨ⟩ : ∃ κΨ, κΨ = (∑ ω, kin (stdSign _) (torusGraph Dim.d3.toNat L) (Ψ ω)) /
      (exchangeJ U * (L : ℝ) ^ Dim.d3.toNat) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κΨ := by
    rw [hκΨ]
    exact div_nonneg (Finset.sum_nonneg fun ω _ => Split.kin_nonneg _ _) hP.le
  have hκP : (∑ ω, kin (stdSign _) (torusGraph Dim.d3.toNat L) (Ψ ω)) =
      κΨ * (exchangeJ U * (L : ℝ) ^ Dim.d3.toNat) := by
    rw [hκΨ]; field_simp
  have hE : κΨ + exchangeDensity Dim.d3.toNat * p ≤ X * Z + ξ := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [← hY, hYZ, hκP] at b11
    linarith
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = L13 * m ^ (5 / 2 : ℝ) := ⟨_, rfl⟩
  have hg₀0 : 0 ≤ g₀ := by rw [hg₀]; positivity
  have hg₀2 : g₀ ≤ g₂ := by rw [hg₀, hg₂]; gcongr
  rw [← hg₀] at hK hleg
  have hK2 : (m - ζ / 4) * X - (1 + ζ / 4) * (g₀ / (exchangeDensity Dim.d3.toNat - η₁)) *
      (exchangeDensity Dim.d3.toNat * p + ξ) ≤ κΨ + Q₀ / η₁ * ξ := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [hXP, hκP] at hK
    linarith
  -- the losses are put into `ζ` and `ξ'`
  have hK3 : (m - ζ) * X - (1 + ζ) * (g₀ / exchangeDensity Dim.d3.toNat) *
      (exchangeDensity Dim.d3.toNat * p + ξ') ≤
        κΨ + Q₀ / η₁ * ξ + 2 * m / exchangeDensity Dim.d3.toNat * ξ' := by
    have s1 : (m - ζ) * X ≤ (m - ζ / 4) * X := by gcongr; linarith
    have s2 : (1 + ζ / 4) * (g₀ / (exchangeDensity Dim.d3.toNat - η₁)) ≤
        (1 + ζ) * (g₀ / exchangeDensity Dim.d3.toNat) := by
      rw [hη₁]
      exact loss_le hζ hζ1 ha hg₀0
    have s3 : (1 + ζ / 4) * (g₀ / (exchangeDensity Dim.d3.toNat - η₁)) * (exchangeDensity Dim.d3.toNat * p + ξ) ≤
        (1 + ζ) * (g₀ / exchangeDensity Dim.d3.toNat) * (exchangeDensity Dim.d3.toNat * p + ξ') := by
      gcongr
    have s4 : 0 ≤ 2 * m / exchangeDensity Dim.d3.toNat * ξ' := by positivity
    linarith
  have hfin := PhasesAux.final_arith ha hc hp0.le b4 hleg hm2 hg₀0 hg₀2 hζ hζ1 (hζm.trans hm1) hξ'
    (hδξ.trans hξξ') hξc' hdens' (by linarith) hupper (by linarith : 0 ≤ κΨ + Q₀ / η₁ * ξ) (by linarith) hK3 hζs
    (by rw [← hS]; exact hξs')
  refine ⟨l, n', Ψ, low, p, (one_div_le_one_div_of_le hξ hξη).trans b1, b2.trans (by gcongr), hp0, b4, ?_,
    PhasesAux.isPhaseSplit_mono hξη b5, fun x W σ τ hW hWc =>
      (b6 x W σ τ hW (hWc.trans (one_div_le_one_div_of_le hξ hξη))).trans hξη⟩
  rw [← hZ]
  exact hfin

end HubbardTexture
