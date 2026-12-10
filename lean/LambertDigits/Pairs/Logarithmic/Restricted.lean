import LambertDigits.Arithmetic.Model.MinusCollisionClosure
import LambertDigits.Probability.Coupling.FiniteContracts
import LambertDigits.Probability.Coupling.Budget
import LambertDigits.Probability.Coupling.Projection
import LambertDigits.Sieve.SmallAtomsProof
import LambertDigits.Foundations.Canonical.Arithmetic_Model.DivisorDensityClosure

/-! # Restricted collision averages for both omega signs

Existing geometry, entropy budget, finite intensity balance and pair
transfer are already η-parametrized. This module adds only their limit
conclusions. Neither an upper pair theorem nor a correlation import is used.
The endpoints concern averages over the word set restricted in advance,
not an individual scale.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Pairs.Logarithmic

open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- The existing finite plus-intensity balance at every fixed η. -/
theorem model_intensity_restricted_plus (η : ℝ) (hη0 : 0 < η)
    (hηhalf : η ≤ 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        1 - ε ≤ (kernelField Y η (goodClass Y) K).b := by
  have hc := (tendsto_order.mp
    (central_normalization_tendsto η hη0 (by linarith))).1
      (1 - ε / 4) (by linarith)
  have hr := (tendsto_order.mp normalization_tendsto).2 2 (by norm_num)
  have hb := badClassMass_tendsto.eventually
    (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 8))
  have ht := poissonTailRate_tendsto.eventually
    (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 8))
  obtain ⟨Yd, hYd⟩ := deletion_mass_threshold_half η hη0 hηhalf
    (ε / 4) (by linarith)
  have hd : ∀ᶠ Y : ℝ in atTop, deletionMass Y η ≤ ε / 4 :=
    eventually_atTop.mpr ⟨Yd, hYd⟩
  have hall : ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        1 - ε ≤ (kernelField Y η (goodClass Y) K).b := by
    filter_upwards [hc, hr, hb, ht, hd, eventually_poissonTailCut_lower,
      eventually_x0_lt_ell, lambda_tendsto.eventually_ge_atTop 1,
      nu_tendsto.eventually_ge_atTop 1]
      with Y hcY hrY hbY htY hdY hsmall hm hlam hnu
    intro K
    have hdQ : ∀ d ∈ words Y η, d ∣ Q Y := by
      intro d hdword
      apply dvd_Q_of_le_D_sq hlam hnu (dilations_pos hdword)
      exact (dilations_le hdword).trans
        (le_self_pow (Nat.succ_le_of_lt (D_pos Y)) (by decide : (2 : ℕ) ≠ 0))
    have hr2 : (I Y η : ℝ) / J Y η ≤ 2 := by
      rw [normalization_eq Y η hη0 (by linarith) hm]
      exact hrY.le
    have hbadcost := mul_le_mul hr2 hbY (badClassMass_nonneg Y)
      (by norm_num : (0 : ℝ) ≤ 2)
    have htailcost := mul_le_mul hr2 htY (poissonTailRate_nonneg Y)
      (by norm_num : (0 : ℝ) ≤ 2)
    have hlower := intensity_lower_value_finite Y η K hdQ hsmall.1
      (poissonTailRate Y) (poissonTailRate_nonneg Y) (fun s i => by
        simpa only [poissonTailCut] using model_coupling_poisson_tail Y s (K s) i)
    linarith
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp hall
  exact ⟨max 1 Y₁, le_max_left _ _, fun Y hY =>
    hY₁ Y ((le_max_right _ _).trans hY)⟩

/-- The existing pointwise boundary majorant holds on every nearby-word average. -/
theorem collision_boundary_restricted_tendsto (η : ℝ) (hη0 : 0 < η)
    (hηhalf : η ≤ 1 / 2) :
    Tendsto (fun Y => collisionBoundaryMean Y η) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ collisionBoundaryMajorant_tendsto
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
    exact collisionBoundaryMean_nonneg hY η
  · filter_upwards [eventually_ge_atTop (5 : ℝ),
      lambda_tendsto.eventually_ge_atTop 18,
      lambda_sq_div_Y_tendsto.eventually
        (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with Y hY hlambda hratio
    have hY0 : 0 < Y := by linarith
    have hL : (LPrime Y : ℝ) + 1 ≤ Y := by
      have hh := (div_le_iff₀ hY0).mp hratio
      linarith [LPrime_add_one_le_two_lambda_sq hlambda]
    have hM : (0 : ℝ) < M Y η := by
      exact_mod_cast M_pos Y hη0 (show η ≤ 1 by linarith)
    unfold collisionBoundaryMean
    apply (div_le_iff₀ hM).mpr
    calc
      _ ≤ ∑ d ∈ words Y η, collisionBoundaryMajorant Y := by
        apply sum_le_sum
        intro d hd
        have hdhalf : d ∈ words Y (1 / 2) := by
          rw [words_half_eq_full]
          exact dilations_subset_half (D Y) hηhalf hd
        have hscale := half_dilation_scale_bounds hY0.le hdhalf
        exact collisionBoundary_le_majorant hY hlambda hscale.1 hscale.2 hL
      _ = _ := by simp only [sum_const, nsmul_eq_mul, M]; ring

private theorem model_pairs_restricted_plus (η : ℝ) (hη0 : 0 < η)
    (hηhalf : η ≤ 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        1 - ε ≤ (kernelField Y η (goodClass Y) K).Ptwo / J Y η := by
  obtain ⟨delta, hd, Yk, hYk, hk⟩ :=
    LambertDigits.Arithmetic.Model.model_collision_threshold_with_intensity
      LambertDigits.Probability.Coupling.core_collision_contract LambertDigits.Probability.Coupling.core_budget_contract
      LambertDigits.Probability.Coupling.core_projection_contract divisor_density_lemma_a5 η hη0 hηhalf ε hε
  obtain ⟨Yb, hYb, hb⟩ :=
    model_intensity_restricted_plus η hη0 hηhalf delta hd
  refine ⟨max Yk Yb, hYk.trans (le_max_left _ _), ?_⟩
  intro Y hY K
  exact hk Y ((le_max_left _ _).trans hY) (goodClass Y) K
    (hb Y ((le_max_right _ _).trans hY) K)

private theorem model_pairs_restricted_minus (η : ℝ) (hη0 : 0 < η)
    (hηhalf : η ≤ 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        1 - ε ≤ (MinusArray.kernelField Y η (goodClass Y) K).Ptwo / J Y η := by
  obtain ⟨delta, hd, Yk, hYk, hk⟩ :=
    MinusArray.model_collision_threshold_with_intensity
      LambertDigits.Probability.Coupling.core_collision_contract LambertDigits.Probability.Coupling.core_budget_contract
      LambertDigits.Probability.Coupling.core_projection_contract divisor_density_lemma_a5 η hη0 hηhalf ε hε
  obtain ⟨Yb, hYb, hb⟩ :=
    MinusArray.model_intensity_lower_value_threshold_eta η hη0 hηhalf delta hd
  refine ⟨max Yk Yb, hYk.trans (le_max_left _ _), ?_⟩
  intro Y hY K
  exact hk Y ((le_max_left _ _).trans hY) (goodClass Y) K
    (hb Y ((le_max_right _ _).trans hY) K)

/-- Joint assembly of the two existing arithmetic pair transfers.
The premises concern the concrete finite model and are not assumed
arithmetic average or cumulative lower bounds. -/
private theorem collision_mean_from_model
    (η : ℝ) (hη0 : 0 < η) (hηhalf : η ≤ 1 / 2)
    (C : ℝ → ℝ) (hC : ∀ u : ℝ, 0 ≤ u → 0 ≤ C u)
    (Ptwo : (Y : ℝ) → (∀ s : Fin (Q Y), ModelCoupling Y s) → ℝ)
    (hmodell : ∀ ε : ℝ, 0 < ε →
      ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
        ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
          1 - ε ≤ Ptwo Y K / J Y η)
    (htransfer : ∀ (Y : ℝ) (K : ∀ s : Fin (Q Y), ModelCoupling Y s),
      0 < I Y η → 4 * (Q Y : ℝ) ≤ N Y →
      (∀ d ∈ words Y η, d ∣ Q Y) →
      (∀ d ∈ words Y η, d ≤ P Y) →
      (∀ d ∈ words Y η, ∀ p : ℕ,
        p.Prime → p ≤ P Y → p ∣ Q Y / d) →
      (P Y : ℝ) ≤ windowUpper Y →
      Ptwo Y K / I Y η ≤
        2 * (1 + 4 * Q Y / N Y) *
          ((∑ d ∈ words Y η, C (N Y / d)) / M Y η
            + collisionBoundaryMean Y η) + pairCouplingErrorSharp Y) :
    ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧
      ∀ Y : ℝ, Y₀ ≤ Y → 1 / 2 - ε ≤
        (∑ d ∈ words Y η, C (N Y / d)) / M Y η := by
  intro ε hε
  let delta : ℝ := min (1 / 4) (ε / 4)
  have hd : 0 < delta := lt_min (by norm_num) (by positivity)
  have hd4 : delta ≤ 1 / 4 := min_le_left _ _
  have hdε : 4 * delta ≤ ε := by
    have hh := min_le_right (1 / 4 : ℝ) (ε / 4)
    dsimp [delta]
    linarith
  obtain ⟨YM, hYM, hModel⟩ :=
    LambertDigits.Sieve.model_lemma26_of_small_atoms LambertDigits.Sieve.small_atoms_uniform
  obtain ⟨YK, hYK, hk⟩ := hmodell delta hd
  have hratio := normalization_tendsto.eventually
    (ge_mem_nhds (show (1 : ℝ) < 1 + delta by linarith))
  have hq := (Q_div_N_tendsto.const_mul 4).eventually
    (ge_mem_nhds (show (4 : ℝ) * 0 < delta by simpa using hd))
  have hboundary := (collision_boundary_restricted_tendsto η hη0 hηhalf).eventually
    (ge_mem_nhds hd)
  have hcoupling := pair_coupling_error_sharp_tendsto.eventually (ge_mem_nhds hd)
  have hall : ∀ᶠ Y : ℝ in atTop, 1 / 2 - ε ≤
      (∑ d ∈ words Y η, C (N Y / d)) / M Y η := by
    filter_upwards [eventually_ge_atTop YM, eventually_ge_atTop YK,
      eventually_ge_atTop (1 : ℝ), hratio, hq, hboundary, hcoupling,
      eventually_x0_lt_ell, eventually_four_Q_le_N,
      lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
      eventually_p_le_window_upper]
      with Y hMY hKY hY hn hqY hbY heY hx hN hlam hnu hPU
    let K : ∀ s : Fin (Q Y), ModelCoupling Y s :=
      fun s => Classical.choice (hModel Y hMY s)
    have hJ : 0 < J Y η := J_pos Y hη0 (by linarith) hx
    have hJI : J Y η ≤ I Y η := by
      unfold J I
      apply Nat.mul_le_mul_left
      unfold LPrime
      omega
    have hI : 0 < I Y η := hJ.trans_le hJI
    have hIJ : (I Y η : ℝ) / J Y η ≤ 1 + delta := by
      rw [normalization_eq Y η hη0 (by linarith) hx]
      exact hn
    have hp := collision_incidence_lower_value
      (by exact_mod_cast hI) (by exact_mod_cast hJ) hd.le hd4 (hk Y hKY K) hIJ
    have hdsq : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
    have hdQ : ∀ d ∈ words Y η, d ∣ Q Y := by
      intro d hw
      exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hw)
        ((dilations_le hw).trans hdsq)
    have hdP : ∀ d ∈ words Y η, d ≤ P Y := by
      intro d hw
      exact (dilations_le hw).trans (hdsq.trans (D_sq_le_P hlam hnu))
    have hcover : ∀ d ∈ words Y η, ∀ p : ℕ,
        p.Prime → p ≤ P Y → p ∣ Q Y / d := by
      intro d hw p hp hpP
      exact prime_dvd_Q_div hlam hnu (dilations_pos hw)
        (dilations_le hw) (Nat.mem_primesLE.mpr ⟨hpP, hp⟩)
    have ht := htransfer Y K hI hN hdQ hdP hcover hPU
    have hc : 0 ≤ (∑ d ∈ words Y η, C (N Y / d)) / M Y η := by
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact sum_nonneg (fun d _ => hC _
        (div_nonneg (N_pos (by linarith)).le (Nat.cast_nonneg d)))
    have hb := collisionBoundaryMean_nonneg (show 0 ≤ Y by linarith) η
    have hq0 : 0 ≤ 4 * (Q Y : ℝ) / N Y :=
      div_nonneg (by positivity) (N_pos (by linarith)).le
    have hqbound : 4 * (Q Y : ℝ) / N Y ≤ delta := by
      simpa only [mul_div_assoc] using hqY
    have hl := collision_mean_lower_value_algebra hd.le hd4 hp ht hc hb
      hbY hq0 hqbound heY
    linarith
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp hall
  exact ⟨max 1 Y₁, le_max_left _ _, fun Y hY =>
    hY₁ Y ((le_max_right _ _).trans hY)⟩

/-- Proposition,.11: the nearby plus-word family restricted in advance.
-/
theorem collision_mean_restricted_plus (η : ℝ) (hη0 : 0 < η)
    (hη4 : η < 1 / 4) :
    ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧
      ∀ Y : ℝ, Y₀ ≤ Y → 1 / 2 - ε ≤ dilationCollisionMean Y η := by
  have hηhalf : η ≤ 1 / 2 := by linarith
  apply collision_mean_from_model η hη0 hηhalf Cplus
    (fun _ hu => Cplus_nonneg hu)
    (fun Y K => (kernelField Y η (goodClass Y) K).Ptwo)
    (model_pairs_restricted_plus η hη0 hηhalf)
  intro Y K hI hN hdQ hdP hcover hPU
  exact kernel_field_ptwo_transfer_normalized_sharp Y η K hI hN hdQ hdP hcover hPU

/-- Proposition,.11: the same nearby-word family for n−ω(n).
-/
theorem collision_mean_restricted_minus (η : ℝ) (hη0 : 0 < η)
    (hη4 : η < 1 / 4) :
    ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧
      ∀ Y : ℝ, Y₀ ≤ Y → 1 / 2 - ε ≤ MinusArray.dilationCollisionMean Y η := by
  have hηhalf : η ≤ 1 / 2 := by linarith
  apply collision_mean_from_model η hη0 hηhalf Cminus
    (fun _ hu => Cminus_nonneg hu)
    (fun Y K => (MinusArray.kernelField Y η (goodClass Y) K).Ptwo)
    (model_pairs_restricted_minus η hη0 hηhalf)
  intro Y K hI hN hdQ hdP hcover hPU
  exact MinusArray.kernel_field_ptwo_transfer_normalized Y η K hI hN hdQ hdP hcover hPU

#print axioms model_intensity_restricted_plus
#print axioms collision_boundary_restricted_tendsto
#print axioms collision_mean_restricted_plus
#print axioms collision_mean_restricted_minus

end LambertDigits.Pairs.Logarithmic
