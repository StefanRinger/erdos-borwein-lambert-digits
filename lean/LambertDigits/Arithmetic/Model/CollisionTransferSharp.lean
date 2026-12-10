import LambertDigits.Arithmetic.Model.PairReadLength
import LambertDigits.Arithmetic.Model.CollisionTransferRates

/-!
# Sharp arithmetic pair transfer with factor L′

The cellwise bound N_a ≤ L′ gives 0 ≤ Σ_a N_a(N_a−1) ≤ L′ I on
both sides of the actual coupling. A global comparison error thus
costs L′ I times its probability. After exact normalization,
L′(4/λ⁴ + restCapMass) remains, as in `eq:arith-pair-coupling-error`.
-/

noncomputable section
open Filter Finset Real
open scoped BigOperators Topology Classical

namespace LambertDigits.Arithmetic.Model.PaperArray
open PaperParameter
set_option backward.isDefEq.respectTransparency false

theorem model_coupling_pair_comparison_sharp (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    K.law.mean (fun nz => pairStatistic (modelListsPath Y η gut s nz)) ≤
      (∑ n ∈ probe Y, sampleWeight Y s n * pairStatistic (arithList Y η gut s n)) +
      (LPrime Y : ℝ) * I Y η * (4 / lambda Y ^ 4 +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) := by
  let R : ℝ := (LPrime Y : ℝ) * I Y η
  have hR : 0 ≤ R := by positivity
  have hh := K.law.mean_global_error_bounded
    (fun nz => pairStatistic (modelListsPath Y η gut s nz))
    (fun nz => pairStatistic (arithList Y η gut s nz.1))
    (fun nz => modelError Y nz ∨ remainderCapping Y nz.1) R
    (fun _ => pairStatistic_nonneg _) (model_lists_path_pair_statistic_le_read_length Y η gut s)
    (fun _ => pairStatistic_nonneg _) (fun nz => arith_list_pair_statistic_le_read_length Y η gut s nz.1)
    (fun nz hnz hgood => by
      have hrest : ∀ t ∈ candidates Y, ((nz.1 + t).primeFactors.filter
          (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y := by
        intro t ht
        by_contra h
        exact hgood (Or.inr ⟨t, ht, Nat.lt_of_not_ge h⟩)
      have hmodel : ∀ t : Offset Y, meanCount Y nz.1 t.val = nz.2 t := by
        intro t
        by_contra h
        exact hgood (Or.inl ⟨t, h⟩)
      congr 1
      funext i
      exact model_list_eq_arith_list Y η gut s K nz hnz hdQ hdP hcover hPU hrest hmodel i)
  have hu := K.law.event_mass_or_le (modelError Y) (fun nz => remainderCapping Y nz.1)
  have hm : K.law.eventMass (modelError Y) ≤ 4 / lambda Y ^ 4 := by
    have heq : K.law.eventMass (modelError Y) =
        ∑' nz : ℕ × (Offset Y → ℕ),
          if (∃ t : Offset Y, meanCount Y nz.1 t.val ≠ nz.2 t)
          then K.law.mass nz else 0 := by
      unfold DiscreteDistribution.eventMass modelError
      apply tsum_congr
      intro nz
      by_cases h : ∃ t : Offset Y, meanCount Y nz.1 t.val ≠ nz.2 t <;>
        simp only [h, if_true, if_false]
    rw [heq]
    exact K.error
  have hc : K.law.eventMass (fun nz => remainderCapping Y nz.1) =
      ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact model_coupling_mean_n Y s K
      (fun n => if remainderCapping Y n then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  have hg := model_coupling_mean_n_bounded Y s K
    (fun n => pairStatistic (arithList Y η gut s n)) R
    (fun _ => pairStatistic_nonneg _) (arith_list_pair_statistic_le_read_length Y η gut s)
  rw [hg] at hh
  rw [hc] at hu
  have hevents : K.law.eventMass (fun nz => modelError Y nz ∨ remainderCapping Y nz.1) ≤
      4 / lambda Y ^ 4 +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0) := by
    linarith
  have herr := mul_le_mul_of_nonneg_left hevents hR
  change _ ≤ _ + R * _
  linarith [le_abs_self (K.law.mean (fun nz => pairStatistic (modelListsPath Y η gut s nz)) -
    ∑ n ∈ probe Y, sampleWeight Y s n * pairStatistic (arithList Y η gut s n))]

/-- Restoring discarded incidences and excluded classes can only increase
the nonnegative arithmetic pair count. -/
theorem kernel_field_ptwo_le_source_sample_sharp (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (kernelField Y η (goodClass Y) K).Ptwo ≤
      (∑ n ∈ probe Y, totalWeight Y n *
        (2 * ∑ d ∈ words Y η,
          (intervalCollisionCount (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ))) +
      (LPrime Y : ℝ) * I Y η * (4 / lambda Y ^ 4 + restCapMass Y) := by
  change (modelField Y η (goodClass Y) K).Ptwo ≤ _
  rw [model_field_ptwo_eq]
  have hbound (s : Fin (Q Y)) :
      (∑ n ∈ probe Y, sampleWeight Y s n * pairStatistic (arithList Y η (goodClass Y) s n)) ≤
        ∑ n ∈ probe Y, sampleWeight Y s n *
          (2 * ∑ d ∈ words Y η,
            (intervalCollisionCount (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ)) := by
    exact sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left
      ((pairStatistic_mono (arith_list_subset_full Y η (goodClass Y) s n)).trans
        (full_arith_list_pair_statistic_le Y η s n)) (sample_weight_nonneg Y s n))
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ((∑ n ∈ probe Y, sampleWeight Y s n *
          (2 * ∑ d ∈ words Y η,
            (intervalCollisionCount (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ))) +
          (LPrime Y : ℝ) * I Y η * (4 / lambda Y ^ 4 +
            ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0))) := by
      apply sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      exact (model_coupling_pair_comparison_sharp Y η (goodClass Y) s (K s) hdQ hdP hcover hPU).trans
        (add_le_add (hbound s) le_rfl)
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      rw [class_mean_eq_assembly]
      congr 1
      simp only [← mul_assoc, ← sum_mul, initial_weight_sum, one_mul]
      congr 1
      calc
        _ = ((LPrime Y : ℝ) * I Y η) *
            ∑ s : Fin (Q Y), initialWeight Y s *
              ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0) := by
          simp only [mul_sum]
          apply sum_congr rfl
          intro s hs
          ring
        _ = _ := by
          rw [class_mean_eq_assembly]
          unfold restCapMass
          congr 1
          apply sum_congr rfl
          intro n hn
          congr 1
          by_cases h : ∃ t ∈ candidates Y, w Y <
            ((n + t).primeFactors.filter (fun p : ℕ => windowUpper Y < (p : ℝ))).card <;>
            simp only [remainderCapping, h, if_true, if_false]

theorem kernel_field_ptwo_transfer_finite_sharp (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (kernelField Y η (goodClass Y) K).Ptwo ≤
      2 * (LPrime Y : ℝ) * (1 + 4 * Q Y / N Y) *
        (∑ d ∈ words Y η, (Cplus (N Y / d) + collisionBoundary (N Y / d) (LPrime Y))) +
      (LPrime Y : ℝ) * I Y η * (4 / lambda Y ^ 4 + restCapMass Y) :=
  (kernel_field_ptwo_le_source_sample_sharp Y η K hdQ hdP hcover hPU).trans
    (add_le_add (sourceSample_pair_transfer Y η hN) le_rfl)

theorem kernel_field_ptwo_transfer_normalized_sharp (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hI : 0 < I Y η) (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (kernelField Y η (goodClass Y) K).Ptwo / I Y η ≤
      2 * (1 + 4 * Q Y / N Y) * (dilationCollisionMean Y η + collisionBoundaryMean Y η) +
        (LPrime Y : ℝ) * (4 / lambda Y ^ 4 + restCapMass Y) := by
  have hIr : (0 : ℝ) < I Y η := by exact_mod_cast hI
  have hM : M Y η ≠ 0 := by intro h; simp [I, h] at hI
  have hL : LPrime Y ≠ 0 := by
    intro h
    have hz : I Y η = 0 := by change M Y η * LPrime Y = 0; rw [h, Nat.mul_zero]
    omega
  have hMr : (M Y η : ℝ) ≠ 0 := by exact_mod_cast hM
  have hLr : (LPrime Y : ℝ) ≠ 0 := by exact_mod_cast hL
  apply (div_le_iff₀ hIr).mpr
  refine (kernel_field_ptwo_transfer_finite_sharp Y η K hN hdQ hdP hcover hPU).trans_eq ?_
  unfold dilationCollisionMean collisionBoundaryMean I
  rw [sum_add_distrib]
  push_cast
  field_simp
  <;> ring

/-- The normalized global pair error with the actual reading length. -/
def pairCouplingErrorSharp (Y : ℝ) : ℝ :=
  (LPrime Y : ℝ) * (4 / lambda Y ^ 4 + restCapMass Y)

theorem pair_coupling_error_sharp_nonneg (Y : ℝ) : 0 ≤ pairCouplingErrorSharp Y := by
  unfold pairCouplingErrorSharp
  exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) (restCapMass_nonneg Y))

/-- Once λ is large and the established remainder cutoff error satisfies
λ⁵·P ≤ 1, the concrete quadratic majorant already applies. -/
theorem pair_coupling_error_sharp_bound {Y : ℝ} (hlambda : 18 ≤ lambda Y)
    (hrest : lambda Y ^ 5 * restCapMass Y ≤ 1) :
    pairCouplingErrorSharp Y ≤ 10 / lambda Y ^ 2 := by
  have hlambda0 : 0 < lambda Y := by linarith
  have hlambda1 : 1 ≤ lambda Y := by linarith
  have hL : (LPrime Y : ℝ) ≤ 2 * lambda Y ^ 2 := by
    linarith [LPrime_add_one_le_two_lambda_sq hlambda]
  have hrest4 : lambda Y ^ 4 * restCapMass Y ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hlambda1 (by decide : 4 ≤ 5))
      (restCapMass_nonneg Y)).trans hrest
  have hcap : 2 * lambda Y ^ 2 * restCapMass Y ≤ 2 / lambda Y ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hlambda0)).mpr
    calc
      _ = 2 * (lambda Y ^ 4 * restCapMass Y) := by ring
      _ ≤ 2 := by linarith
  calc
    pairCouplingErrorSharp Y ≤
        (2 * lambda Y ^ 2) * (4 / lambda Y ^ 4 + restCapMass Y) :=
      mul_le_mul_of_nonneg_right hL (add_nonneg (by positivity) (restCapMass_nonneg Y))
    _ = 8 / lambda Y ^ 2 + 2 * lambda Y ^ 2 * restCapMass Y := by
      field_simp
      <;> ring
    _ ≤ 8 / lambda Y ^ 2 + 2 / lambda Y ^ 2 := add_le_add le_rfl hcap
    _ = 10 / lambda Y ^ 2 := by ring

theorem eventually_pair_coupling_error_sharp_le :
    ∀ᶠ Y : ℝ in atTop, pairCouplingErrorSharp Y ≤ 10 / lambda Y ^ 2 := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 18,
    lambda_five_mul_restCapMass_tendsto.eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with Y hlambda hrest
  exact pair_coupling_error_sharp_bound hlambda hrest

theorem pair_coupling_error_sharp_quadratic_threshold :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      pairCouplingErrorSharp Y ≤ 10 / lambda Y ^ 2 := by
  obtain ⟨Y0, hY0⟩ := eventually_atTop.1 eventually_pair_coupling_error_sharp_le
  refine ⟨max 1 Y0, le_max_left _ _, ?_⟩
  intro Y hY
  exact hY0 Y ((le_max_right _ _).trans hY)

theorem pair_coupling_error_sharp_tendsto :
    Tendsto pairCouplingErrorSharp atTop (𝓝 0) := by
  have hmajorant : Tendsto (fun Y : ℝ => 10 / lambda Y ^ 2) atTop (𝓝 0) := by
    have hh := ((tendsto_inv_atTop_zero.comp lambda_tendsto).pow 2).const_mul (10 : ℝ)
    simpa [Function.comp_def, div_eq_mul_inv] using hh
  exact squeeze_zero' (Eventually.of_forall pair_coupling_error_sharp_nonneg)
    eventually_pair_coupling_error_sharp_le hmajorant

theorem pair_coupling_error_sharp_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y → pairCouplingErrorSharp Y ≤ ε :=
  exception_rate_threshold pair_coupling_error_sharp_tendsto ε hε

/-- One real threshold controls boundary extension and the sharp pair error. -/
theorem collision_transfer_rates_threshold_sharp (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      collisionBoundaryMean Y (1 / 2) ≤ ε ∧ pairCouplingErrorSharp Y ≤ ε := by
  obtain ⟨YB, hYB, hB⟩ := exception_rate_threshold collisionBoundaryMean_half_tendsto ε hε
  obtain ⟨YC, hYC, hC⟩ := pair_coupling_error_sharp_threshold ε hε
  refine ⟨max YB YC, hYB.trans (le_max_left _ _), ?_⟩
  intro Y hY
  exact ⟨hB Y ((le_max_left _ _).trans hY), hC Y ((le_max_right _ _).trans hY)⟩

#print axioms model_coupling_pair_comparison_sharp
#print axioms kernel_field_ptwo_transfer_normalized_sharp
#print axioms pair_coupling_error_sharp_bound
#print axioms pair_coupling_error_sharp_tendsto
#print axioms collision_transfer_rates_threshold_sharp

end LambertDigits.Arithmetic.Model.PaperArray
