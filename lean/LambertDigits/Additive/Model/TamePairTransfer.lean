import LambertDigits.Additive.Model.TamePairLists

/-!
# Sharp pair transfer from the actual coupled f-model

The test is bounded by LPrime*I on both sides. Outside the coupling,
remainder-cap, and square errors, the lists agree. Deleted sources and
bad classes do not increase the positive pair count. The source statistic
remains exactly `C_f`.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

theorem model_coupling_pair_comparison_sharp {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (K : TameParameters.ModelCoupling C Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    K.law.mean (fun nz => pairStatistic (modelListsPath f C Y η (goodClass C Y) s nz)) ≤
      (∑ n ∈ probe Y, sampleWeight Y s n *
        pairStatistic (arithList f C Y η (goodClass C Y) s n)) +
      (TameParameters.LPrime C Y : ℝ) * TameParameters.I C Y η *
        (4 / lambda Y ^ 4 +
          (∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0)) +
          ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then 1 else 0)) := by
  let R : ℝ := (TameParameters.LPrime C Y : ℝ) * TameParameters.I C Y η
  have hR : 0 ≤ R := by positivity
  have hh := K.law.mean_global_error_bounded
    (fun nz => pairStatistic (modelListsPath f C Y η (goodClass C Y) s nz))
    (fun nz => pairStatistic (arithList f C Y η (goodClass C Y) s nz.1))
    (fun nz => modelError C Y nz ∨ remainderCapping C Y nz.1 ∨ squareError C Y nz.1) R
    (fun _ => pairStatistic_nonneg _)
    (model_lists_path_pair_statistic_le_read_length f C Y η (goodClass C Y) s)
    (fun _ => pairStatistic_nonneg _)
    (fun nz => arith_list_pair_statistic_le_read_length f C Y η (goodClass C Y) s nz.1)
    (fun nz hnz hgood => by
      have hrest : ∀ t ∈ TameParameters.candidates C Y, ((nz.1 + t).primeFactors.filter
          (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y := by
        intro t ht
        by_contra h
        exact hgood (Or.inr (Or.inl ⟨t, ht, Nat.lt_of_not_ge h⟩))
      have hmodel : ∀ t : TameParameters.Offset C Y,
          meanCount Y nz.1 t.val = nz.2 t := by
        intro t
        by_contra h
        exact hgood (Or.inl ⟨t, h⟩)
      have hsquare : ∀ t ∈ TameParameters.candidates C Y, ∀ p : ℕ,
          p.Prime → P Y < p → ¬p ^ 2 ∣ nz.1 + t := by
        intro t ht p hp hpP hdiv
        exact hgood (Or.inr (Or.inr ⟨t, ht, p, hp, hpP, hdiv⟩))
      congr 1
      funext i
      exact model_list_eq_arith_list hf C Y η s K nz hnz hdQ hdP hcover hPU hrest hsquare hmodel i)
  have hu := K.law.event_mass_or_le (modelError C Y)
    (fun nz => remainderCapping C Y nz.1 ∨ squareError C Y nz.1)
  have hv := K.law.event_mass_or_le (fun nz => remainderCapping C Y nz.1)
    (fun nz => squareError C Y nz.1)
  have hm : K.law.eventMass (modelError C Y) ≤ 4 / lambda Y ^ 4 := by
    have heq : K.law.eventMass (modelError C Y) =
        ∑' nz : ℕ × (TameParameters.Offset C Y → ℕ),
          if (∃ t : TameParameters.Offset C Y, meanCount Y nz.1 t.val ≠ nz.2 t)
          then K.law.mass nz else 0 := by
      unfold DiscreteDistribution.eventMass modelError
      apply tsum_congr
      intro nz
      by_cases h : ∃ t : TameParameters.Offset C Y, meanCount Y nz.1 t.val ≠ nz.2 t <;>
        simp only [h, if_true, if_false]
    rw [heq]
    exact K.error
  have hc : K.law.eventMass (fun nz => remainderCapping C Y nz.1) =
      ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact model_coupling_mean_n C Y s K
      (fun n => if remainderCapping C Y n then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  have hq : K.law.eventMass (fun nz => squareError C Y nz.1) =
      ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then 1 else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact model_coupling_mean_n C Y s K
      (fun n => if squareError C Y n then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  have hg := model_coupling_mean_n_bounded C Y s K
    (fun n => pairStatistic (arithList f C Y η (goodClass C Y) s n)) R
    (fun _ => pairStatistic_nonneg _)
    (arith_list_pair_statistic_le_read_length f C Y η (goodClass C Y) s)
  rw [hg] at hh
  rw [hc, hq] at hv
  have hevents : K.law.eventMass (fun nz =>
      modelError C Y nz ∨ remainderCapping C Y nz.1 ∨ squareError C Y nz.1) ≤
      4 / lambda Y ^ 4 +
        (∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0)) +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then 1 else 0) := by
    linarith
  have herr := mul_le_mul_of_nonneg_left hevents hR
  change _ ≤ _ + R * _
  linarith [le_abs_self (K.law.mean (fun nz =>
    pairStatistic (modelListsPath f C Y η (goodClass C Y) s nz)) -
      ∑ n ∈ probe Y, sampleWeight Y s n *
        pairStatistic (arithList f C Y η (goodClass C Y) s n))]

theorem model_field_ptwo_le_source_sample_sharp {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (Y η : ℝ) (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (modelField f C Y η (goodClass C Y) K).Ptwo ≤
      (∑ n ∈ probe Y, totalWeight Y n *
        (2 * ∑ d ∈ words Y η, (intervalCollisionCount_f f
          (coverIndex d n) (coverIndex d n + TameParameters.LPrime C Y) : ℝ))) +
      (TameParameters.LPrime C Y : ℝ) * TameParameters.I C Y η *
        (4 / lambda Y ^ 4 + restCapMass C Y + squareMass C Y) := by
  rw [model_field_ptwo_eq]
  let R : ℝ := (TameParameters.LPrime C Y : ℝ) * TameParameters.I C Y η
  have hbound (s : Fin (Q Y)) :
      (∑ n ∈ probe Y, sampleWeight Y s n *
        pairStatistic (arithList f C Y η (goodClass C Y) s n)) ≤
      ∑ n ∈ probe Y, sampleWeight Y s n *
        (2 * ∑ d ∈ words Y η, (intervalCollisionCount_f f
          (coverIndex d n) (coverIndex d n + TameParameters.LPrime C Y) : ℝ)) := by
    exact sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left
      ((pairStatistic_mono (arith_list_subset_full f C Y η (goodClass C Y) s n)).trans
        (full_arith_list_pair_statistic_le f C Y η s n)) (sample_weight_nonneg Y s n))
  have hr : (∑ s : Fin (Q Y), initialWeight Y s *
      (R * ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0))) =
      R * restCapMass C Y := by
    calc
      _ = R * ∑ s : Fin (Q Y), initialWeight Y s *
          ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0) := by
        rw [mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      _ = _ := by
        rw [class_mean_eq_assembly]
        unfold restCapMass remainderCapping
        congr 1
        apply sum_congr rfl
        intro n hn
        congr 1
        split_ifs <;> rfl
  have hq : (∑ s : Fin (Q Y), initialWeight Y s *
      (R * ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then 1 else 0))) =
      R * squareMass C Y := by
    calc
      _ = R * ∑ s : Fin (Q Y), initialWeight Y s *
          ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then 1 else 0) := by
        rw [mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      _ = _ := by
        rw [class_mean_eq_assembly]
        unfold squareMass squareError
        congr 1
        apply sum_congr rfl
        intro n hn
        congr 1
        split_ifs <;> rfl
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ((∑ n ∈ probe Y, sampleWeight Y s n *
          (2 * ∑ d ∈ words Y η, (intervalCollisionCount_f f
            (coverIndex d n) (coverIndex d n + TameParameters.LPrime C Y) : ℝ))) +
          R * (4 / lambda Y ^ 4 +
            (∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0)) +
            ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then 1 else 0))) := by
      apply sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      exact (model_coupling_pair_comparison_sharp hf C Y η s (K s) hdQ hdP hcover hPU).trans
        (add_le_add (hbound s) le_rfl)
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      rw [class_mean_eq_assembly, hr, hq, ← sum_mul, initial_weight_sum, one_mul]

theorem sourceSample_pair_transfer {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (Y η : ℝ) (hN : 4 * (Q Y : ℝ) ≤ N Y) :
    (∑ n ∈ probe Y, totalWeight Y n *
      (2 * ∑ d ∈ words Y η, (intervalCollisionCount_f f
        (coverIndex d n) (coverIndex d n + TameParameters.LPrime C Y) : ℝ))) ≤
      2 * (TameParameters.LPrime C Y : ℝ) * (1 + 4 * Q Y / N Y) *
        ∑ d ∈ words Y η,
          (C_f f (N Y / d) + collisionBoundary_f C (N Y / d) (TameParameters.LPrime C Y)) := by
  simp_rw [total_weight_eq_point_mass]
  rw [sample_eq_sample]
  calc
    _ = 2 * ∑ d ∈ words Y η, ∑ n ∈ sample (N Y), pointMass (N Y) (Q Y) n *
        intervalCollisionCount_f f (coverIndex d n) (coverIndex d n + TameParameters.LPrime C Y) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro n hn
      ring
    _ ≤ 2 * ∑ d ∈ words Y η,
        (TameParameters.LPrime C Y : ℝ) * (1 + 4 * Q Y / N Y) *
          (C_f f (N Y / d) + collisionBoundary_f C (N Y / d) (TameParameters.LPrime C Y)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum (fun d hd => sample_window_collision_f_le hf hC (Q_pos Y) hN
        (dilations_pos hd) (TameParameters.LPrime C Y))
    _ = _ := by rw [← mul_sum]; ring

theorem model_field_ptwo_transfer_finite_sharp {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (Y η : ℝ) (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s)
    (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (modelField f C Y η (goodClass C Y) K).Ptwo ≤
      2 * (TameParameters.LPrime C Y : ℝ) * (1 + 4 * Q Y / N Y) *
        (∑ d ∈ words Y η,
          (C_f f (N Y / d) + collisionBoundary_f C (N Y / d) (TameParameters.LPrime C Y))) +
      (TameParameters.LPrime C Y : ℝ) * TameParameters.I C Y η *
        (4 / lambda Y ^ 4 + restCapMass C Y + squareMass C Y) :=
  (model_field_ptwo_le_source_sample_sharp hf C Y η K hdQ hdP hcover hPU).trans
    (add_le_add (sourceSample_pair_transfer hf.additive hC Y η hN) le_rfl)

theorem model_field_ptwo_transfer_normalized_sharp {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (Y η : ℝ) (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s)
    (hI : 0 < TameParameters.I C Y η) (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (modelField f C Y η (goodClass C Y) K).Ptwo / TameParameters.I C Y η ≤
      2 * (1 + 4 * Q Y / N Y) *
        (dilationCollisionMean_f f Y η + collisionBoundaryMean_f C Y η) + pairCouplingError_f C Y := by
  have hIr : (0 : ℝ) < TameParameters.I C Y η := by exact_mod_cast hI
  have hM : M Y η ≠ 0 := by intro h; simp [TameParameters.I, h] at hI
  have hL : TameParameters.LPrime C Y ≠ 0 := by
    intro h
    have hz : TameParameters.I C Y η = 0 := by
      change M Y η * TameParameters.LPrime C Y = 0
      rw [h, Nat.mul_zero]
    omega
  have hMr : (M Y η : ℝ) ≠ 0 := by exact_mod_cast hM
  have hLr : (TameParameters.LPrime C Y : ℝ) ≠ 0 := by exact_mod_cast hL
  apply (div_le_iff₀ hIr).mpr
  refine (model_field_ptwo_transfer_finite_sharp hf C hC Y η K hN hdQ hdP hcover hPU).trans_eq ?_
  unfold dilationCollisionMean_f collisionBoundaryMean_f pairCouplingError_f TameParameters.I
  rw [sum_add_distrib]
  push_cast
  field_simp
  <;> ring

#print axioms model_coupling_pair_comparison_sharp
#print axioms model_field_ptwo_le_source_sample_sharp
#print axioms model_field_ptwo_transfer_normalized_sharp

end LambertDigits.Additive.Model.TameModel
