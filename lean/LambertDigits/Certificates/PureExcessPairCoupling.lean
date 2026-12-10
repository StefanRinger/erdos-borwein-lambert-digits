import LambertDigits.Certificates.PureExcessArithmetic
import LambertDigits.Certificates.PureExcessHitsBound
import LambertDigits.Poisson.Hits.MarksStatistics

/-!
# The sharp pair coupling for the actual finite marked proxy lists

Both hypothetical model paths and restored arithmetic paths have at most
LPrime sources in a fixed cell and at most I total source incidences. Their
pair statistic is therefore bounded by LPrime*I. The original global
prime-count coupling then costs I times the already proved sharp coupling
error, with no assumption about the pair statistic hidden in the head.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectPairCoupling
set_option backward.isDefEq.respectTransparency false
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
  LambertDigits.Binary PureDirectTargets PureDirectLoss PureDirectArithmetic PureDirectModel

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ) (ht : 0 < t) (hq : 0 < phasePeriod r t)

theorem markedPath_hit_le (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (y : Fin (k Y) → ℕ)
    (v : Fin (cellCount r Y η * size (r := r) (t := t) d sites k₀)) :
    ReadField.hits (fun i => marked d sites k₀ hq Y η good s i (y i)) v ≤ LPrime Y := by
  change ReadField.hits (fun i =>
    marksListLift (sourceLabel d sites k₀ hq Y η s i)
      (PureDirectModel.sourceList r t Y η good s i (y i))) v ≤ _
  apply (hits_marks_lift_le (fun i => PureDirectModel.sourceList r t Y η good s i (y i))
    (sourceLabel d sites k₀ hq Y η s) v).trans
  unfold PureDirectModel.sourceList
  exact PureDirectLists.hits_le_readLength (fun _ hd => dilations_pos hd)
    (x0 Y) (ell Y) (LPrime Y) s.val (k Y) (kappa Y s)
    (retained Y good s) y (marksCellProjection v)

theorem markedPath_card_sum_le (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) :
    (∑ i : Fin (k Y), (marked d sites k₀ hq Y η good s i (y i)).card) ≤ I Y η := by
  have hh := path_hit_bound d sites k₀ hq Y η good s y
  change ((∑ i : Fin (k Y), (marked d sites k₀ hq Y η good s i (y i)).card : ℕ) : ℝ) ≤
    (I Y η : ℝ) at hh
  exact_mod_cast hh

theorem modelPath_pairStatistic_le (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (nz : ℕ × (Offset Y → ℕ)) :
    pairStatistic (modelPath d sites k₀ hq Y η good s nz) ≤ (LPrime Y : ℝ) * I Y η :=
  pair_statistic_le_of_hits_and_card_sum _
    (markedPath_hit_le d sites k₀ hq Y η good s _)
    (markedPath_card_sum_le d sites k₀ hq Y η good s _)

theorem arithList_hit_le (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ)
    (v : Fin (cellCount r Y η * size (r := r) (t := t) d sites k₀)) :
    ReadField.hits (arithList d sites k₀ hq Y η good s n) v ≤ LPrime Y := by
  change ReadField.hits (fun i => marksListLift (sourceLabel d sites k₀ hq Y η s i)
    (arithHeightList r t Y η (retained Y good s) s n i)) v ≤ _
  apply (hits_marks_lift_le (arithHeightList r t Y η (retained Y good s) s n)
    (sourceLabel d sites k₀ hq Y η s) v).trans
  unfold arithHeightList
  exact PureDirectLists.hits_le_readLength (fun _ hd => dilations_pos hd)
    (x0 Y) (ell Y) (LPrime Y) s.val (k Y)
    (fun v u => omega (coverIndex v n+positionsIndex v s.val u))
    (retained Y good s) (fun _ => 0) (marksCellProjection v)

theorem arithList_card_sum_le (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) :
    (∑ i : Fin (k Y), (arithList d sites k₀ hq Y η good s n i).card) ≤ I Y η := by
  calc
    _ ≤ ∑ i : Fin (k Y), (shiftIncidences (words Y η) (LPrime Y) s.val i.val).card := by
      apply sum_le_sum
      intro i _
      exact (card_le_card (arithList_subset_full d sites k₀ hq Y η good s n i)).trans
        (fullArithList_card_le d sites k₀ hq Y η s n i)
    _ = ∑ u ∈ range (k Y), (shiftIncidences (words Y η) (LPrime Y) s.val u).card :=
      Fin.sum_univ_eq_sum_range
        (fun u : ℕ => (shiftIncidences (words Y η) (LPrime Y) s.val u).card) (k Y)
    _ ≤ _ := sum_shift_incidences_le (words Y η) (range (k Y)) (LPrime Y) s.val

theorem arithList_pairStatistic_le (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) :
    pairStatistic (arithList d sites k₀ hq Y η good s n) ≤ (LPrime Y : ℝ) * I Y η :=
  pair_statistic_le_of_hits_and_card_sum _
    (arithList_hit_le d sites k₀ hq Y η good s n)
    (arithList_card_sum_le d sites k₀ hq Y η good s n)

theorem field_Ptwo_eq (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (PureDirectLoss.field d sites k₀ ht hq Y η good K).Ptwo =
      ∑ s : Fin (Q Y), initialWeight Y s * (K s).law.mean
        (fun nz => pairStatistic (modelPath d sites k₀ hq Y η good s nz)) := by
  rw [ReadField.ptwo_eq_weighted]
  apply sum_congr rfl
  intro s _
  change initialWeight Y s *
    (PureDirectLoss.field d sites k₀ ht hq Y η good K).expectation s pairStatistic = _
  rw [field_expectation]

/-- Per-class sharp comparison using the actual model restoration. -/
theorem model_pair_comparison (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hdP : ∀ v ∈ words Y η, v ≤ P Y)
    (hcover : ∀ v ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / v)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    K.law.mean (fun nz => pairStatistic (modelPath d sites k₀ hq Y η good s nz)) ≤
      (∑ n ∈ probe Y, sampleWeight Y s n *
        pairStatistic (arithList d sites k₀ hq Y η good s n)) +
      (LPrime Y : ℝ) * I Y η * (4 / lambda Y ^ 4 +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) := by
  let R : ℝ := (LPrime Y : ℝ) * I Y η
  have hR : 0 ≤ R := by positivity
  have hh := K.law.mean_global_error_bounded
    (fun nz => pairStatistic (modelPath d sites k₀ hq Y η good s nz))
    (fun nz => pairStatistic (arithList d sites k₀ hq Y η good s nz.1))
    (fun nz => modelError Y nz ∨ remainderCapping Y nz.1) R
    (fun _ => pairStatistic_nonneg _) (modelPath_pairStatistic_le d sites k₀ hq Y η good s)
    (fun _ => pairStatistic_nonneg _) (fun nz => arithList_pairStatistic_le d sites k₀ hq Y η good s nz.1)
    (fun nz hnz hgood => by
      have hrest : ∀ u ∈ candidates Y, ((nz.1 + u).primeFactors.filter
          (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y := by
        intro u hu
        by_contra h
        exact hgood (Or.inr ⟨u, hu, Nat.lt_of_not_ge h⟩)
      have hmodel : ∀ u : Offset Y, meanCount Y nz.1 u.val = nz.2 u := by
        intro u
        by_contra h
        exact hgood (Or.inl ⟨u, h⟩)
      congr 1
      funext i
      exact modelList_eq_arithList d sites k₀ hq Y η good s K nz hnz
        hdQ hdP hcover hPU hrest hmodel i)
  have hu := K.law.event_mass_or_le (modelError Y) (fun nz => remainderCapping Y nz.1)
  have hm : K.law.eventMass (modelError Y) ≤ 4 / lambda Y ^ 4 := by
    have heq : K.law.eventMass (modelError Y) =
        ∑' nz : ℕ × (Offset Y → ℕ),
          if (∃ u : Offset Y, meanCount Y nz.1 u.val ≠ nz.2 u)
          then K.law.mass nz else 0 := by
      unfold DiscreteDistribution.eventMass modelError
      apply tsum_congr
      intro nz
      by_cases he : ∃ u : Offset Y, meanCount Y nz.1 u.val ≠ nz.2 u <;>
        simp only [he, if_true, if_false]
    rw [heq]
    exact K.error
  have hc : K.law.eventMass (fun nz => remainderCapping Y nz.1) =
      ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact model_coupling_mean_n Y s K (fun n => if remainderCapping Y n then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  have hg := model_coupling_mean_n_bounded Y s K
    (fun n => pairStatistic (arithList d sites k₀ hq Y η good s n)) R
    (fun _ => pairStatistic_nonneg _) (arithList_pairStatistic_le d sites k₀ hq Y η good s)
  rw [hg] at hh
  rw [hc] at hu
  have hevents : K.law.eventMass (fun nz => modelError Y nz ∨ remainderCapping Y nz.1) ≤
      4 / lambda Y ^ 4 +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0) := by linarith
  have herr := mul_le_mul_of_nonneg_left hevents hR
  change _ ≤ _ + R * _
  linarith [le_abs_self (K.law.mean
    (fun nz => pairStatistic (modelPath d sites k₀ hq Y η good s nz)) -
      ∑ n ∈ probe Y, sampleWeight Y s n * pairStatistic (arithList d sites k₀ hq Y η good s n))]

/-- The global pair statistic uses the unchanged initial weights and the
already established sharp, vanishing coupling error. -/
theorem field_Ptwo_le_arithSample (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hdP : ∀ v ∈ words Y η, v ≤ P Y)
    (hcover : ∀ v ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / v)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (PureDirectLoss.field d sites k₀ ht hq Y η good K).Ptwo ≤
      (∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n *
          pairStatistic (arithList d sites k₀ hq Y η good s n)) +
      (I Y η : ℝ) * pairCouplingErrorSharp Y := by
  let R : ℝ := (LPrime Y : ℝ) * I Y η
  have hcap : (∑ s : Fin (Q Y), initialWeight Y s *
      ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) = restCapMass Y := by
    rw [class_mean_eq_assembly]
    unfold restCapMass
    apply sum_congr rfl
    intro n hn
    congr 1
    by_cases h : ∃ u ∈ candidates Y, w Y <
      ((n + u).primeFactors.filter (fun p : ℕ => windowUpper Y < (p : ℝ))).card <;>
      simp only [remainderCapping, h, if_true, if_false]
  have herr : (∑ s : Fin (Q Y), initialWeight Y s *
      (R * (4 / lambda Y ^ 4 +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)))) =
      (I Y η : ℝ) * pairCouplingErrorSharp Y := by
    calc
      _ = R * (∑ s : Fin (Q Y), (initialWeight Y s * (4 / lambda Y ^ 4) +
          initialWeight Y s *
            ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0))) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro s _
        ring
      _ = R * (4 / lambda Y ^ 4 + restCapMass Y) := by
        rw [sum_add_distrib, ← sum_mul, initial_weight_sum, one_mul, hcap]
      _ = _ := by unfold R pairCouplingErrorSharp; ring
  rw [field_Ptwo_eq]
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ((∑ n ∈ probe Y, sampleWeight Y s n *
          pairStatistic (arithList d sites k₀ hq Y η good s n)) +
          R * (4 / lambda Y ^ 4 +
            ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0))) := by
      apply sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left
        (model_pair_comparison d sites k₀ hq Y η good s (K s) hdQ hdP hcover hPU)
        (initial_weight_nonneg Y s)
    _ = (∑ s : Fin (Q Y), initialWeight Y s *
          ∑ n ∈ probe Y, sampleWeight Y s n * pairStatistic (arithList d sites k₀ hq Y η good s n)) +
        (∑ s : Fin (Q Y), initialWeight Y s *
          (R * (4 / lambda Y ^ 4 +
            ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)))) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro s _
      ring
    _ = _ := by rw [herr]

#print axioms modelPath_pairStatistic_le
#print axioms arithList_pairStatistic_le
#print axioms model_pair_comparison
#print axioms field_Ptwo_le_arithSample

end LambertDigits.Certificates.PureDirectPairCoupling
