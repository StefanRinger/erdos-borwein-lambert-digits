import LambertDigits.Additive.Model.TameRecovery
import LambertDigits.Additive.Model.TameExceptions
import LambertDigits.Arithmetic.Model.RecoveryMean

/-!
# From the actual coupled model to the arithmetic lists

The list comparison pays for the full coupling discrepancy, remainder
cap, and large prime squares on the new candidate set. Initial weights
remain unchanged. All coupling inequalities used are the already
established general theorems for discrete distributions.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

theorem model_coupling_mean_n (C : ℕ) (Y : ℝ) (s : Fin (Q Y))
    (K : TameParameters.ModelCoupling C Y s)
    (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n) (hg1 : ∀ n, g n ≤ 1) :
    K.law.mean (fun nz => g nz.1) = ∑ n ∈ probe Y, sampleWeight Y s n * g n := by
  rw [K.law.mean_fst g hg0 hg1]
  simp_rw [model_coupling_arith_image]
  exact tsum_eq_sum (fun n hn => by simp [sampleWeight, classSample, hn])

theorem model_coupling_sample_sum (C : ℕ) (Y : ℝ) (s : Fin (Q Y))
    (K : TameParameters.ModelCoupling C Y s) :
    (∑ n ∈ probe Y, sampleWeight Y s n) = 1 := by
  have hs : HasSum (sampleWeight Y s) 1 :=
    ((K.law.image Prod.fst).sum).congr_fun
      (fun n => (model_coupling_arith_image C Y s K n).symm)
  have hf : HasSum (sampleWeight Y s) (∑ n ∈ probe Y, sampleWeight Y s n) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by simp [sampleWeight, classSample, hn])
  exact hf.unique hs

def modelError (C : ℕ) (Y : ℝ) (nz : ℕ × (TameParameters.Offset C Y → ℕ)) : Prop :=
  ∃ t : TameParameters.Offset C Y, meanCount Y nz.1 t.val ≠ nz.2 t

def remainderCapping (C : ℕ) (Y : ℝ) (n : ℕ) : Prop :=
  ∃ t ∈ TameParameters.candidates C Y, w Y < ((n + t).primeFactors.filter
    (fun p : ℕ => windowUpper Y < (p : ℝ))).card

def squareError (C : ℕ) (Y : ℝ) (n : ℕ) : Prop :=
  ∃ t ∈ TameParameters.candidates C Y, ∃ p : ℕ,
    p.Prime ∧ P Y < p ∧ p ^ 2 ∣ n + t

theorem model_coupling_empty_comparison {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (K : TameParameters.ModelCoupling C Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    K.law.mean (fun nz => emptyProportion (modelListsPath f C Y η (goodClass C Y) s nz)) ≤
      (∑ n ∈ probe Y, sampleWeight Y s n * emptyProportion (arithList f C Y η (goodClass C Y) s n)) +
      4 / lambda Y ^ 4 +
      (∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0)) +
      ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then 1 else 0) := by
  have hh := K.law.mean_global_error
    (fun nz => emptyProportion (modelListsPath f C Y η (goodClass C Y) s nz))
    (fun nz => emptyProportion (arithList f C Y η (goodClass C Y) s nz.1))
    (fun nz => modelError C Y nz ∨ remainderCapping C Y nz.1 ∨ squareError C Y nz.1)
    (fun _ => empty_proportion_nonneg _) (fun _ => empty_proportion_le_one _)
    (fun _ => empty_proportion_nonneg _) (fun _ => empty_proportion_le_one _) (fun nz hnz hgood => by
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
  have hg := model_coupling_mean_n C Y s K
    (fun n => emptyProportion (arithList f C Y η (goodClass C Y) s n))
    (fun _ => empty_proportion_nonneg _) (fun _ => empty_proportion_le_one _)
  change |K.law.mean _ - K.law.mean _| ≤ K.law.eventMass _ at hh
  rw [hg] at hh
  rw [hc, hq] at hv
  linarith [le_abs_self
    (K.law.mean (fun nz => emptyProportion (modelListsPath f C Y η (goodClass C Y) s nz)) -
      ∑ n ∈ probe Y, sampleWeight Y s n * emptyProportion (arithList f C Y η (goodClass C Y) s n))]

def retainedArithMean (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s * ∑ n ∈ probe Y,
    sampleWeight Y s n * emptyProportion (arithList f C Y η (goodClass C Y) s n)

theorem model_field_le_retained_mean {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (Y η : ℝ) (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (modelField f C Y η (goodClass C Y) K).empty ≤
      retainedArithMean f C Y η + 4 / lambda Y ^ 4 +
        restCapMass C Y + squareMass C Y := by
  rw [model_field_empty_eq]
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ((∑ n ∈ probe Y, sampleWeight Y s n *
          emptyProportion (arithList f C Y η (goodClass C Y) s n)) + 4 / lambda Y ^ 4 +
          (∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0)) +
          ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then 1 else 0)) := by
      exact sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
        (model_coupling_empty_comparison hf C Y η s (K s) hdQ hdP hcover hPU)
        (initial_weight_nonneg Y s))
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      rw [← sum_mul, initial_weight_sum, one_mul, class_mean_eq_assembly,
        class_mean_eq_assembly]
      simp only [retainedArithMean, restCapMass, squareMass, remainderCapping, squareError]
      congr 1
      · congr 1
        apply sum_congr rfl
        intro n hn
        congr 1
        split_ifs <;> rfl
      · apply sum_congr rfl
        intro n hn
        congr 1
        split_ifs <;> rfl

#print axioms model_coupling_empty_comparison
#print axioms model_field_le_retained_mean

end LambertDigits.Additive.Model.TameModel
