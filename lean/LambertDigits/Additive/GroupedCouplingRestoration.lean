import LambertDigits.Additive.GroupedSourceVoid

/-! # Actual grouped coupling restoration under the unchanged arithmetic law -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace LambertDigits.Additive.GroupedTame
open PaperParameter PaperArray TameModel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the grouped
model loses only the original common coupling, rest and square failure masses.
No independence is imposed on the actual remainder. -/
theorem modelVoidLeSource (F : Finset ℕ) {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (r : Fin (patternSpan F)) (K : TameParameters.ModelCoupling C Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    K.law.mean (fun nz => emptyProportion (modelPath F f C Y η (goodClass C Y) s r nz)) ≤
      (∑ n ∈ probe Y, sampleWeight Y s n * emptyProportion (sourcePath F f C Y η (goodClass C Y) s r n)) +
      4 / lambda Y ^ 4 +
      (∑ n ∈ probe Y, sampleWeight Y s n * (if TameModel.remainderCapping C Y n then 1 else 0)) +
      ∑ n ∈ probe Y, sampleWeight Y s n * (if TameModel.squareError C Y n then 1 else 0) := by
  have hh := K.law.mean_global_error
    (fun nz => emptyProportion (modelPath F f C Y η (goodClass C Y) s r nz))
    (fun nz => emptyProportion (sourcePath F f C Y η (goodClass C Y) s r nz.1))
    (fun nz => TameModel.modelError C Y nz ∨ TameModel.remainderCapping C Y nz.1 ∨ TameModel.squareError C Y nz.1)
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
      exact modelPathEqSourcePath F hf C Y η s r K nz hnz hdQ hdP hcover hPU hrest hsquare hmodel)
  have hu := K.law.event_mass_or_le (TameModel.modelError C Y)
    (fun nz => TameModel.remainderCapping C Y nz.1 ∨ TameModel.squareError C Y nz.1)
  have hv := K.law.event_mass_or_le (fun nz => TameModel.remainderCapping C Y nz.1)
    (fun nz => TameModel.squareError C Y nz.1)
  have hm : K.law.eventMass (TameModel.modelError C Y) ≤ 4 / lambda Y ^ 4 := by
    have heq : K.law.eventMass (TameModel.modelError C Y) =
        ∑' nz : ℕ × (TameParameters.Offset C Y → ℕ),
          if (∃ t : TameParameters.Offset C Y, meanCount Y nz.1 t.val ≠ nz.2 t)
          then K.law.mass nz else 0 := by
      unfold DiscreteDistribution.eventMass TameModel.modelError
      apply tsum_congr
      intro nz
      by_cases h : ∃ t : TameParameters.Offset C Y, meanCount Y nz.1 t.val ≠ nz.2 t <;>
        simp only [h, if_true, if_false]
    rw [heq]
    exact K.error
  have hc : K.law.eventMass (fun nz => TameModel.remainderCapping C Y nz.1) =
      ∑ n ∈ probe Y, sampleWeight Y s n * (if TameModel.remainderCapping C Y n then 1 else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact model_coupling_mean_n C Y s K
      (fun n => if TameModel.remainderCapping C Y n then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  have hq : K.law.eventMass (fun nz => TameModel.squareError C Y nz.1) =
      ∑ n ∈ probe Y, sampleWeight Y s n * (if TameModel.squareError C Y n then 1 else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact model_coupling_mean_n C Y s K
      (fun n => if TameModel.squareError C Y n then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  have hg := model_coupling_mean_n C Y s K
    (fun n => emptyProportion (sourcePath F f C Y η (goodClass C Y) s r n))
    (fun _ => empty_proportion_nonneg _) (fun _ => empty_proportion_le_one _)
  change |K.law.mean _ - K.law.mean _| ≤ K.law.eventMass _ at hh
  rw [hg] at hh
  rw [hc, hq] at hv
  linarith [le_abs_self
    (K.law.mean (fun nz => emptyProportion (modelPath F f C Y η (goodClass C Y) s r nz)) -
      ∑ n ∈ probe Y, sampleWeight Y s n * emptyProportion (sourcePath F f C Y η (goodClass C Y) s r n))]

end LambertDigits.Additive.GroupedTame
