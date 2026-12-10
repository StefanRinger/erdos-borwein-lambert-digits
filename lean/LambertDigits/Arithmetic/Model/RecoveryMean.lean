import LambertDigits.Arithmetic.Model.Recovery
import LambertDigits.Arithmetic.Model.OutsideSources
import LambertDigits.Arithmetic.Model.ModelField

/-!
# Averages in the restoration of arithmetic sources

The coupling is used only on its actual support. Global model errors
and remainder caps cost their probabilities; restoring inner sources
costs their deleted incidences, and exterior sources cost the already
defined arithmetic exterior test.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Arithmetic.Model

set_option backward.isDefEq.respectTransparency false

namespace DiscreteDistribution

def eventMass {A : Type} (p : DiscreteDistribution A) (E : A → Prop) : ℝ :=
  ∑' a, if E a then p.mass a else 0

theorem event_summable {A : Type} (p : DiscreteDistribution A) (E : A → Prop) :
    Summable (fun a => if E a then p.mass a else 0) := by
  convert p.sum.summable.indicator {a | E a} using 1 <;> rfl

theorem event_mass_eq_mean {A : Type} (p : DiscreteDistribution A) (E : A → Prop) :
    p.eventMass E = p.mean (fun a => if E a then 1 else 0) := by
  unfold eventMass mean
  apply tsum_congr
  intro a
  by_cases h : E a <;> simp only [h, if_true, if_false, mul_one, mul_zero]

theorem event_mass_or_le {A : Type} (p : DiscreteDistribution A) (E F : A → Prop) :
    p.eventMass (fun a => E a ∨ F a) ≤ p.eventMass E + p.eventMass F := by
  unfold eventMass
  calc
    _ ≤ ∑' a, ((if E a then p.mass a else 0) + (if F a then p.mass a else 0)) := by
      apply Summable.tsum_le_tsum _ (p.event_summable _) ((p.event_summable E).add
        (p.event_summable F))
      intro a
      by_cases hE : E a <;> by_cases hF : F a <;>
        simp only [hE, hF, or_self, true_or, or_true, if_true, if_false] <;>
        linarith [p.nonneg a]
    _ = _ := (p.event_summable E).tsum_add (p.event_summable F)

theorem mean_fst {A B : Type} (p : DiscreteDistribution (A × B))
    (f : A → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    p.mean (fun ab => f ab.1) = ∑' a, (p.image Prod.fst).mass a * f a := by
  unfold mean
  rw [(p.mean_summable (fun ab => f ab.1) (fun ab => hf0 ab.1)
    (fun ab => hf1 ab.1)).tsum_prod]
  apply tsum_congr
  intro a
  rw [p.image_fst_mass]
  exact (p.sum.summable.prod_factor a).tsum_mul_right (f a)

end DiscreteDistribution

theorem sum_cells_encoding (ds : Finset ℕ) (x0 ell : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ a : Fin (ds.card * (ell - x0)),
      f ((cellsEncoding ds x0 ell).symm a).val) = ∑ c ∈ cells ds x0 ell, f c := by
  calc
    _ = ∑ c : {c // c ∈ cells ds x0 ell}, f c.val :=
      Fintype.sum_equiv (cellsEncoding ds x0 ell).symm _ _ (fun _ => rfl)
    _ = _ := Finset.sum_coe_sort _ _

namespace PaperArray

open PaperParameter

theorem model_coupling_mean_n (Y : ℝ) (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) :
    K.law.mean (fun nz => f nz.1) = ∑ n ∈ probe Y, sampleWeight Y s n * f n := by
  rw [K.law.mean_fst f hf0 hf1]
  simp_rw [model_coupling_arith_image]
  exact tsum_eq_sum (fun n hn => by simp [sampleWeight, classSample, hn])

/-- The coupling itself establishes normalization of each of its conditional samples. -/
theorem model_coupling_sample_sum (Y : ℝ) (s : Fin (Q Y)) (K : ModelCoupling Y s) :
    (∑ n ∈ probe Y, sampleWeight Y s n) = 1 := by
  have hs : HasSum (sampleWeight Y s) 1 :=
    ((K.law.image Prod.fst).sum).congr_fun
      (fun n => (model_coupling_arith_image Y s K n).symm)
  have hf : HasSum (sampleWeight Y s) (∑ n ∈ probe Y, sampleWeight Y s n) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by simp [sampleWeight, classSample, hn])
  exact hf.unique hs

theorem class_mean_eq_assembly (Y : ℝ) (f : ℕ → ℝ) :
    (∑ s : Fin (Q Y), initialWeight Y s *
      ∑ n ∈ probe Y, sampleWeight Y s n * f n) =
      ∑ n ∈ probe Y, totalWeight Y n * f n := by
  simp only [totalWeight, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

def modelError (Y : ℝ) (nz : ℕ × (Offset Y → ℕ)) : Prop :=
  ∃ t : Offset Y, meanCount Y nz.1 t.val ≠ nz.2 t

def remainderCapping (Y : ℝ) (n : ℕ) : Prop :=
  ∃ t ∈ candidates Y, w Y < ((n + t).primeFactors.filter
    (fun p : ℕ => windowUpper Y < (p : ℝ))).card

/-- Model error and remainder truncation are the only costs of this comparison.
No independence of the remainder field is assumed. -/
theorem model_coupling_empty_comparison (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    K.law.mean (fun nz => emptyProportion (modelListsPath Y η gut s nz)) ≤
      (∑ n ∈ probe Y, sampleWeight Y s n * emptyProportion (arithList Y η gut s n)) +
      4 / lambda Y ^ 4 +
      ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0) := by
  have hh := K.law.mean_global_error
    (fun nz => emptyProportion (modelListsPath Y η gut s nz))
    (fun nz => emptyProportion (arithList Y η gut s nz.1))
    (fun nz => modelError Y nz ∨ remainderCapping Y nz.1)
    (fun _ => empty_proportion_nonneg _) (fun _ => empty_proportion_le_one _)
    (fun _ => empty_proportion_nonneg _) (fun _ => empty_proportion_le_one _) (fun nz hnz hgood => by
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
  have hg := model_coupling_mean_n Y s K
    (fun n => emptyProportion (arithList Y η gut s n))
    (fun _ => empty_proportion_nonneg _) (fun _ => empty_proportion_le_one _)
  change |K.law.mean _ - K.law.mean _| ≤ K.law.eventMass _ at hh
  rw [hg] at hh
  rw [hc] at hu
  linarith [le_abs_self (K.law.mean (fun nz => emptyProportion (modelListsPath Y η gut s nz)) -
    ∑ n ∈ probe Y, sampleWeight Y s n * emptyProportion (arithList Y η gut s n))]

/-- Complete inner lists as the actual cell test. -/
theorem full_arith_list_empty_proportion_eq (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) :
    emptyProportion (fullArithList Y η s n) =
      (∑ c ∈ cells (words Y η) (x0 Y) (ell Y),
        if innerEmpty (coverIndex c.1 n) (LPrime Y) c.2 then (1 : ℝ) else 0) / J Y η := by
  rw [empty_proportion_eq_sum]
  apply congrArg (fun r : ℝ => r / (J Y η : ℝ))
  calc
    (∑ a : Fin (J Y η), if ReadField.hits (fullArithList Y η s n) a = 0
      then (1 : ℝ) else 0) = ∑ a : Fin (J Y η),
        if innerEmpty (coverIndex ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val.1 n)
          (LPrime Y) ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val.2
        then 1 else 0 := by
      apply sum_congr rfl
      intro a _
      have heq : ReadField.hits (fullArithList Y η s n) a = 0 ↔
          a ∈ emptyCells (fullArithList Y η s n) := by simp only [emptyCells, mem_filter, mem_univ, true_and]
      have hi := heq.trans (full_arith_list_empty_iff Y η s n a)
      by_cases hh : ReadField.hits (fullArithList Y η s n) a = 0
      · have hh' := hi.mp hh
        simp only [hh, hh', if_true]
      · have hh' := mt hi.mpr hh
        simp only [hh, hh', if_false]
    _ = _ := by
      simpa only [J, M] using sum_cells_encoding (words Y η) (x0 Y) (ell Y)
        (fun c => if innerEmpty (coverIndex c.1 n) (LPrime Y) c.2 then (1 : ℝ) else 0)

theorem full_arith_list_empty_proportion_le (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) :
    emptyProportion (fullArithList Y η s n) ≤ cellTest emptyIndicator Y η n +
      (∑ d ∈ words Y η, outsideCellTest (coverIndex d n) (LPrime Y) (x0 Y) (ell Y)) / M Y η := by
  rw [full_arith_list_empty_proportion_eq]
  have hpoint := sum_le_sum (s := cells (words Y η) (x0 Y) (ell Y))
    (fun c _ => inner_empty_indicator_le (coverIndex c.1 n) (LPrime Y) c.2)
  have hdiv := div_le_div_of_nonneg_right hpoint (Nat.cast_nonneg (J Y η))
  rw [sum_add_distrib, add_div] at hdiv
  apply hdiv.trans_eq
  congr 1
  simp only [cells, sum_product, outsideCellTest, outsideHits, ← sum_div, div_div,
    J, M, Nat.cast_mul, mul_comm]

/-- The full inner comparison sums exactly to the outer arithmetic average. -/
theorem full_arith_mean_le (Y η : ℝ) :
    (∑ s : Fin (Q Y), initialWeight Y s *
      ∑ n ∈ probe Y, sampleWeight Y s n * emptyProportion (fullArithList Y η s n)) ≤
      arithCellMean emptyIndicator Y η + outsideMean Y η := by
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n *
          (cellTest emptyIndicator Y η n +
          (∑ d ∈ words Y η, outsideCellTest (coverIndex d n) (LPrime Y) (x0 Y) (ell Y)) / M Y η) := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      exact sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left
        (full_arith_list_empty_proportion_le Y η s n) (sample_weight_nonneg Y s n))
    _ = _ := by
      rw [class_mean_eq_assembly]
      simp only [mul_add, sum_add_distrib, arithCellMean, outsideMean]
      congr 1
      simp_rw [← mul_div_assoc, ← sum_div, mul_sum]
      rw [sum_comm]

end PaperArray

end LambertDigits.Arithmetic.Model
