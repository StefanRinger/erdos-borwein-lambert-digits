import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CountableProduct
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.DiscreteEvents

/-!
# Actual rectangle masses under finite countable product weights

Normalization and independence are consequences of the literal product
weights. In particular the no-hit estimate takes coordinate events,
not an assumed independence property.
-/

universe u v

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset
open scoped Classical

noncomputable section

variable {ι : Type u} [Fintype ι] {X : ι → Type v}

def finiteProductWeight (w : ∀ i, X i → ℝ) (x : ∀ i, X i) : ℝ :=
  ∏ i, w i (x i)

theorem finiteProductWeight_nonneg {w : ∀ i, X i → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (x : ∀ i, X i) :
    0 ≤ finiteProductWeight w x :=
  prod_nonneg (fun i _hi => hw i (x i))

theorem hasSum_finiteProductWeight {w : ∀ i, X i → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hs : ∀ i, HasSum (w i) 1) :
    HasSum (finiteProductWeight w) 1 := by
  change HasSum (fun x : ∀ i, X i => ∏ i, w i (x i)) 1
  simpa only [prod_const_one] using
    hasSum_finite_pi_product ι X w (fun _ => 1) hw hs

theorem weightedEventMass_equiv {Ω Ψ : Type*} (e : Ω ≃ Ψ)
    (w : Ψ → ℝ) (E : Set Ψ) :
    weightedEventMass (w ∘ e) (e ⁻¹' E) = weightedEventMass w E := by
  unfold weightedEventMass
  rw [← e.tsum_eq (E.indicator w)]
  apply tsum_congr
  intro x
  by_cases hx : e x ∈ E <;> simp [Set.indicator, hx]

theorem finiteProductWeight_rectangle_indicator (w : ∀ i, X i → ℝ)
    (E : ∀ i, Set (X i)) :
    {x : ∀ i, X i | ∀ i, x i ∈ E i}.indicator (finiteProductWeight w) =
      fun x => ∏ i, (E i).indicator (w i) (x i) := by
  funext x
  by_cases hx : ∀ i, x i ∈ E i
  · rw [Set.indicator_of_mem
      (show x ∈ {x : ∀ i, X i | ∀ i, x i ∈ E i} from hx)]
    exact prod_congr rfl (fun i hi => (Set.indicator_of_mem (hx i) (w i)).symm)
  · rw [Set.indicator_of_notMem
      (show x ∉ {x : ∀ i, X i | ∀ i, x i ∈ E i} from hx)]
    push_neg at hx
    obtain ⟨i, hi⟩ := hx
    symm
    exact prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi (w i))

theorem weightedEventMass_rectangle {w : ∀ i, X i → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hs : ∀ i, Summable (w i))
    (E : ∀ i, Set (X i)) :
    weightedEventMass (finiteProductWeight w) {x | ∀ i, x i ∈ E i} =
      ∏ i, weightedEventMass (w i) (E i) := by
  unfold weightedEventMass
  rw [finiteProductWeight_rectangle_indicator]
  apply HasSum.tsum_eq
  apply hasSum_finite_pi_product
  · intro i x
    by_cases hx : x ∈ E i
    · simpa only [Set.indicator_of_mem hx] using hw i x
    · simp only [Set.indicator_of_notMem hx, le_refl]
  · intro i
    exact ((hs i).indicator (E i)).hasSum

theorem weightedEventMass_partial_rectangle {w : ∀ i, X i → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hs : ∀ i, HasSum (w i) 1)
    (S : Finset ι) (E : ∀ i, Set (X i)) :
    weightedEventMass (finiteProductWeight w) {x | ∀ i ∈ S, x i ∈ E i} =
      ∏ i ∈ S, weightedEventMass (w i) (E i) := by
  classical
  let F : ∀ i, Set (X i) := fun i => if i ∈ S then E i else Set.univ
  have hset : {x : ∀ i, X i | ∀ i, x i ∈ F i} =
      {x | ∀ i ∈ S, x i ∈ E i} := by
    ext x
    constructor
    · intro hx i hi
      simpa only [F, if_pos hi] using hx i
    · intro hx i
      by_cases hi : i ∈ S
      · simpa only [F, if_pos hi] using hx i hi
      · simp only [F, if_neg hi, Set.mem_univ]
  rw [← hset, weightedEventMass_rectangle hw (fun i => (hs i).summable)]
  calc
    _ = ∏ i, if i ∈ S then weightedEventMass (w i) (E i) else 1 := by
      apply prod_congr rfl
      intro i hi
      by_cases hS : i ∈ S
      · simp only [F, if_pos hS]
      · simp only [F, if_neg hS, weightedEventMass_univ, (hs i).tsum_eq]
    _ = _ := Fintype.prod_ite_mem S _

theorem weightedEventMass_coordinate {w : ∀ i, X i → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hs : ∀ i, HasSum (w i) 1)
    (E : ∀ i, Set (X i)) (i : ι) :
    weightedEventMass (finiteProductWeight w) {x | x i ∈ E i} =
      weightedEventMass (w i) (E i) := by
  simpa only [mem_singleton, forall_eq, prod_singleton] using
    weightedEventMass_partial_rectangle hw hs {i} E

theorem weightedEventMass_two_coordinates {w : ∀ i, X i → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hs : ∀ i, HasSum (w i) 1)
    (E : ∀ i, Set (X i)) {i j : ι} (hij : i ≠ j) :
    weightedEventMass (finiteProductWeight w) {x | x i ∈ E i ∧ x j ∈ E j} =
      weightedEventMass (w i) (E i) * weightedEventMass (w j) (E j) := by
  classical
  have hi : i ∉ ({j} : Finset ι) := by simpa only [mem_singleton] using hij
  simpa only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
    prod_insert hi, prod_singleton] using
    weightedEventMass_partial_rectangle hw hs {i, j} E

theorem weightedEventMass_noHit_eq_prod {w : ∀ i, X i → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hs : ∀ i, HasSum (w i) 1)
    (E : ∀ i, Set (X i)) :
    weightedEventMass (finiteProductWeight w) {x | ∀ i, x i ∉ E i} =
      ∏ i, (1 - weightedEventMass (w i) (E i)) := by
  have h := weightedEventMass_rectangle hw (fun i => (hs i).summable)
    (fun i => (E i)ᶜ)
  simpa only [Set.mem_compl_iff, weightedEventMass_compl (hs _)] using h

theorem weightedEventMass_noHit_le_exp {w : ∀ i, X i → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hs : ∀ i, HasSum (w i) 1)
    (E : ∀ i, Set (X i)) :
    weightedEventMass (finiteProductWeight w) {x | ∀ i, x i ∉ E i} ≤
      Real.exp (-(∑ i, weightedEventMass (w i) (E i))) := by
  rw [weightedEventMass_noHit_eq_prod hw hs E]
  calc
    _ ≤ ∏ i, Real.exp (-weightedEventMass (w i) (E i)) := by
      apply prod_le_prod₀
      · intro i hi
        exact sub_nonneg.mpr (weightedEventMass_le_one (hw i) (hs i) (E i))
      · intro i hi
        simpa only [neg_add_eq_sub] using
          Real.add_one_le_exp (-weightedEventMass (w i) (E i))
    _ = _ := by rw [← Real.exp_sum, sum_neg_distrib]

end
end LambertDigits.Digits.Foundation.EntropyTransfer
