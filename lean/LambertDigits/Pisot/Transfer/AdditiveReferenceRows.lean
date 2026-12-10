import LambertDigits.Pisot.Transfer.AdditiveTargetTower
import LambertDigits.Foundations.Canonical.Foundations_Entropy.PoissonExampleAssembly

/-!
# Actual central reference rows and the revelation record

The fiber products, their normalization, the record factorization, and the
index bijections are the constructions from the entropy frame. This module
connects their actual Poisson counters to β-weighted sums and torus cube words.
-/

noncomputable section
open Finset Real LambertDigits.Digits.Foundation.Pivot LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

def betaListsSum (β μ ν : ℝ) :
    (js : List ℕ) → centralListsValues μ ν js → ℝ
  | [], _ => 0
  | j :: js, z => betaPivotWeight β j * (z.1 : ℕ) + betaListsSum β μ ν js z.2

theorem beta_poisson_summand_expectation {μ ν β : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (hβ : 1 < β) (j : ℕ) (f : ℝ → ℝ) :
    (∑ x ∈ (betaPoissonSummand hμ hν hβ j).support,
      (betaPoissonSummand hμ hν hβ j).mass x * f x) =
        ∑ n : centralValue μ ν,
          poissonCentralWeight μ ν n * f (betaPivotWeight β j * (n : ℕ)) := by
  let g : ℕ → ℝ := fun n => betaPivotWeight β j * (n : ℝ)
  have hinj : Function.Injective g := by
    intro n m h
    exact_mod_cast (mul_left_cancel₀ (betaPivotWeight_pos (lt_trans zero_lt_one hβ) j).ne' h)
  change (∑ x ∈ (poissonCentral μ ν).image g,
      (poissonCentralSample (by linarith : 0 < μ) hν).law g x * f x) = _
  rw [Finset.sum_image (fun n _ m _ h => hinj h), ← Finset.sum_coe_sort]
  apply sum_congr rfl
  intro n _
  rw [sample_law_of_injective _ g hinj n.2]
  rfl

theorem beta_lists_expectation_eq_convolution {μ ν β : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (hβ : 1 < β) (js : List ℕ) (f : ℝ → ℝ) :
    (∑ z : centralListsValues μ ν js,
      centralListsMass μ ν js z * f (betaListsSum β μ ν js z)) =
        finiteSumEventMass (betaPoissonList hμ hν hβ js) f := by
  induction js generalizing f with
  | nil => simp [centralListsValues, centralListsMass, betaListsSum,
      betaPoissonList, finiteSumEventMass]
  | cons j js ih =>
      change (∑ z : centralValue μ ν × centralListsValues μ ν js,
        (poissonCentralWeight μ ν z.1 * centralListsMass μ ν js z.2) *
          f (betaPivotWeight β j * (z.1 : ℕ) + betaListsSum β μ ν js z.2)) = _
      rw [Fintype.sum_prod_type]
      simp_rw [mul_assoc]
      change _ = ∑ x ∈ (betaPoissonSummand hμ hν hβ j).support,
        (betaPoissonSummand hμ hν hβ j).mass x *
          finiteSumEventMass (betaPoissonList hμ hν hβ js) (fun y => f (x + y))
      calc
        _ = ∑ n : centralValue μ ν,
            poissonCentralWeight μ ν n * finiteSumEventMass (betaPoissonList hμ hν hβ js)
              (fun y => f (betaPivotWeight β j * (n : ℕ) + y)) := by
          apply sum_congr rfl
          intro n _
          rw [← mul_sum]
          congr 1
          exact ih (fun y => f (betaPivotWeight β j * (n : ℕ) + y))
        _ = _ := (beta_poisson_summand_expectation hμ hν hβ j
          (fun x => finiteSumEventMass (betaPoissonList hμ hν hβ js)
            (fun y => f (x + y)))).symm

/-- The exact product formula of the entropy frame, followed by the supplied true row
caps. No conditional independence assertion is introduced. -/
theorem central_rows_cap {D : Type*} [Fintype D]
    {μ ν cap : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν) (hcap : 0 ≤ cap)
    (js : D → List ℕ) (E : ∀ d, centralListsValues μ ν (js d) → Prop)
    (hrow : ∀ d, (∑ z : centralListsValues μ ν (js d),
      if E d z then centralListsMass μ ν (js d) z else 0) ≤ cap ^ (js d).length) :
    (∑ z : ∀ d, centralListsValues μ ν (js d),
      if ∀ d, E d (z d) then centralRowsMass μ ν js z else 0) ≤
        cap ^ (∑ d, (js d).length) := by
  simp only [centralRowsMass]
  rw [finite_rows_event_factored
    (fun d z => centralListsMass μ ν (js d) z) E]
  calc
    _ ≤ ∏ d, cap ^ (js d).length := by
      apply Finset.prod_le_prod₀
      · intro d _
        apply sum_nonneg
        intro z _
        split_ifs
        · exact central_lists_mass_nonneg hμ hν (js d) z
        · exact le_rfl
      · intro d _
        exact hrow d
    _ = _ := Finset.prod_pow_eq_pow_sum univ _ _

/-- Transport of arbitrary genuine row caps through the already
constructed central-reference fiber equivalence of the entropy frame. -/
theorem poisson_fiber_atom_of_row_caps {I D : Type} [Fintype I] [DecidableEq I]
    [Fintype D] {μ ν cap : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν) (hcap : 0 ≤ cap)
    (e : I → Option ℕ) (js : D → List ℕ)
    (κ : hiddenCoordinate e ≃ (Σ d, Fin (js d).length))
    (P : ∀ d, centralListsValues μ ν (js d) → Prop)
    (hrow : ∀ d, (∑ z : centralListsValues μ ν (js d),
      if P d z then centralListsMass μ ν (js d) z else 0) ≤ cap ^ (js d).length)
    (E : Set (I → ℕ))
    (hE : ∀ z : poissonFiberValue μ ν e, z.val ∈ E →
      ∀ d, P d (poissonFiberRowsEquiv μ ν e js κ z d)) :
    weightedEventMass (poissonFiberReference hμ hν e).mass E ≤
      cap ^ (∑ d, (js d).length) := by
  rw [poisson_fiber_reference_event]
  let eqv := poissonFiberRowsEquiv μ ν e js κ
  have hfinite : (∑ z : poissonFiberValue μ ν e,
      if z.val ∈ E then (poissonFiberReference hμ hν e).mass z.val else 0) ≤
      ∑ z : poissonFiberValue μ ν e,
        if ∀ d, P d (eqv z d) then centralRowsMass μ ν js (eqv z) else 0 := by
    apply sum_le_sum
    intro z _
    by_cases hz : z.val ∈ E
    · have ht : ∀ d, P d (eqv z d) := hE z hz
      simp only [hz, ht, forall_true_iff, if_true]
      exact le_of_eq (poisson_fiber_rows_mass hμ hν e js κ z)
    · simp only [hz, if_false]
      split_ifs
      · exact prod_nonneg (fun d _ => central_lists_mass_nonneg hμ hν (js d) (eqv z d))
      · exact le_rfl
  have hreindex := Fintype.sum_equiv eqv
    (fun z => if ∀ d, P d (eqv z d) then centralRowsMass μ ν js (eqv z) else 0)
    (fun z => if ∀ d, P d (z d) then centralRowsMass μ ν js z else 0)
    (fun _ => rfl)
  rw [hreindex] at hfinite
  exact hfinite.trans (central_rows_cap hμ hν hcap js P hrow)

/-- The literal joint (observable, revelation-record) atom bound. All
reference normalization and disintegration are reused from the entropy frame. -/
theorem poisson_coarse_record_atom_of_row_caps
    {I D W B : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq B]
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν)
    (K : Finset I) (X : W → (I → ℕ) → B) (w : W) (x : B)
    (e : I → Option ℕ) (js : D → List ℕ)
    (κ : hiddenCoordinate e ≃ (Σ d, Fin (js d).length))
    (P : ∀ d, centralListsValues μ ν (js d) → Prop)
    (hrow : ∀ d, (∑ z : centralListsValues μ ν (js d),
      if P d z then centralListsMass μ ν (js d) z else 0) ≤
        (6 / sqrt μ) ^ (js d).length)
    (hX : ∀ z : poissonFiberValue μ ν e, X w z.val = x →
      ∀ d, P d (poissonFiberRowsEquiv μ ν e js κ z d)) :
    weightedEventMass (poissonReferenceProduct (I := I) μ hμ.le).mass
      {z | X w z = x ∧ poissonCoarseRecord μ ν K z = e} ≤
    weightedEventMass (poissonReferenceProduct (I := I) μ hμ.le).mass
      {z | poissonCoarseRecord μ ν K z = e} * (2 : ℝ) ^ (-poissonRecordGain μ e) := by
  have hP : Fintype.card (hiddenCoordinate e) = ∑ d, (js d).length := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr κ
  rw [poissonRecordGain, hP]
  apply poisson_coarse_record_atom_of_reference hμ hν K X w x e
  rw [← poisson_pivot_gain_atom hμ]
  exact poisson_fiber_atom_of_row_caps hμ hν (by positivity) e js κ P hrow
    {z | X w z = x} hX

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.beta_lists_expectation_eq_convolution
#print axioms LambertDigits.Pisot.Transfer.poisson_coarse_record_atom_of_row_caps
