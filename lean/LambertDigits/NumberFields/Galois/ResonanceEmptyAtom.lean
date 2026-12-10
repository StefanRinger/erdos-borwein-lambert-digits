import LambertDigits.NumberFields.Galois.ResonanceEmptyLists
import LambertDigits.Arithmetic.Model.BudgetConnection

/-! # The r-fold reference atom bound after projection to whole heights -/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois.EmptyLists

theorem finite_reference_atom_le (hProjektion : kernelContractProjection)
    {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
    (P : S → DiscreteDistribution (Fin k → ℕ))
    (q : S → Fin k → DiscreteDistribution ℕ)
    (A : S → Fin k → ℕ → Finset (Fin J))
    (hbild : isListProjection F P q A)
    (hsum : ∀ s, Summable (klSummand (P s).mass (productMass (q s))))
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0)
    (T : S → Fin k → Fin J → Finset ℕ) (R : ℕ)
    (hcover : ∀ s i a y, a ∈ A s i y → y ∈ T s i a)
    (hcard : ∀ s i a, (T s i a).card ≤ R)
    {η : ℝ} (hη : 0 ≤ η) (hatom : ∀ s i y, (q s i).mass y ≤ η) :
    ∀ s i a, F.referenceHitMass s i a ≤ (R : ℝ) * η := by
  have hmass := (hProjektion F P q A hbild hsum hll).2
  intro s i a
  rw [hmass s i a, tsum_eq_sum (s := T s i a) (fun y hy => by
    have hn : a ∉ A s i y := fun h => hy (hcover s i a y h)
    simp only [if_neg hn])]
  calc
    _ ≤ ∑ _y ∈ T s i a, η := by
      apply Finset.sum_le_sum
      intro y hy
      split_ifs
      · exact hatom s i y
      · exact hη
    _ = ((T s i a).card : ℝ) * η := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (R : ℝ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard s i a) hη

theorem list_reference_sum_le {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {ds : Finset ℕ} (hpos : ∀ a ∈ ds, 0 < a)
    (x₀ ell L s : ℕ) (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u : ℕ)
    (q : ℕ → ℝ) {η : ℝ} (hη : 0 ≤ η) (hatom : ∀ y, q y ≤ η)
    (a : Fin (ds.card * (ell - x₀))) :
    (∑' y : ℕ, if a ∈ list r t ds x₀ ell L s κ keep u y then q y else 0) ≤
      (r : ℝ) * η := by
  let T := (range (r * L + 1)).filter (fun y => a ∈ list r t ds x₀ ell L s κ keep u y)
  have hcover (y : ℕ) (hy : a ∈ list r t ds x₀ ell L s κ keep u y) : y ∈ T := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, hy⟩
    by_contra hn
    have hh := list_empty_of_large_read (ds := ds) (κ := κ) (keep := keep)
      (u := u) (x₀ := x₀) (ell := ell) (s := s) ht (by omega : r * L < y)
    rw [hh] at hy
    exact Finset.notMem_empty a hy
  have hT := read_fiber_card_le hr ht hpos x₀ ell L s κ keep u a (range (r * L + 1))
  rw [tsum_eq_sum (s := T) (fun y hy => by
    have hn : a ∉ list r t ds x₀ ell L s κ keep u y := fun h => hy (hcover y h)
    simp only [if_neg hn])]
  calc
    _ ≤ ∑ _y ∈ T, η := by
      apply Finset.sum_le_sum
      intro y hy
      split_ifs
      · exact hatom y
      · exact hη
    _ = (T.card : ℝ) * η := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (r : ℝ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hη

end LambertDigits.NumberFields.Galois.EmptyLists

#print axioms LambertDigits.NumberFields.Galois.EmptyLists.finite_reference_atom_le
#print axioms LambertDigits.NumberFields.Galois.EmptyLists.list_reference_sum_le
