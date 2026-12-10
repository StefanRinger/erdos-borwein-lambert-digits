import LambertDigits.Transcendence.LinearForms.QuadraticIndependence
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Order.Preorder.Finite

/-! # Finiteness and strictly increasing logarithmic lattices
-/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

/-- The existing number-field theorem suffices for a fixed house majorant. -/
theorem finite_integral_house_le (K : Type*) [Field K] [NumberField K] (H : ℝ) :
    {x : K | IsIntegral ℤ x ∧ NumberField.house x ≤ H}.Finite := by
  apply (NumberField.Embeddings.finite_of_norm_le K ℂ H).subset
  intro x hx
  exact ⟨hx.1, fun σ => (NumberField.norm_embedding_le_house x σ).trans hx.2⟩

/-- A rational relation for the new logarithmic pair would
contradict the given irrationality of the original quotient. -/
theorem triangular_int_relation_eq_zero {X Y x y : ℝ} {A D : ℕ} {E : ℤ}
    (hirr : Irrational (Y / X)) (hX0 : X ≠ 0) (hy0 : y ≠ 0)
    (hX : X = (A : ℝ) * x + (E : ℝ) * y) (hY : Y = (D : ℝ) * y)
    {m n : ℤ} (hrel : (m : ℝ) * x + (n : ℝ) * y = 0) : m = 0 ∧ n = 0 := by
  have hm : m = 0 := by
    by_contra hm
    let z : ℤ := m * E - (A : ℤ) * n
    have heq : (m : ℝ) * X = (z : ℝ) * y := by
      dsimp [z]
      push_cast
      linear_combination (m : ℝ) * hX + (A : ℝ) * hrel
    have hz : z ≠ 0 := by
      intro hz
      have hmX : (m : ℝ) * X = 0 := by simpa [hz] using heq
      exact (mul_ne_zero (by exact_mod_cast hm) hX0) hmX
    apply hirr.ne_rational ((D : ℤ) * m) z
    apply (div_eq_div_iff hX0 (by exact_mod_cast hz)).mpr
    push_cast
    rw [hY]
    linear_combination -(D : ℝ) * heq
  refine ⟨hm, ?_⟩
  have hn : (n : ℝ) * y = 0 := by simpa [hm] using hrel
  exact_mod_cast (mul_eq_zero.mp hn).resolve_right hy0

def integerPairSpan (x y : ℝ) : Submodule ℤ ℝ :=
  Submodule.span ℤ ({x, y} : Set ℝ)

/-- Halving the first basis direction, possibly after adding
an integer multiple of the second, strictly enlarges the lattice. -/
theorem integerPairSpan_half_add_strict {x y : ℝ}
    (hind : ∀ m n : ℤ, (m : ℝ) * x + (n : ℝ) * y = 0 → m = 0 ∧ n = 0)
    (e : ℤ) :
    integerPairSpan x y < integerPairSpan ((x + (e : ℝ) * y) / 2) y := by
  have hle : integerPairSpan x y ≤ integerPairSpan ((x + (e : ℝ) * y) / 2) y := by
    apply Submodule.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · apply Submodule.mem_span_pair.mpr
      refine ⟨2, -e, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_ofNat, Int.cast_neg]
      ring
    · have hz' : z = y := Set.mem_singleton_iff.mp hz
      rw [hz']
      exact Submodule.subset_span (by simp)
  apply lt_of_le_of_ne hle
  intro heq
  have hnew : (x + (e : ℝ) * y) / 2 ∈
      integerPairSpan ((x + (e : ℝ) * y) / 2) y := Submodule.subset_span (by simp)
  rw [← heq] at hnew
  obtain ⟨m, n, hmn⟩ := Submodule.mem_span_pair.mp hnew
  simp only [zsmul_eq_mul] at hmn
  have hrel : (((2 * m - 1 : ℤ) : ℝ)) * x + (((2 * n - e : ℤ) : ℝ)) * y = 0 := by
    push_cast
    linear_combination 2 * hmn
  have hbad := (hind (2 * m - 1) (2 * n - e) hrel).1
  omega

/-- The corresponding strict step for the second basis direction. -/
theorem integerPairSpan_half_right_strict {x y : ℝ}
    (hind : ∀ m n : ℤ, (m : ℝ) * x + (n : ℝ) * y = 0 → m = 0 ∧ n = 0) :
    integerPairSpan x y < integerPairSpan x (y / 2) := by
  have hswap : ∀ m n : ℤ, (m : ℝ) * y + (n : ℝ) * x = 0 → m = 0 ∧ n = 0 := by
    intro m n h
    have hh := hind n m (by simpa only [add_comm] using h)
    exact ⟨hh.2, hh.1⟩
  simpa [integerPairSpan, Set.pair_comm] using integerPairSpan_half_add_strict hswap 0

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.finite_integral_house_le
#print axioms LambertDigits.Transcendence.LinearForms.triangular_int_relation_eq_zero
#print axioms LambertDigits.Transcendence.LinearForms.integerPairSpan_half_add_strict
#print axioms LambertDigits.Transcendence.LinearForms.integerPairSpan_half_right_strict
