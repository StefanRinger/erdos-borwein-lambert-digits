import LambertDigits.Additive.Model.Truncation

/-!
# Component 2: nonvalues through truncation

The error constant is made small in the order used in the paper:
first the prime-square tail through P, then the finitely many high powers
through k. Only then is the scale chosen for this fixed truncation.
No uniformity in the function is used.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive.Model

theorem dyadic_lower_bound_from_truncation {w : ℕ → ℕ}
    (hw : Class w) (d : ℝ)
    (hcuts : ∀ P k : ℕ, 2 ≤ P → 1 ≤ k →
      dyadicLowerBound (truncation w P k) d) :
    dyadicLowerBound w d := by
  intro ε hε
  obtain ⟨P, hP, k, hk, hdelta⟩ :=
    LambertDigits.Binary.exists_badTypeError_lt (ε := ε / 4) (by positivity) 2 1
  obtain ⟨Y0, hY0, hcut⟩ := hcuts P k hP hk (ε / 2) (by positivity)
  refine ⟨Y0, hY0, ?_⟩
  intro Y hY
  have hY1 : 1 ≤ Y := hY0.trans hY
  have hYnonneg : 0 ≤ Y := by linarith
  have hcompare := Vdyadic_compare_of_agree_off_wild w (truncation w P k) P k
    (fun _ hn hgood => truncation_eq_of_not_wild hw P k hn hgood) hY1
  have hmain := hcut Y hY
  have herror := mul_le_mul_of_nonneg_right hdelta.le hYnonneg
  nlinarith

theorem dyadic_lower_bound_from_tame_case {w : ℕ → ℕ}
    (hw : Class w) (d : ℝ)
    (hZahm : ∀ f : ℕ → ℕ, Class f → tame f → dyadicLowerBound f d) :
    dyadicLowerBound w d := by
  apply dyadic_lower_bound_from_truncation hw d
  intro P k _hP hk
  exact hZahm _ (truncation_class hw P hk) (truncation_tame w P k)

theorem lower_density_from_tame_case {w : ℕ → ℕ}
    (hw : Class w) (d : ℝ)
    (hZahm : ∀ f : ℕ → ℕ, Class f → tame f → dyadicLowerBound f d) :
    d ≤ LambertDigits.Arithmetic.Model.lowerNaturalDensity (LambertDigits.Arithmetic.Model.positiveImage (shift w))ᶜ :=
  lowerDensity_of_global w d
    (global_of_dyadic w d (dyadic_lower_bound_from_tame_case hw d hZahm))

#print axioms dyadic_lower_bound_from_truncation
#print axioms dyadic_lower_bound_from_tame_case
#print axioms lower_density_from_tame_case

end LambertDigits.Additive.Model
