import LambertDigits.Transcendence.LinearForms.Kernel
import LambertDigits.Transcendence.LinearForms.Parameter
import LambertDigits.Transcendence.LinearForms.Saturation
import LambertDigits.Transcendence.LinearForms.KummerJets
import LambertDigits.Transcendence.LinearForms.AuxiliaryFunctionExponent
import LambertDigits.Transcendence.LinearForms.ValueGap
import LambertDigits.Transcendence.LinearForms.AnalyticHalfLatticeStep
import LambertDigits.Transcendence.LinearForms.FiniteType
import LambertDigits.Transcendence.LinearForms.TriangleTransfer

/-! # The existing Baker proof at the finite-type interface

Only the nine modules consumed by the positive-prefactor lower bound are
imported. The proof of `algebraicLinearFormBound` is copied from
`LambertDigits.Transcendence.LinearForms.linear_form_bound_with_prefactor` without changing its
statement. The fully assembled Pisot and rational-case endpoints are not
needed for multiplicatively independent integer bases.
-/

noncomputable section

namespace LambertDigits.Resonance.Natural
open LambertDigits.Transcendence.LinearForms LambertDigits.Resonance.Geometry.Converse

/-- Paper: X:type, the existing two-logarithm input.
-/
theorem algebraicLinearFormBound
    (β : ℝ) (a : ℕ) (hβi : IsIntegral ℤ β) (hβ : 1 < β) (ha : 2 ≤ a)
    (hirr : Irrational (Real.log β / Real.log (a : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
        c * logarithmicHeight p q ^ (-C) ≤
          |(q : ℝ) * Real.log β - (p : ℝ) * Real.log (a : ℝ)| := by
  obtain ⟨b, A, D, E, hA, hD, hEneg, hloga, hlogβ⟩ :=
    saturation_reduction β a hβi hβ ha hirr
  apply linearForm_lower_bound_of_triangular
    (u := Real.log (b.u : ℝ)) (v := Real.log (b.v : ℝ))
    (A := A) (D := D) (E := E)
    (Real.log_pos (by exact_mod_cast (show 1 < a by omega)))
    (Real.log_pos hβ) hA hD hEneg hloga hlogβ
  simpa only [cwLinearForm] using
    baker_pair_linear_form_bound feldman_auxiliary_function algebraic_value_gap
      analytic_half_lattice_step kummer_parity_separation
      cw_parameter_arithmetic b

/-- Paper: X:type, the finite type used in Theorem.
-/
theorem finiteType_of_independent {a B : ℕ} (ha : 2 ≤ a) (hB : 2 ≤ B)
    (hind : MultiplicativelyIndependent a B) : HasFiniteType (logRatio a B) := by
  have hβ : 1 < (B : ℝ) := by exact_mod_cast (show 1 < B by omega)
  have hirr : Irrational (Real.log (B : ℝ) / Real.log (a : ℝ)) :=
    (irrational_logRatio_iff ha hB).mpr hind
  exact LambertDigits.Transcendence.LinearForms.log_ratio_finiteType_of_linearForm_lower_bound hβ ha
    (algebraicLinearFormBound (B : ℝ) a (isIntegral_natCast B) hβ ha hirr)

#print axioms algebraicLinearFormBound
#print axioms finiteType_of_independent

end LambertDigits.Resonance.Natural
