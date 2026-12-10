import LambertDigits.Partial.ActiveLowProxy
import LambertDigits.Pairs.Arithmetic.ArithmeticInterfacePairFibers

/-!
# Exact active physical heights

The general residue-class identity, without a logarithmic conclusion.
-/

noncomputable section

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), exact active-height identity
used to reconstruct each actual cutoff coefficient.
-/
theorem active_physicalHeight_eq (r n : ℕ) :
    PartiallyActiveField.physicalHeight d.activeOmegaData r n =
      d.activeProxyHeight r n := by
  unfold PartiallyActiveField.physicalHeight activeProxyHeight
  rw [d.active_omega_data_exponent, Nat.cast_mul]

end LambertDigits.NumberFields.Galois.PartiallyActiveData
