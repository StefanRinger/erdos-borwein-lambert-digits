import LambertDigits.Pairs.Arithmetic.TameMinusWindows
import LambertDigits.Pairs.Arithmetic.TameMinusCriteria

/-! # The genuine tame-minus joint laws and multiplicity-Omega example -/

noncomputable section
open Filter LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical

namespace LambertDigits.Pairs.Arithmetic

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), final paragraph.
All true tame-minus windows on the original selected scale set. -/
theorem tameMinusWindowsOfExcess {f : ℕ → ℕ}
    (hf : LambertDigits.Additive.Model.Class f) (hz : LambertDigits.Additive.Model.tame f) (Ys : Set ℝ)
    (hex : Tendsto (additiveMinusExcess f) (atTop ⊓ 𝓟 Ys) (𝓝 0)) :
    windowPoissonOn (additiveMinusCount f) Ys := by
  obtain ⟨C,hC1,hC⟩ := hz
  intro R hR theta
  exact tameMinusCharacteristicOfExcess f hf C hC1 hC inf_le_left hex R (by omega) theta

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), final paragraph.
The true joint Poisson law also follows from the signed mean limsup
condition, with no change of scales. -/
theorem tameMinusWindowsOfSignedUpper {f : ℕ → ℕ}
    (hf : LambertDigits.Additive.Model.Class f) (hz : LambertDigits.Additive.Model.tame f) (Ys : Set ℝ)
    (hu : limsup (fun Y : ℝ => (tameMinusSignedExcess f Y : EReal))
      (atTop ⊓ 𝓟 Ys) ≤ 0) : windowPoissonOn (additiveMinusCount f) Ys := by
  obtain ⟨C,hC1,hC⟩ := hz
  intro R hR theta
  exact tameMinusCharacteristicOfSignedUpper f hf C hC1 hC inf_le_left hu R (by omega) theta

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), final paragraph.
Every fixed injective pattern of actual preimage counts has the genuine
independent Poisson weak limit under its original positive excess. -/
theorem tameMinusJointOnScales {f : ℕ → ℕ}
    (hf : LambertDigits.Additive.Model.Class f) (hz : LambertDigits.Additive.Model.tame f) (Ys : Set ℝ)
    (hex : Tendsto (additiveMinusExcess f) (atTop ⊓ 𝓟 Ys) (𝓝 0))
    {R : ℕ} (rho : Fin R → ℤ) (hrho : Function.Injective rho) :
    Tendsto (scalesVectorDistribution (countAtShift (additiveMinusCount f) rho))
      (atTop ⊓ 𝓟 Ys) (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin R => 1))) :=
  patterns_poisson_weak (tameMinusWindowsOfExcess hf hz Ys hex) rho hrho

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), final paragraph.
The same actual joint weak limit from the signed mean condition. -/
theorem tameMinusJointOfSignedUpper {f : ℕ → ℕ}
    (hf : LambertDigits.Additive.Model.Class f) (hz : LambertDigits.Additive.Model.tame f) (Ys : Set ℝ)
    (hu : limsup (fun Y : ℝ => (tameMinusSignedExcess f Y : EReal))
      (atTop ⊓ 𝓟 Ys) ≤ 0) {R : ℕ} (rho : Fin R → ℤ) (hrho : Function.Injective rho) :
    Tendsto (scalesVectorDistribution (countAtShift (additiveMinusCount f) rho))
      (atTop ⊓ 𝓟 Ys) (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin R => 1))) :=
  patterns_poisson_weak (tameMinusWindowsOfSignedUpper hf hz Ys hu) rho hrho

/-- Paper: cor:res-natural-conditional (Corollary 3.10), tame-minus
extension. All actual dyadic and natural-prefix word laws follow from
the all-scale positive excess condition.
-/
theorem tameMinusNaturalWordsOfExcess {f : ℕ → ℕ}
    (hf : LambertDigits.Additive.Model.Class f) (hz : LambertDigits.Additive.Model.tame f)
    (hex : Tendsto (additiveMinusExcess f) atTop (𝓝 0)) :
    UnmarkedNaturalWordLaws (additiveMinusCount f) := by
  apply naturalWordsOfWindows
  exact tameMinusWindowsOfExcess hf hz Set.univ (by simpa using hex)

/-- Paper: cor:res-natural-conditional (Corollary 3.10), tame-minus
extension. The actual signed all-scale pair mean also suffices for
every dyadic and natural-prefix word law.
-/
theorem tameMinusNaturalWordsOfSignedUpper {f : ℕ → ℕ}
    (hf : LambertDigits.Additive.Model.Class f) (hz : LambertDigits.Additive.Model.tame f)
    (hu : limsup (fun Y : ℝ => (tameMinusSignedExcess f Y : EReal)) atTop ≤ 0) :
    UnmarkedNaturalWordLaws (additiveMinusCount f) := by
  apply naturalWordsOfWindows
  exact tameMinusWindowsOfSignedUpper hf hz Set.univ (by simpa using hu)

/-- Paper: cor:res-natural-conditional (Corollary 3.10), tame-minus
extension. Its literal cumulative pair upper bound alone suffices.
-/
theorem tameMinusNaturalWordsOfUpper {f : ℕ → ℕ}
    (hf : LambertDigits.Additive.Model.Class f) (hz : LambertDigits.Additive.Model.tame f)
    (hu : limsup (fun X : ℝ => (((additiveMinusPairs f X:ℝ)/X):EReal)) atTop ≤ (1/2:EReal)) :
    UnmarkedNaturalWordLaws (additiveMinusCount f) := by
  obtain ⟨C,hC1,hC⟩ := hz
  exact tameMinusNaturalWordsOfExcess hf ⟨C,hC1,hC⟩
    ((tameMinusPairCriteria f hf C hC1 hC).1.mpr hu)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the literal
Omega-minus example, including multiplicities and both true endpoints. -/
theorem bigOmegaMinusWindowsOfExcess (Ys : Set ℝ)
    (hex : Tendsto (additiveMinusExcess ArithmeticFunction.cardFactors)
      (atTop ⊓ 𝓟 Ys) (𝓝 0)) : windowPoissonOn bigOmegaMinusCount Ys := by
  rw [bigOmegaMinusCountEq]
  exact tameMinusWindowsOfExcess bigOmegaClass bigOmegaTame Ys hex

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the literal
Omega-minus example under the weaker signed mean criterion. -/
theorem bigOmegaMinusWindowsOfSignedUpper (Ys : Set ℝ)
    (hu : limsup (fun Y : ℝ => (tameMinusSignedExcess ArithmeticFunction.cardFactors Y : EReal))
      (atTop ⊓ 𝓟 Ys) ≤ 0) : windowPoissonOn bigOmegaMinusCount Ys := by
  rw [bigOmegaMinusCountEq]
  exact tameMinusWindowsOfSignedUpper bigOmegaClass bigOmegaTame Ys hu

/-- Paper: cor:res-natural-conditional (Corollary 3.10), the literal
Omega-minus example. Actual dyadic and natural-prefix joint frequencies
follow from its original all-scale excess.
-/
theorem bigOmegaMinusNaturalWordsOfExcess
    (hex : Tendsto (additiveMinusExcess ArithmeticFunction.cardFactors) atTop (𝓝 0)) :
    UnmarkedNaturalWordLaws bigOmegaMinusCount := by
  rw [bigOmegaMinusCountEq]
  exact tameMinusNaturalWordsOfExcess bigOmegaClass bigOmegaTame hex

/-- Paper: cor:res-natural-conditional (Corollary 3.10), the literal
Omega-minus example. Its actual cumulative unordered pair upper half
implies every dyadic and natural-prefix joint word law.
-/
theorem bigOmegaMinusNaturalWordsOfUpper
    (hu : limsup (fun X : ℝ => (((bigOmegaMinusPairs X:ℝ)/X):EReal)) atTop ≤ (1/2:EReal)) :
    UnmarkedNaturalWordLaws bigOmegaMinusCount := by
  rw [bigOmegaMinusCountEq]
  apply tameMinusNaturalWordsOfUpper bigOmegaClass bigOmegaTame
  simpa only [bigOmegaMinusPairsEq] using hu

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.tameMinusJointOnScales
#print axioms LambertDigits.Pairs.Arithmetic.tameMinusJointOfSignedUpper
#print axioms LambertDigits.Pairs.Arithmetic.bigOmegaMinusNaturalWordsOfUpper
