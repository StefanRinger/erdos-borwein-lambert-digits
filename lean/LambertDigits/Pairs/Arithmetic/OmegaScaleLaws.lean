import LambertDigits.Pairs.Arithmetic.TamePlusSignedWindows
import LambertDigits.Pairs.Arithmetic.TameMinusLaws

/-! # Literal distinct-prime omega laws on the original selected scales -/

noncomputable section
open Filter Finset LambertDigits.Poisson.Hits
open scoped Topology BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Pairs.Arithmetic

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). Natural minus
subtraction agrees with the actual integer omega height at every source. -/
theorem omegaIntegerMinusCast (n : ℕ) :
    ((n-LambertDigits.Arithmetic.Model.omega n:ℕ):ℤ) = additiveMinusHeight LambertDigits.Arithmetic.Model.omega n := by
  have h := LambertDigits.Arithmetic.Model.two_mul_omega_le n
  exact Int.ofNat_sub (by omega : LambertDigits.Arithmetic.Model.omega n ≤ n)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). The literal
omega-minus counter includes exactly the complete positive-source fiber. -/
theorem omegaMinusCountInteger : omegaMinusCount = additiveMinusCount LambertDigits.Arithmetic.Model.omega := by
  funext m
  let T := (Icc 1 (2*m)).filter fun n => n-LambertDigits.Arithmetic.Model.omega n=m
  have hs (n : ℕ) : n ∈ T ↔ 0<n ∧ additiveMinusHeight LambertDigits.Arithmetic.Model.omega n=(m:ℤ) := by
    simp only [T,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨hn,_⟩,he⟩
      refine ⟨by omega,?_⟩
      rw [← omegaIntegerMinusCast,he]
    · rintro ⟨hn,he⟩
      have heN : n-LambertDigits.Arithmetic.Model.omega n=m := by
        apply Int.ofNat_inj.mp
        simpa only [omegaIntegerMinusCast] using he
      have hb := LambertDigits.Arithmetic.Model.two_mul_omega_le n
      exact ⟨⟨by omega,by omega⟩,heN⟩
  change T.card=Nat.card {n:ℕ // 0<n ∧ additiveMinusHeight LambertDigits.Arithmetic.Model.omega n=(m:ℤ)}
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight hs)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). The actual
integer-minus collision function is exactly the literal omega function. -/
theorem omegaMinusCollisionInteger : additiveMinusCollision LambertDigits.Arithmetic.Model.omega = LambertDigits.Arithmetic.Model.Cminus := by
  funext Y
  unfold additiveMinusCollision LambertDigits.Arithmetic.Model.Cminus LambertDigits.Arithmetic.Model.intervalCollisionCountMinus
    LambertDigits.Arithmetic.Model.collisionPairsMinus LambertDigits.Arithmetic.Model.hMinus
  congr 2
  apply congrArg Finset.card
  apply filter_congr
  intro p hp
  rw [← omegaIntegerMinusCast,← omegaIntegerMinusCast]
  exact and_congr_right (fun _ => Int.natCast_inj)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). No change of
source scales, endpoints or positive-part placement enters the omega-minus input. -/
theorem omegaMinusExcessInteger : additiveMinusExcess LambertDigits.Arithmetic.Model.omega = LambertDigits.Sieve.Shared.excessMinus := by
  rw [additiveMinusExcess,omegaMinusCollisionInteger,unmarkedDilationExcessMinus]

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). The tame-plus
excess specializes exactly to the original omega-plus excess. -/
theorem omegaPlusExcessInteger : LambertDigits.Additive.Model.excessF LambertDigits.Arithmetic.Model.omega = LambertDigits.Sieve.Shared.excessPlus := by
  funext Y
  rw [LambertDigits.Additive.Model.excess_f_eq]
  rfl

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). The literal
omega-plus preimage windows converge on the supplied original scale set. -/
theorem omegaPlusWindowsOnScales (Ys : Set ℝ)
    (hex : Tendsto LambertDigits.Sieve.Shared.excessPlus (atTop ⊓ 𝓟 Ys) (𝓝 0)) :
    windowPoissonOn omegaPlusCount Ys := by
  have hc : omegaPlusCount=LambertDigits.Additive.Model.H LambertDigits.Arithmetic.Model.omega := rfl
  rw [hc]
  apply tamePlusWindowsOfExcess LambertDigits.Additive.Model.omega_class LambertDigits.Additive.Model.omega_tame
  rwa [omegaPlusExcessInteger]

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). The separate
literal omega-minus windows converge on the same supplied scale set. -/
theorem omegaMinusWindowsOnScales (Ys : Set ℝ)
    (hex : Tendsto LambertDigits.Sieve.Shared.excessMinus (atTop ⊓ 𝓟 Ys) (𝓝 0)) :
    windowPoissonOn omegaMinusCount Ys := by
  rw [omegaMinusCountInteger]
  apply tameMinusWindowsOfExcess LambertDigits.Additive.Model.omega_class LambertDigits.Additive.Model.omega_tame
  rwa [omegaMinusExcessInteger]

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). The signed
mean alternative for the literal omega-plus map on its chosen scales. -/
theorem omegaPlusWindowsOfSignedUpper (Ys : Set ℝ)
    (hu : limsup (fun Y : ℝ => (tamePlusSignedExcess LambertDigits.Arithmetic.Model.omega Y:EReal))
      (atTop ⊓ 𝓟 Ys) ≤ 0) : windowPoissonOn omegaPlusCount Ys := by
  have hc : omegaPlusCount=LambertDigits.Additive.Model.H LambertDigits.Arithmetic.Model.omega := rfl
  rw [hc]
  exact tamePlusWindowsOfSignedUpper LambertDigits.Additive.Model.omega_class LambertDigits.Additive.Model.omega_tame Ys hu

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). The signed
mean alternative for the separate literal omega-minus map. -/
theorem omegaMinusWindowsOfSignedUpper (Ys : Set ℝ)
    (hu : limsup (fun Y : ℝ => (tameMinusSignedExcess LambertDigits.Arithmetic.Model.omega Y:EReal))
      (atTop ⊓ 𝓟 Ys) ≤ 0) : windowPoissonOn omegaMinusCount Ys := by
  rw [omegaMinusCountInteger]
  exact tameMinusWindowsOfSignedUpper LambertDigits.Additive.Model.omega_class LambertDigits.Additive.Model.omega_tame Ys hu

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). The literal
omega-plus joint preimage vector has the independent Poisson weak limit. -/
theorem omegaPlusJointOnScales (Ys : Set ℝ)
    (hex : Tendsto LambertDigits.Sieve.Shared.excessPlus (atTop ⊓ 𝓟 Ys) (𝓝 0))
    {R : ℕ} (rho : Fin R → ℤ) (hrho : Function.Injective rho) :
    Tendsto (scalesVectorDistribution (countAtShift omegaPlusCount rho))
      (atTop ⊓ 𝓟 Ys) (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin R => 1))) :=
  patterns_poisson_weak (omegaPlusWindowsOnScales Ys hex) rho hrho

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). The literal
omega-minus joint preimage vector uses its own source excess and law. -/
theorem omegaMinusJointOnScales (Ys : Set ℝ)
    (hex : Tendsto LambertDigits.Sieve.Shared.excessMinus (atTop ⊓ 𝓟 Ys) (𝓝 0))
    {R : ℕ} (rho : Fin R → ℤ) (hrho : Function.Injective rho) :
    Tendsto (scalesVectorDistribution (countAtShift omegaMinusCount rho))
      (atTop ⊓ 𝓟 Ys) (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin R => 1))) :=
  patterns_poisson_weak (omegaMinusWindowsOnScales Ys hex) rho hrho

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). The signed
mean suffices for the actual omega-plus joint preimage vector. -/
theorem omegaPlusJointOfSignedUpper (Ys : Set ℝ)
    (hu : limsup (fun Y : ℝ => (tamePlusSignedExcess LambertDigits.Arithmetic.Model.omega Y:EReal))
      (atTop ⊓ 𝓟 Ys) ≤ 0) {R : ℕ} (rho : Fin R → ℤ) (hrho : Function.Injective rho) :
    Tendsto (scalesVectorDistribution (countAtShift omegaPlusCount rho))
      (atTop ⊓ 𝓟 Ys) (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin R => 1))) :=
  patterns_poisson_weak (omegaPlusWindowsOfSignedUpper Ys hu) rho hrho

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). The signed
mean suffices for the separate actual omega-minus joint preimage vector. -/
theorem omegaMinusJointOfSignedUpper (Ys : Set ℝ)
    (hu : limsup (fun Y : ℝ => (tameMinusSignedExcess LambertDigits.Arithmetic.Model.omega Y:EReal))
      (atTop ⊓ 𝓟 Ys) ≤ 0) {R : ℕ} (rho : Fin R → ℤ) (hrho : Function.Injective rho) :
    Tendsto (scalesVectorDistribution (countAtShift omegaMinusCount rho))
      (atTop ⊓ 𝓟 Ys) (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin R => 1))) :=
  patterns_poisson_weak (omegaMinusWindowsOfSignedUpper Ys hu) rho hrho

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.omegaPlusWindowsOnScales
#print axioms LambertDigits.Pairs.Arithmetic.omegaMinusWindowsOnScales
#print axioms LambertDigits.Pairs.Arithmetic.omegaMinusWindowsOfSignedUpper
