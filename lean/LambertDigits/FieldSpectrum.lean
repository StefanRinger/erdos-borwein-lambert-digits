import LambertDigits.NumberFields.Examples.ParityKernel

/-! # The binary parity kernel in the number-field spectrum -/
noncomputable section
namespace LambertDigits

/-- `lem:fields-spectrum` (the corresponding statement), in case II,
the actual parity character has a transitive kernel; every exponent outside
the kernel is one, and every exponent in it is even.
-/
theorem binary_parity_kernel_structure
    {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    [Nonempty X] [MulAction.IsPretransitive G X]
    (d : LambertDigits.NumberFields.Binary.BinaryActionData G X) (h : d.CaseII) :
    ∃ χ : G →* ℂ, (∀ σ, χ σ = (d.paritySign σ : ℂ)) ∧
      MulAction.IsPretransitive χ.ker X ∧
      (∀ σ, σ ∉ χ.ker → d.exponent σ = 1) ∧
      (∀ σ, σ ∈ χ.ker → Even (d.exponent σ)) :=
  LambertDigits.NumberFields.Examples.caseII_kernel_structure d h

end LambertDigits
