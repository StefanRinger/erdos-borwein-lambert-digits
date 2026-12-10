import LambertDigits.Pisot.Effective.GridCover

/-! # Certified uniform approximation of the conjugates of a Pisot number -/

open LambertDigits.Pisot.Geometry
namespace LambertDigits.Pisot.Rates.Effective

theorem Grid.decode (n i p : ℕ) :
    conjugateProgramValue program n i p = dyadicValue n i p := by
  simp only [conjugateProgramValue, program, Nat.unpair_pair, output, Encodable.encodek,
    Option.getD_some, dyadicValue, point, value, dyadic, Nat.cast_pow, Nat.cast_ofNat]

/-- The same certificate orders the roots at every requested precision. -/
theorem roots_of_code {β : ℝ} (hβ : IsPisot β) :
    ∃ c : ConjugateCertificate β, ∀ i p,
      ‖c.value i - conjugateProgramValue Grid.program (minimalPolynomialCode β) i.val p‖ ≤
        ((2 : ℝ)^p)⁻¹ := by
  obtain ⟨c⟩ := conjugateCertificate_nonempty hβ
  have h := Grid.covers hβ c
  obtain ⟨e,he⟩ := h.indexing
  refine ⟨⟨c.value ∘ e, c.injective.comp e.injective, fun i => c.root (e i),
    e.symm c.distinguished, ?_⟩, ?_⟩
  · rw [Function.comp_apply, Equiv.apply_symm_apply, c.distinguished_eq]
  · intro i p
    rw [Grid.decode]
    exact h.precise p (he i)

/-- A single primitive recursive program realizes the conjugate interface. -/
theorem computable_conjugate_extraction : HasComputableConjugateExtraction :=
  ⟨Grid.program, Grid.program_primrec.to_comp, fun _ hβ => roots_of_code hβ⟩

end LambertDigits.Pisot.Rates.Effective

#print axioms LambertDigits.Pisot.Rates.Effective.computable_conjugate_extraction
