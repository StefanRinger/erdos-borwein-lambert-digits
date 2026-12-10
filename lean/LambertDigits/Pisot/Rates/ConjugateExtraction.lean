import LambertDigits.Pisot.Rates.ConjugateCertificate
import Mathlib.Computability.Partrec

/-! # The root-extraction interface

`thm:rate-pisot`, final effectiveness clause: the finite analytic
rate is proved from exact conjugate data. The representation
requirement below is met by the grid search in
`LambertDigits.Pisot.Effective.ConjugateProgram`.
-/

noncomputable section
open LambertDigits.Pisot.Geometry
namespace LambertDigits.Pisot.Rates

/-- Dense integer coefficient encoding of the actual minimal polynomial. -/
def minimalPolynomialCode (β : ℝ) : ℕ :=
  Encodable.encode ((List.range ((minpoly ℤ β).natDegree+1)).map
    (fun n => (minpoly ℤ β).coeff n))

/-- A program output interpreted as a dyadic complex approximation. -/
def conjugateProgramValue (program : ℕ → ℕ) (code index precision : ℕ) : ℂ :=
  let pair := Nat.unpair (program (Nat.pair code (Nat.pair index precision)))
  let re := (Encodable.decode (α := ℤ) pair.1).getD 0
  let im := (Encodable.decode (α := ℤ) pair.2).getD 0
  ((re : ℂ) + (im : ℂ)*Complex.I)/(2 : ℂ)^(precision+2)

/-- `thm:rate-pisot`, final effectiveness clause.
A single computable natural-number program
produces all conjugates of every Pisot minimal polynomial with the
displayed certified dyadic error. The proof is
`Effective.computable_conjugate_extraction`.
-/
def HasComputableConjugateExtraction : Prop :=
  ∃ program : ℕ → ℕ, Computable program ∧
    ∀ β : ℝ, IsPisot β → ∃ c : ConjugateCertificate β,
      ∀ i : Fin (pisotDegree β), ∀ n : ℕ,
        ‖c.value i - conjugateProgramValue program (minimalPolynomialCode β) i.val n‖ ≤
          ((2 : ℝ)^n)⁻¹

/-- The exact output contract retained when the named extraction
interface is supplied. The computability premise is not discarded. -/
theorem computable_conjugate_extraction_spec
    (hextract : HasComputableConjugateExtraction) {β : ℝ} (hβ : IsPisot β) :
    ∃ program : ℕ → ℕ, Computable program ∧ ∃ c : ConjugateCertificate β,
      ∀ i : Fin (pisotDegree β), ∀ n : ℕ,
        ‖c.value i - conjugateProgramValue program (minimalPolynomialCode β) i.val n‖ ≤
          ((2 : ℝ)^n)⁻¹ := by
  obtain ⟨program,hprogram,hroots⟩ := hextract
  exact ⟨program,hprogram,hroots β hβ⟩

end LambertDigits.Pisot.Rates
#print axioms LambertDigits.Pisot.Rates.computable_conjugate_extraction_spec
