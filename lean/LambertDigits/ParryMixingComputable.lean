import LambertDigits.Pisot.Rates.ParryConstantsExtraction

/-! # The explicitly conditional algorithmic Parry specification -/

noncomputable section
open LambertDigits.Pisot.Geometry
namespace LambertDigits

/-- `lem:parry-mixing`, effectiveness clause only: the
mathematical inequalities are proved by `parry_gibbs_mixing`.
The input to this implication is supplied by
`LambertDigits.Pisot.Rates.Effective.computable_parry_constants`.
-/
theorem parry_gibbs_mixing_computable
    (hcompute : LambertDigits.Pisot.Rates.HasComputableParryConstants)
    {β : ℝ} (hβ : IsPisot β) :
    ∃ program : ℕ → ℕ, Computable program ∧
      LambertDigits.Pisot.Rates.RationalParryConstantsValid β
        (LambertDigits.Pisot.Rates.parryProgramConstants program
          (LambertDigits.Pisot.Rates.minimalPolynomialCode β)) :=
  LambertDigits.Pisot.Rates.computable_parry_constants_spec hcompute hβ

end LambertDigits
#print axioms LambertDigits.parry_gibbs_mixing_computable
