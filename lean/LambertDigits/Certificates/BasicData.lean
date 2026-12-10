import LambertDigits.Certificates.Constants.NumericalValues

/-! The two actual half-open zero-cylinder masses of the paper. -/

namespace LambertDigits.Certificates

noncomputable def pZeroQTwo : ℝ :=
  LambertDigits.Digits.Laws.unmarkedCircleLaw.real (Set.Ico (0 : ℝ) (1 / 2))

noncomputable def pZeroErdosBorwein : ℝ :=
  (LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity
    LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real (Set.Ico (0 : ℝ) (1 / 2))

end LambertDigits.Certificates
