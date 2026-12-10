import LambertDigits.Applications.Extensions.Assumptions

/-! Named literature contracts used by LambertDigits.Foundations.Analytic. This module
asserts no contract and introduces no axiom. The sole entry is
an exact central alias of the Maxfield contract.
-/
noncomputable section
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:normal-transfers (Lemma A.3(a)). Exact collection alias
of Maxfield's cited rational multiplication statement. Integer and
rational translation and positive-base-power transfer are proved
separately. No stronger affine input is assumed. -/
abbrev RationalMultiplicationNormalTransfer : Prop :=
  LambertDigits.Applications.Extensions.RationalMultiplicationNormalTransfer

end LambertDigits.Foundations.Analytic
