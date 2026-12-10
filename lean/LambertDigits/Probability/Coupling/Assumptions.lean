import LambertDigits.Arithmetic.Model.Assumptions

/-! All inputs are propositions and occur exclusively as theorem parameters.
This file declares no axiom. The four original kernel contracts are proved
in this library from the corresponding LambertDigits.Probability theorems.
The remaining mathematical inputs are the model lemma numbered 2.6 (or its
uniform version), with EPSLinear additionally required for Theorem.
EPSMinusLinear applies exclusively to the optional minus multiplicity
statement and is not attributed to any literature on the plus case.
-/

namespace LambertDigits.Probability.Coupling

abbrev modelAssumption : Prop := LambertDigits.Arithmetic.Model.modelLemma26
abbrev uniformModelAssumption : Prop := LambertDigits.Arithmetic.Model.modelLemma26Uniform
abbrev epsLiteratureAssumption : Prop := LambertDigits.Arithmetic.Model.EPSLinear
abbrev optionalMinusPairAssumption : Prop := LambertDigits.Arithmetic.Model.EPSMinusLinear

end LambertDigits.Probability.Coupling
