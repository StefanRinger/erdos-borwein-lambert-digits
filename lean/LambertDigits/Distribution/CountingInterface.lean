import LambertDigits.Pairs.Arithmetic.Endpoints

/-! # The complete marked arithmetic and natural-frequency interface
-/
namespace LambertDigits.Distribution

/-- Paper: prop:arith-interface (Proposition 3.3).
-/
alias arithmeticCountingInterface := LambertDigits.Pairs.Arithmetic.arithmeticCountingInterface

/-- Paper: prop:arith-interface (Proposition 3.3), fully active data.
-/
alias fullyActiveArithmeticCountingInterface :=
  LambertDigits.Pairs.Arithmetic.fullyActiveArithmeticCountingInterface

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), fixed original scales.
-/
alias markedCountingLawsOnScales := LambertDigits.Pairs.Arithmetic.markedCountingLawsOnScales

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the common scale set.
-/
alias markedAllWindowsOnScales := LambertDigits.Pairs.Arithmetic.markedAllWindowsOnScales

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), signed mean criterion.
-/
alias markedCountingLawsOnScalesOfSignedMean :=
  LambertDigits.Pairs.Arithmetic.markedCountingLawsOnScalesOfSignedMean

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), same scales for every R.
-/
alias markedAllWindowsOnScalesOfSignedMean :=
  LambertDigits.Pairs.Arithmetic.markedAllWindowsOnScalesOfSignedMean

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
alias naturalCollisionFrequencies := LambertDigits.Pairs.Arithmetic.naturalCollisionFrequencies

/-- Paper: cor:res-natural-conditional (Corollary 3.10), cumulative upper test.
-/
alias naturalCollisionFrequenciesFromUpper :=
  LambertDigits.Pairs.Arithmetic.naturalCollisionFrequenciesFromUpper

/-- Paper: cor:res-natural-conditional (Corollary 3.10), fully active data.
-/
alias fullyActiveNaturalCollisionFrequencies :=
  LambertDigits.Pairs.Arithmetic.fullyActiveNaturalCollisionFrequencies

end LambertDigits.Distribution
