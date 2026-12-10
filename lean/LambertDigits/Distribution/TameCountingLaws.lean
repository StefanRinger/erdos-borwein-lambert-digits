import LambertDigits.Pairs.Arithmetic.TamePlusSignedWindows
import LambertDigits.Pairs.Arithmetic.TameMinusLaws
import LambertDigits.Pairs.Arithmetic.OmegaScaleLaws

/-! # The original separate tame-plus and tame-minus counting laws -/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Distribution

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). The original plus excess is unchanged.
-/
alias omegaPlusJointOnScales := LambertDigits.Pairs.Arithmetic.omegaPlusJointOnScales

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). The original minus counter is literal.
-/
alias omegaMinusJointOnScales := LambertDigits.Pairs.Arithmetic.omegaMinusJointOnScales

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). The signed original source mean suffices for this separate map.
-/
alias omegaPlusJointOfSignedUpper := LambertDigits.Pairs.Arithmetic.omegaPlusJointOfSignedUpper

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). The signed original source mean and selected scales are preserved.
-/
alias omegaMinusJointOfSignedUpper := LambertDigits.Pairs.Arithmetic.omegaMinusJointOfSignedUpper

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), tame-plus extension. No AS or correlation input occurs in this original-scale joint law.
-/
alias tamePlusJointOnScales := LambertDigits.Pairs.Arithmetic.tamePlusJointOnScales

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), tame-plus extension. The source mean has its positive parts omitted as.
-/
alias tamePlusJointOfSignedUpper := LambertDigits.Pairs.Arithmetic.tamePlusJointOfSignedUpper

/-- Paper: cor:res-natural-conditional (Corollary 3.10), tame-plus extension. Both actual dyadic and natural-prefix joint frequencies are included.
-/
alias tamePlusNaturalWordsOfExcess := LambertDigits.Pairs.Arithmetic.tamePlusNaturalWordsOfExcess

/-- Paper: cor:res-natural-conditional (Corollary 3.10), tame-plus extension. The actual all-scale signed source mean is sufficient.
-/
alias tamePlusNaturalWordsOfSignedUpper := LambertDigits.Pairs.Arithmetic.tamePlusNaturalWordsOfSignedUpper

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), tame-minus extension. The target counts all positive sources of the genuine integer minus height.
-/
alias tameMinusJointOnScales := LambertDigits.Pairs.Arithmetic.tameMinusJointOnScales

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), tame-minus extension. The original signed mean and scale set remain unchanged.
-/
alias tameMinusJointOfSignedUpper := LambertDigits.Pairs.Arithmetic.tameMinusJointOfSignedUpper

/-- Paper: cor:res-natural-conditional (Corollary 3.10), tame-minus extension. Separate minus laws include all actual natural-prefix word frequencies.
-/
alias tameMinusNaturalWordsOfExcess := LambertDigits.Pairs.Arithmetic.tameMinusNaturalWordsOfExcess

/-- Paper: cor:res-natural-conditional (Corollary 3.10), tame-minus extension. No correlation input is used.
-/
alias tameMinusNaturalWordsOfSignedUpper := LambertDigits.Pairs.Arithmetic.tameMinusNaturalWordsOfSignedUpper

/-- Paper: cor:res-natural-conditional (Corollary 3.10), tame-minus extension. These are the four actual original minus-pair criteria, with no extra bound.
-/
alias tameMinusPairCriteria := LambertDigits.Pairs.Arithmetic.tameMinusPairCriteria

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), multiplicity-Omega
plus example. Source declaration: LambertDigits.Pairs.Arithmetic.bigOmegaPlusCount. This is
the explicit Finset counter for positive sources n+Omega(n)=m.
-/
abbrev bigOmegaPlusCount := LambertDigits.Pairs.Arithmetic.bigOmegaPlusCount

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), multiplicity-Omega
minus example. Source declaration: LambertDigits.Pairs.Arithmetic.bigOmegaMinusCount. This
explicit Finset counter has proved complete source cutoff 2m.
-/
abbrev bigOmegaMinusCount := LambertDigits.Pairs.Arithmetic.bigOmegaMinusCount

/-- Paper: cor:res-natural-conditional (Corollary 3.10), multiplicity-Omega
plus example. Source declaration: LambertDigits.Pairs.Arithmetic.bigOmegaPlusPairs. Both
original positive sources are bounded by X and each pair is unordered.
-/
abbrev bigOmegaPlusPairs := LambertDigits.Pairs.Arithmetic.bigOmegaPlusPairs

/-- Paper: cor:res-natural-conditional (Corollary 3.10), multiplicity-Omega
minus example. Source declaration: LambertDigits.Pairs.Arithmetic.bigOmegaMinusPairs. This
uses the separate literal minus height equality.
-/
abbrev bigOmegaMinusPairs := LambertDigits.Pairs.Arithmetic.bigOmegaMinusPairs

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), multiplicity-Omega
plus example.
-/
alias bigOmegaPlusWindowsOfExcess := LambertDigits.Pairs.Arithmetic.bigOmegaPlusWindowsOfExcess

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), multiplicity-Omega
plus example.
-/
alias bigOmegaPlusWindowsOfSignedUpper := LambertDigits.Pairs.Arithmetic.bigOmegaPlusWindowsOfSignedUpper

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), multiplicity-Omega
minus example.
-/
alias bigOmegaMinusWindowsOfExcess := LambertDigits.Pairs.Arithmetic.bigOmegaMinusWindowsOfExcess

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), multiplicity-Omega
minus example.
-/
alias bigOmegaMinusWindowsOfSignedUpper := LambertDigits.Pairs.Arithmetic.bigOmegaMinusWindowsOfSignedUpper

/-- Paper: cor:res-natural-conditional (Corollary 3.10), multiplicity-Omega
plus example.
-/
alias bigOmegaPlusNaturalWordsOfExcess := LambertDigits.Pairs.Arithmetic.bigOmegaPlusNaturalWordsOfExcess

/-- Paper: cor:res-natural-conditional (Corollary 3.10), multiplicity-Omega
minus example.
-/
alias bigOmegaMinusNaturalWordsOfExcess := LambertDigits.Pairs.Arithmetic.bigOmegaMinusNaturalWordsOfExcess

/-- Paper: cor:res-natural-conditional (Corollary 3.10), multiplicity-Omega
plus example. The source counter remains literal.
-/
theorem bigOmegaPlusNaturalWordsOfSignedUpper
    (hu : limsup (fun Y : ℝ =>
      (LambertDigits.Pairs.Arithmetic.tamePlusSignedExcess ArithmeticFunction.cardFactors Y : EReal)) atTop ≤ 0) :
    LambertDigits.Pairs.Arithmetic.UnmarkedNaturalWordLaws bigOmegaPlusCount := by
  change LambertDigits.Pairs.Arithmetic.UnmarkedNaturalWordLaws LambertDigits.Pairs.Arithmetic.bigOmegaPlusCount
  rw [LambertDigits.Pairs.Arithmetic.bigOmegaPlusCountEq]
  exact LambertDigits.Pairs.Arithmetic.tamePlusNaturalWordsOfSignedUpper LambertDigits.Pairs.Arithmetic.bigOmegaClass LambertDigits.Pairs.Arithmetic.bigOmegaTame hu

/-- Paper: cor:res-natural-conditional (Corollary 3.10), multiplicity-Omega
minus example. The full literal minus fibers are used.
-/
theorem bigOmegaMinusNaturalWordsOfSignedUpper
    (hu : limsup (fun Y : ℝ =>
      (LambertDigits.Pairs.Arithmetic.tameMinusSignedExcess ArithmeticFunction.cardFactors Y : EReal)) atTop ≤ 0) :
    LambertDigits.Pairs.Arithmetic.UnmarkedNaturalWordLaws bigOmegaMinusCount := by
  change LambertDigits.Pairs.Arithmetic.UnmarkedNaturalWordLaws LambertDigits.Pairs.Arithmetic.bigOmegaMinusCount
  rw [LambertDigits.Pairs.Arithmetic.bigOmegaMinusCountEq]
  exact LambertDigits.Pairs.Arithmetic.tameMinusNaturalWordsOfSignedUpper LambertDigits.Pairs.Arithmetic.bigOmegaClass LambertDigits.Pairs.Arithmetic.bigOmegaTame hu

/-- Paper: cor:res-natural-conditional (Corollary 3.10), multiplicity-Omega
minus example. The literal actual unordered pair upper half gives all natural words.
-/
alias bigOmegaMinusNaturalWordsOfUpper := LambertDigits.Pairs.Arithmetic.bigOmegaMinusNaturalWordsOfUpper

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.tamePlusJointOnScales
#print axioms LambertDigits.Distribution.tamePlusJointOfSignedUpper
#print axioms LambertDigits.Distribution.tameMinusJointOnScales
#print axioms LambertDigits.Distribution.tameMinusJointOfSignedUpper
#print axioms LambertDigits.Distribution.bigOmegaPlusNaturalWordsOfSignedUpper
#print axioms LambertDigits.Distribution.bigOmegaMinusNaturalWordsOfSignedUpper
