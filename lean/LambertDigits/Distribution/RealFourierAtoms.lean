import LambertDigits.Foundations.Analytic.RealPaperFourierChain

namespace LambertDigits.Distribution

/-- Paper: zero:local, the full supremum, Fourier
integral, reciprocal-standard-deviation and active-mass chain at every
large real scale for any divergent active set.
Source declaration: `LambertDigits.Foundations.Analytic.realZeroFourierChain`.
-/
alias zeroCountFourierChain := LambertDigits.Foundations.Analytic.realZeroFourierChain

/-- Paper: zero:local, the same complete chain for
the literal paper window and its independent core count, without a
change of source scale or prime-window boundary.
Source declaration: `LambertDigits.Foundations.Analytic.realPaperFourierChain`.
-/
alias paperZeroCountFourierChain := LambertDigits.Foundations.Analytic.realPaperFourierChain

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.zeroCountFourierChain
#print axioms LambertDigits.Distribution.paperZeroCountFourierChain
