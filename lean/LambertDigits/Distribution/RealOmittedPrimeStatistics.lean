import LambertDigits.Foundations.Analytic.RealActiveStatistics
import LambertDigits.Foundations.Analytic.RealAdditiveStatistics

namespace LambertDigits.Distribution

/-- Paper: lem:rest, lem:var (Lemma F.2), the complete finite real
source statistics with the literal arithmetic sample and common center.
Source declaration: LambertDigits.Foundations.Analytic.realOutsideStatisticsFinite.
-/
alias omittedPrimeStatisticsFinite := LambertDigits.Foundations.Analytic.realOutsideStatisticsFinite

/-- Paper: lem:rest, lem:var (Lemma F.2), all five statistics at every
sufficiently large real active scale, with an absolute constant before
all data, and the same original center before every residue and shift.
Source declaration: LambertDigits.Foundations.Analytic.realActiveOmittedPrimeStatistics.
-/
alias activeOmittedPrimeStatistics := LambertDigits.Foundations.Analytic.realActiveOmittedPrimeStatistics

/-- Paper: lem:rest, lem:var (Lemma F.2), all five statistics at the
literal real additive scale lambda=loglogY. The sample size, prime window,
modulus and common center retain their original definitions.
Source declaration: LambertDigits.Foundations.Analytic.realAdditiveOmittedPrimeStatistics.
-/
alias additiveOmittedPrimeStatistics := LambertDigits.Foundations.Analytic.realAdditiveOmittedPrimeStatistics

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.omittedPrimeStatisticsFinite
#print axioms LambertDigits.Distribution.activeOmittedPrimeStatistics
#print axioms LambertDigits.Distribution.additiveOmittedPrimeStatistics
