import LambertDigits.Thin.Composition

/-! . Type-preserving exports of the existing proof
chain, after comparison with the corresponding statement--the corresponding statement of the final text.
-/

noncomputable section
namespace LambertDigits.Applications.Extensions

/-- Paper: lem:thin-compare, comparison of two actual
positive-index divisor series against the same rational lattice.
-/
alias thinSeriesComparison := LambertDigits.Thin.lemma_9_10

/-- Paper: lem:thin-slice, the proved slice-vanishing
statement, with a real cutoff Y and the literal factor 32.
-/
alias thinSeriesSlices := LambertDigits.Thin.lemma_9_11

/-- Paper: cor:thin-primepowers, the actual maximal
prime power at a support element is at most 65 log_B(a).
-/
alias thinSeriesPrimePowers := LambertDigits.Thin.cor_9_12

/-- Paper: eq:thin-count, quantitative sparse support
deduced from a rational Lambert-series value.
-/
alias thinSeriesSparseSupport := LambertDigits.Thin.thin_count_of_rational

/-- Paper: lem:thin-sparse, sparse infinite support
contradicts rationality, with no restriction on coefficient signs.
-/
alias thinSeriesSparseIrrational := LambertDigits.Thin.lemma_9_13

end LambertDigits.Applications.Extensions
