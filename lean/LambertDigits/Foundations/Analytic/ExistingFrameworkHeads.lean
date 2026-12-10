import LambertDigits.Normality.Divergence.ActiveMean
import LambertDigits.Normality.Divergence.OmegaMean
import LambertDigits.Sieve.Endpoints
import LambertDigits.Foundations.Canonical.Foundations_Entropy.CrossEntropy
import LambertDigits.Foundations.Entropy.Tower
import LambertDigits.Resonance.Geometry.Converse.Interchange
import LambertDigits.Resonance.Geometry.Converse.PoissonMasses

/-! Literal paper-facing names for the already proved general tools.
Only their existing general modules are imported; no additional arithmetic theorem is introduced. -/
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:active-mean and tail:mean (Lemma, Equation).
-/
alias omegaCoefficientMean := LambertDigits.Normality.Divergence.twoPowOmegaMeanBound

/-- Paper: lem:active-mean (Lemma F.4), the real active mean. -/
alias activeCoefficientMean := LambertDigits.Normality.Divergence.activeMeanBound_of_representation

/-- Paper: lem:model (Lemma F.6), the whole colored model on real
sources and signed sites, with the full product-law marginal. -/
alias realColoredPrimeModel := LambertDigits.Sieve.model_lemma26_integer_colored

/-- Paper: lem:cross (Lemma F.10), arbitrary coupling and arbitrary
countable record, with summability of the nonnegative gain. -/
alias countableCrossEntropy := LambertDigits.Foundations.Entropy.cross_entropy_with_remainder

/-- Paper: lem:tower (Lemma F.13), true conditional expectations,
countably many intervals and potentially nonnested sigma algebras. -/
alias conditionalTower := LambertDigits.Foundations.Entropy.lem_tower_condexp

/-- Paper: lem:tower (Lemma F.13), the concluding subset form. -/
alias conditionalTowerSubset := LambertDigits.Foundations.Entropy.lem_tower_subset

/-- Paper: lem:exchange (Lemma F.15), the actual weighted bijections. -/
alias weightedCardExchange := LambertDigits.Resonance.Geometry.Converse.exchange_bijections

/-- Paper: lem:exchange (Lemma F.15), conditional on fixed placements. -/
alias conditionalWeightedCardExchange :=
  LambertDigits.Resonance.Geometry.Converse.exchange_bijections_conditional

/-- Paper: X:local, both original central bands with
uniform constants c = exp(-17)/12 and C = 1, for real means.
-/
alias realCellPoissonMass := LambertDigits.Resonance.Geometry.Converse.paper_cell_poisson_mass_eventually

end LambertDigits.Foundations.Analytic
