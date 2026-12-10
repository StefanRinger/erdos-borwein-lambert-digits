import LambertDigits.Certificates.PureExcessPairMoment
import LambertDigits.Certificates.PureExcessWindowKernel

/-! The original-slope finite hitting kernel under the actual aggregated excess. -/

noncomputable section
open Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectMoments
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding PureDirectModel PureDirectTargets PureDirectLoss

set_option backward.isDefEq.respectTransparency false

theorem finite_window_error_of_aggregated {a r t : ℕ}
    (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)
    (hr : 0<r) (ht : 0<t) (hq : 0<phasePeriod r t)
    (hprime : ∀ p∈sites,Nat.Prime p) (R : ℕ) (hR : 0<R)
    {l : Filter ℝ} (hl : l≤atTop)
    (F : ∀ Y,ReadField (Fin (Q Y))
      (cellCount r Y (1/2)*size (r := r) (t := t) d sites k₀) (k Y))
    (hF : ∀ᶠ Y in l,∃ K : ∀ s : Fin (Q Y),ModelCoupling Y s,
      F Y=PureDirectLoss.field d sites k₀ ht hq Y (1/2) (goodClass Y) K)
    (hex : Tendsto (pureAggregatedExcessMean d sites k₀ r t) l (𝓝 0))
    (θ : ℝ → Fin (R*size (r := r) (t := t) d sites k₀) → ℝ) :
    Tendsto (fun Y => windowErrorFamily (arithToKernel (F Y))
      (fun _ => PureDirectWindows.windows r (size (r := r) (t := t) d sites k₀) R Y)
      (target d sites k₀ Y (1/2)) (θ Y)) l (𝓝 0) :=
  PureDirectWindows.finite_window_error_of_moments d sites k₀ hr ht hq hprime R hR hl F hF
    (actual_weighted_first_minus_square d sites k₀ hr ht hq hprime hl F hF)
    (actual_positive_pair_error d sites k₀ hr ht hq hprime hl F hF hex) θ

theorem finite_window_error_of_paper {a c r t : ℕ} [NeZero c]
    (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)
    (tags : PrimeTags (ValuationActiveTag sites d.S₀ k₀) c)
    (hc : 2≤c) (hr : 0<r) (ht : 0<t) (hq : 0<phasePeriod r t)
    (hprime : ∀ p∈sites,Nat.Prime p) (h26 : modelLemma26)
    (hex : PureEncodedExcessAllScales tags r t)
    (R : ℕ) (hR : 0<R)
    (θ : ℝ → Fin (R*size (r := r) (t := t) d sites k₀) → ℝ) :
    Tendsto (fun Y => windowErrorFamily
      (arithToKernel (PureDirectWindows.modelFamily r ht Y
        (sourceLabel d sites k₀ hq Y (1/2))))
      (fun _ => PureDirectWindows.windows r (size (r := r) (t := t) d sites k₀) R Y)
      (target d sites k₀ Y (1/2)) (θ Y)) atTop (𝓝 0) := by
  apply finite_window_error_of_aggregated d sites k₀ hr ht hq hprime R hR le_rfl
    (fun Y => PureDirectWindows.modelFamily r ht Y (sourceLabel d sites k₀ hq Y (1/2)))
    (PureDirectWindows.modelFamily_eventually r ht h26
      (fun Y => sourceLabel d sites k₀ hq Y (1/2))) _ θ
  exact pureAggregatedExcessMean_tendsto_of_paper d sites k₀ r t tags hc hr ht hprime hex

end LambertDigits.Certificates.PureDirectMoments

#print axioms LambertDigits.Certificates.PureDirectMoments.finite_window_error_of_paper
