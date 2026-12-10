import LambertDigits.Foundations.Canonical.Binary.ProxySourcesRestoration
import LambertDigits.Foundations.Canonical.Binary.ProxyPairClosure

/-! The actual pair excess closes the restored finite marked source law. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxySourceBound
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open ProxyMarkTargets ProxyMarkLoss ProxyArithmetic ProxyRecovery
open ProxyFullCount ProxyOutsideSources ProxyWindowKernel
set_option backward.isDefEq.respectTransparency false

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ) (hq : 0 < q)

/-- The genuine finite labelled source law on the unchanged scale filter.
Only the actual positive class-collision excess is supplied here. -/
theorem sourceError_tendsto (h26 : modelLemma26)
    (hprime : ∀ p ∈ sites, Nat.Prime p) {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (ProxyPairClosure.classExcessMean (q := q) d sites k₀) l (𝓝 0))
    (R : ℕ) (hR : 0 < R) (θ : ℝ → Fin (R * size (q := q) d sites k₀) → ℝ) :
    Tendsto (fun Y => sourceError d sites k₀ hq Y R (θ Y)) l (𝓝 0) := by
  let F := fun Y => modelFamily hq Y (sourceLabel d sites k₀ hq Y (1 / 2))
  have hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = field d sites k₀ hq Y (1 / 2) (goodClass Y) K :=
    (modelFamily_eventually hq h26 (fun Y => sourceLabel d sites k₀ hq Y (1 / 2))).filter_mono hl
  have hr := restorationError_tendsto d sites k₀ hq hprime hl F hF R hR θ
  have hp := ProxyPairClosure.actual_positive_pair_error d sites k₀ hq hprime hl F hF hex
  have hw := finite_proxy_window_error_tendsto d sites k₀ hq hprime R hR hl F hF hp θ
  apply squeeze_zero' (Eventually.of_forall fun Y => sourceError_nonneg d sites k₀ hq Y R (θ Y))
    ?_ (by simpa only [add_zero] using hr.add hw)
  filter_upwards [hF] with Y hFY
  obtain ⟨K, hK⟩ := hFY
  apply sourceError_le d sites k₀ hq Y (F Y) _ R (θ Y)
  intro s
  rw [hK]
  rfl

#print axioms sourceError_tendsto

end LambertDigits.Binary.ProxySourceBound
