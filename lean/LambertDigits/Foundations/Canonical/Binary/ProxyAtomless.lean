import LambertDigits.Binary.ProxyModelBudget
import LambertDigits.Binary.PoissonSubfamily
import LambertDigits.Foundations.Canonical.Binary.TypeProgression
import Mathlib.Data.Finsupp.Encodable

/-!
# Atomlessness of the manuscript's actual phase-dependent proxy laws

The positive geometric progression is supplied by the actual positive type
density and nonzero type weight. All complementary coordinates are handled
by independence, using the already proved circle-norm summability budget.
-/

noncomputable section
open MeasureTheory
open scoped NNReal

namespace LambertDigits.Binary

/-- Every phase of the literal proxy law has no atoms. No correlation import is used. -/
theorem proxyCircleMeasure_nullSingletonClass {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (ψ : ℕ) : NullSingletonClass (proxyCircleMeasure (r := r) d ψ) := by
  have hq : 0 < phasePeriod r t :=
    Nat.div_pos (Nat.gcd_le_right r (by omega)) (Nat.gcd_pos_of_pos_right r (by omega))
  obtain ⟨f, rate, A, b, hf, hrate, hA, hb, hdata⟩ :=
    exists_geometric_proxy_progression d hc hr ht hq ψ
  change NullSingletonClass (poissonCircleLaw (proxyRate d ψ) (proxyJump (r := r) d))
  exact poissonCircleLaw_nullSingletonClass_of_geometric_subfamily
    (proxyRate d ψ) (proxyJump d) (proxy_circle_budget_summable d hc hr ht ψ)
    f hf rate hrate (fun k => (hdata k).1) hA
    (by exact_mod_cast (by omega : 1 < b)) (fun k => (hdata k).2)

#print axioms proxyCircleMeasure_nullSingletonClass

end LambertDigits.Binary
