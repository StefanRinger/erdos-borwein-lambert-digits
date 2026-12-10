import LambertDigits.Binary.PureAggregation
import LambertDigits.Binary.PoissonGrouping
import LambertDigits.Binary.ProxyModelBudget

/-!
# Equality of the actual general-local and pure circle models

The full bilateral proxy family is relabelled by its actual type correction.
Its rates aggregate to the actual pure mark densities. Nonpositive pure
columns are integer jumps, and impossible non-coprime units have zero rate.
The final law is exactly `pureCircleMeasure` from the endpoint statement.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal BigOperators

namespace LambertDigits.Binary

private theorem pure_period_pos {r t : ℕ} (ht : 1 ≤ t) : 0 < phasePeriod r t :=
  Nat.div_pos (Nat.gcd_le_right r (by omega)) (Nat.gcd_pos_of_pos_right r (by omega))

theorem relabelled_proxyRate_eq_typePureRate {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hr : 1 ≤ r) (ψ : ℕ) (i : ProxyIndex r) :
    proxyRate d ψ ((pureRelabelEquiv s hr).symm i) = typePureRate s ψ i := by
  simpa only [Equiv.apply_symm_apply] using
    proxyRate_eq_typePureRate_relabel s hr ψ ((pureRelabelEquiv s hr).symm i)

theorem relabelled_proxyJump_circle_match {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (hr : 1 ≤ r) (hq : 0 < phasePeriod r t)
    (ψ : ℕ) (i : ProxyIndex r) :
    typePureRate s ψ i = 0 ∨
      (proxyJump d ((pureRelabelEquiv s hr).symm i) : UnitAddCircle) =
        (typePureJump s i : UnitAddCircle) := by
  by_cases hπ : typeDensity d (phasePeriod r t) i.2.2 = 0
  · left
    simp [typePureRate, hπ]
  · right
    have hprime : ∀ p ∈ ((pureRelabelEquiv s hr).symm i).2.2.1.support, Nat.Prime p :=
      fun p hp => typeDensity_ne_zero_support_prime d hq hπ hp
    have hj := proxyJump_eq_typePureJump_relabel s hc hr
      ((pureRelabelEquiv s hr).symm i) hprime
    rw [Equiv.apply_symm_apply] at hj
    exact congrArg (fun x : ℝ => (x : UnitAddCircle)) hj

theorem typePure_circle_budget_summable {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) :
    Summable (fun i : ProxyIndex r =>
      (typePureRate s ψ i : ℝ) * ‖(typePureJump s i : UnitAddCircle)‖) := by
  have hm := (proxy_circle_budget_summable d hc hr ht ψ).comp_injective
    (pureRelabelEquiv s hr).symm.injective
  apply hm.congr
  intro i
  dsimp only [Function.comp_def]
  rw [relabelled_proxyRate_eq_typePureRate s hr ψ i]
  exact weighted_circleNorm_eq _
    (relabelled_proxyJump_circle_match s hc hr (pure_period_pos (r := r) ht) ψ i)

theorem proxyCircleMeasure_eq_typePureLaw {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) :
    proxyCircleMeasure (r := r) d ψ =
      poissonCircleLaw (typePureRate (r := r) s ψ) (typePureJump (r := r) s) := by
  let e := pureRelabelEquiv s hr
  have hm := proxy_circle_budget_summable d hc hr ht ψ
  have hmr : Summable (fun i : ProxyIndex r =>
      (typePureRate s ψ i : ℝ) * ‖(proxyJump d (e.symm i) : UnitAddCircle)‖) := by
    simpa only [Function.comp_def, e, relabelled_proxyRate_eq_typePureRate] using
      hm.comp_injective e.symm.injective
  change poissonCircleLaw (proxyRate d ψ) (proxyJump d) = _
  calc
    _ = poissonCircleLaw (proxyRate d ψ ∘ e.symm) (proxyJump d ∘ e.symm) :=
      (poissonCircleLaw_reindex _ _ e.symm hm).symm
    _ = poissonCircleLaw (typePureRate s ψ) (fun i => proxyJump d (e.symm i)) := by
      congr 1
      funext i
      exact relabelled_proxyRate_eq_typePureRate s hr ψ i
    _ = _ := poissonCircleLaw_congr _ _ _ hmr
      (relabelled_proxyJump_circle_match s hc hr (pure_period_pos (r := r) ht) ψ)

theorem pureAll_circle_budget_summable {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) :
    Summable (fun i : PureAllIndex r =>
      (pureAllRate s ψ i : ℝ) * ‖(pureAllJump c r i : UnitAddCircle)‖) := by
  exact (poisson_grouped_circleMoment (typePureRate s ψ) (typePureJump s)
    (pureAllRate s ψ) (pureAllJump c r) (pureGroupLabel s)
    (typePure_circle_budget_summable s hc hr ht ψ) (fun i => Or.inr rfl)
    (pureAllRate_eq_fiber_sum s (pure_period_pos (r := r) ht) ψ)).summable

theorem typePureLaw_eq_pureAllLaw {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) :
    poissonCircleLaw (typePureRate (r := r) s ψ) (typePureJump (r := r) s) =
      poissonCircleLaw (pureAllRate s ψ) (pureAllJump c r) :=
  poissonCircleLaw_grouped (typePureRate s ψ) (typePureJump s)
    (pureAllRate s ψ) (pureAllJump c r) (pureGroupLabel s)
    (typePure_circle_budget_summable s hc hr ht ψ) (fun i => Or.inr rfl)
    (pureAllRate_eq_fiber_sum s (pure_period_pos (r := r) ht) ψ)

theorem pureAllJump_positive_eq (c r : ℕ) (i : PureIndex r) :
    pureAllJump c r (purePositiveIndexEquiv r i).1 = pureJump c r i := by
  change (i.2.2 : ℝ) * (c : ℝ)^i.2.1.val *
    ((c^r : ℕ) : ℝ)^(-((i.1+1 : ℕ) : ℤ)) = _
  rw [zpow_neg, zpow_natCast]
  rfl

theorem pureAllRate_positive_compatible {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (hq : 0 < phasePeriod r t)
    (ψ : ℕ) (i : PureIndex r) :
    pureAllRate s ψ (purePositiveIndexEquiv r i).1 = pureRate s ψ i ∨
      (pureJump c r i : UnitAddCircle) = 0 := by
  by_cases hu : i.2.2 = 0
  · right
    simp [pureJump, hu]
  · left
    by_cases hcop : Nat.Coprime i.2.2.natAbs c
    · simp [pureAllRate, purePositiveIndexEquiv, pureRate, hu, hcop, add_assoc]
    · have hz (φ : ℤ) : pureMarkDensity s r i.2.2 φ = 0 :=
        pureMarkDensity_eq_zero_of_not_coprime s hc r hq _ φ hu hcop
      simp [pureAllRate, purePositiveIndexEquiv, pureRate, hu, hcop, hz]

/-- The original pure product-space definition is the generic Poisson circle law. -/
theorem pureCircleMeasure_eq_poissonCircleLaw {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (ψ : ℕ) :
    pureCircleMeasure (r := r) s ψ = poissonCircleLaw (pureRate s ψ) (pureJump c r) := by
  unfold pureCircleMeasure poissonCircleLaw poissonCircleProduct
  congr 1
  funext ω
  unfold poissonCircleSeries poissonCircleTerm
  apply tsum_congr
  intro i
  congr 1
  unfold pureJump
  ring

set_option maxHeartbeats 400000 in
theorem pureAllLaw_eq_pureCircleMeasure {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) :
    poissonCircleLaw (pureAllRate s ψ) (pureAllJump c r) = pureCircleMeasure (r := r) s ψ := by
  let E : Set (PureAllIndex r) := {i | 0 < i.1}
  let e := purePositiveIndexEquiv r
  let R : PureIndex r → ℝ≥0 := fun i => pureAllRate s ψ (e i).1
  have hm := pureAll_circle_budget_summable s hc hr ht ψ
  have hmE := hm.subtype (· ∈ E)
  have hmR : Summable (fun i : PureIndex r => (R i : ℝ) * ‖(pureJump c r i : UnitAddCircle)‖) := by
    simpa only [Function.comp_def, e, R, pureAllJump_positive_eq] using
      hmE.comp_injective e.injective
  have hz : ∀ i : PureAllIndex r, i ∉ E →
      pureAllRate (r := r) s ψ i = 0 ∨ (pureAllJump c r i : UnitAddCircle) = 0 := by
    intro i hi
    right
    exact pureAllJump_circle_eq_zero_of_nonpos c r i (not_lt.mp hi)
  have hrestrict := poissonCircleLaw_restrict (pureAllRate (r := r) s ψ) (pureAllJump c r) E hm hz
  have hreindex : poissonCircleLaw (fun i : E => pureAllRate (r := r) s ψ i.1)
      (fun i : E => pureAllJump c r i.1) = poissonCircleLaw R (pureJump c r) := by
    have hh := poissonCircleLaw_reindex (fun i : E => pureAllRate (r := r) s ψ i.1)
      (fun i : E => pureAllJump c r i.1) e hmE
    have hjfun : (fun i : PureIndex r => pureAllJump c r (e i).1) = pureJump c r := by
      funext i
      exact pureAllJump_positive_eq c r i
    change poissonCircleLaw R (fun i : PureIndex r => pureAllJump c r (e i).1) =
      poissonCircleLaw (fun i : E => pureAllRate (r := r) s ψ i.1)
        (fun i : E => pureAllJump c r i.1) at hh
    rw [hjfun] at hh
    exact hh.symm
  have hrate : poissonCircleLaw R (pureJump c r) =
      poissonCircleLaw (pureRate s ψ) (pureJump c r) :=
    poissonCircleLaw_rate_congr R _ _ hmR
      (pureAllRate_positive_compatible s hc (pure_period_pos (r := r) ht) ψ)
  exact hrestrict.trans (hreindex.trans (hrate.trans (pureCircleMeasure_eq_poissonCircleLaw (r := r) s ψ).symm))

/-- The manuscript's agreement clause, for the actual measures and every phase. -/
theorem proxyCircleMeasure_eq_pureCircleMeasure {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) :
    proxyCircleMeasure (r := r) d ψ = pureCircleMeasure (r := r) s ψ := by
  rw [proxyCircleMeasure_eq_typePureLaw s hc hr ht ψ,
    typePureLaw_eq_pureAllLaw s hc hr ht ψ, pureAllLaw_eq_pureCircleMeasure s hc hr ht ψ]

/-- No remaining model-comparison assumption is needed in Theorem.
-/
theorem generalPureAgreement_proved {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) : generalPureAgreement (r := r) d := by
  intro s ψ hψ
  exact proxyCircleMeasure_eq_pureCircleMeasure s hc hr ht ψ

#print axioms typePure_circle_budget_summable
#print axioms proxyCircleMeasure_eq_typePureLaw
#print axioms pureAll_circle_budget_summable
#print axioms pureAllLaw_eq_pureCircleMeasure
#print axioms proxyCircleMeasure_eq_pureCircleMeasure
#print axioms generalPureAgreement_proved

end LambertDigits.Binary
