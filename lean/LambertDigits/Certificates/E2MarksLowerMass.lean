import LambertDigits.Certificates.E2MarkComparison
import LambertDigits.Certificates.E2PrimeModelExtension

/-!
# Actual mark lower weights from increasing finite periods

The limit passage uses the previously established uniform event error
of the periodic gcd models. No independent infinite prime distribution
is introduced as an assumption.
-/

open MeasureTheory Filter
open scoped Topology

namespace LambertDigits.Certificates

noncomputable section

theorem tendsto_periodicMarkLaw_event_mass
    (π : LambertDigits.Digits.Laws.MarkDensity) (hπ : LambertDigits.Digits.Laws.marksDensities π) (P : ℕ → Prop) :
    Tendsto (fun K : ℕ => (periodicMarkLaw K).real {u | P u}) atTop
      (𝓝 ((LambertDigits.Digits.Laws.integerMarkLaw π hπ).real {u | P u})) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
  simpa only [Real.dist_eq, abs_sub_comm] using
    integerMarkLaw_periodic_event_error π hπ hK P

theorem le_integerMarkLaw_singleton_of_eventually_le_periodic
    (π : LambertDigits.Digits.Laws.MarkDensity) (hπ : LambertDigits.Digits.Laws.marksDensities π) (u : ℕ) (a : ℝ)
    (ha : ∀ᶠ K : ℕ in atTop, a ≤ (periodicMarkLaw K).real {u}) :
    a ≤ (LambertDigits.Digits.Laws.integerMarkLaw π hπ).real {u} := by
  have hlim := tendsto_periodicMarkLaw_event_mass π hπ (fun n => n = u)
  have hset : {n : ℕ | n = u} = {u} := rfl
  rw [hset] at hlim
  exact ge_of_tendsto hlim ha

/-- The finite prime histogram, multiplied by its large-prime survival factor,
is a coefficientwise lower bound for the actual arithmetic mark law. -/
theorem e2LowerMarkMass_le_actualMarkLaw
    (π : LambertDigits.Digits.Laws.MarkDensity) (hπ : LambertDigits.Digits.Laws.marksDensities π)
    (K H u : ℕ) (hK : 1 ≤ K) (hH : 2 ≤ H) :
    (1 - 1 / (K : ℝ)) * (e2LowerMarkMass K.primesLE H u : ℝ) ≤
      (LambertDigits.Digits.Laws.integerMarkLaw π hπ).real {u} := by
  apply le_integerMarkLaw_singleton_of_eventually_le_periodic π hπ u
  filter_upwards [eventually_ge_atTop (max K H)] with N hN
  have hKN : K ≤ N := (le_max_left K H).trans hN
  have hHN : H ≤ 2 * N + 2 := by
    have hHN' : H ≤ N := (le_max_right K H).trans hN
    omega
  exact e2LowerMarkMass_scaled_le_periodicMarkLaw K N H u hKN hK hH hHN

end
end LambertDigits.Certificates

#check @LambertDigits.Certificates.tendsto_periodicMarkLaw_event_mass
#print axioms LambertDigits.Certificates.tendsto_periodicMarkLaw_event_mass
#check @LambertDigits.Certificates.le_integerMarkLaw_singleton_of_eventually_le_periodic
#print axioms LambertDigits.Certificates.le_integerMarkLaw_singleton_of_eventually_le_periodic
#check @LambertDigits.Certificates.e2LowerMarkMass_le_actualMarkLaw
#print axioms LambertDigits.Certificates.e2LowerMarkMass_le_actualMarkLaw
