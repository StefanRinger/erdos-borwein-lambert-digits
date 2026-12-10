import LambertDigits.Resonance.Natural.ClassExcess
import LambertDigits.Foundations.Canonical.Binary.ProxyFinePhases
import LambertDigits.Binary.MultiplicationWindowCharacter
import LambertDigits.Binary.ProxyProgressionWindow
import LambertDigits.Binary.ScaleProgression
import LambertDigits.Binary.ProxyPhases
import LambertDigits.Certificates.NaturalData

noncomputable section
namespace LambertDigits.Resonance.Natural
open Filter Finset
open LambertDigits.Collision LambertDigits.Binary LambertDigits.Binary.FiniteEncoding
open scoped BigOperators Classical Topology

/-- Paper: thm:res-general (Theorem 3.11),
finite marked rectangles on every fixed finer progression.
-/
theorem rectangleProgression_allScales (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k : ℕ)
    (hq : 0 < q) (hprime : ∀ p ∈ sites, Nat.Prime p)
    (R : ℕ) (hR : 0 < R)
    (θ : Fin R → FiniteProxyLabel d sites k q → ℝ)
    (L : ℕ) (hL : 0 < L) (hqL : q ∣ L) (ψ : Fin L) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (fun m => if m % L = ψ.val then
      LambertDigits.Binary.ProxyPhaseCharacteristic.rectangleTest d sites k hq θ m else 0))
      atTop
      (𝓝 (LambertDigits.Binary.ProxyPhaseCharacteristic.rectangleLimit d sites k θ ψ.val /
        (L : ℂ))) := by
  have hex : Tendsto
      (LambertDigits.Binary.ProxyPairClosure.classExcessMean (q := q) d sites k)
      (atTop ⊓ 𝓟 (Set.univ : Set ℝ)) (𝓝 0) := by
    simpa only [Filter.principal_univ, inf_top_eq] using
      classExcessMean_tendsto hAS d sites k hprime
  simpa only [Filter.principal_univ, inf_top_eq] using
    LambertDigits.Binary.ProxyFinePhases.rectangle_progression_scale_tendsto
      d sites k hq LambertDigits.Sieve.model_lemma26 hprime hex R hR θ L hL hqL ψ

open LambertDigits.Digits.Laws LambertDigits.Binary.MultiplicationMarks LambertDigits.Binary.MultiplicationWindow
open LambertDigits.Binary.ProxyPhaseCharacteristic LambertDigits.Binary.ProxyFiniteWindow
open LambertDigits.Binary.ProxyProgressionWindow LambertDigits.Binary.ScaleProgression

/-- Paper: thm:res-general (Theorem 3.11),
the original rational-slope finite windows on all scales.
-/
theorem finiteProxyHittingAllScales_of_rectangles
    {c r t k K : ℕ} (d : GeneralLocalData (c ^ t)) {sites T : Finset ℕ}
    (hr : 0 < r) (ht : 0 < t) (hS : d.S₀ ⊆ T) (hsub : sites ⊆ T)
    (hrsub : r.factorization.support ⊆ T) (hprime : ∀ p ∈ T, Nat.Prime p)
    (hK : k + exponentBudget r ≤ K)
    (hrect : ∀ R : ℕ, 0 < R →
      ∀ θ : Fin R → FiniteProxyLabel (d.enlargeExceptional T hS hprime) T K t → ℝ,
      ∀ ψ : Fin (r * phasePeriod r t),
        Tendsto (scaleMean (fun m => if m % (r * phasePeriod r t) = ψ.val then
          rectangleTest (d.enlargeExceptional T hS hprime) T K ht θ m else 0))
          atTop
          (𝓝 (rectangleLimit (d.enlargeExceptional T hS hprime) T K θ ψ.val /
            ((r * phasePeriod r t : ℕ) : ℂ)))) :
    LambertDigits.Certificates.FiniteProxyHittingAllScales (r := r) d sites k := by
  have hq : 0 < phasePeriod r t :=
    Nat.div_pos (Nat.gcd_le_right r ht) (Nat.gcd_pos_of_pos_right r ht)
  have hL : 0 < r * phasePeriod r t := Nat.mul_pos hr hq
  have htL : t ∣ r * phasePeriod r t := phasePeriod_mul_dvd r t
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  intro ψ hψ J θ
  let θ' := windowTheta sites d.S₀ T k K r t ht J (fun v => θ v.1 v.2.1 v.2.2)
  have hψL : r * ψ < r * phasePeriod r t := Nat.mul_lt_mul_of_pos_left hψ hr
  have hh := finset_progression_scale_tendsto (d.enlargeExceptional T hS hprime) T K ht
    (le_refl (atTop : Filter ℝ)) (r * phasePeriod r t) hL htL hrect
    (offsetSet J r t) θ' ⟨r * ψ, hψL⟩
  have hL0 : ((r * phasePeriod r t : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hh' := hh.const_mul ((r * phasePeriod r t : ℕ) : ℂ)
  have hcancel : ((r * phasePeriod r t : ℕ) : ℂ) *
      (finsetLimit (d.enlargeExceptional T hS hprime) T K (offsetSet J r t) θ' (r * ψ) /
        ((r * phasePeriod r t : ℕ) : ℂ)) =
      finsetLimit (d.enlargeExceptional T hS hprime) T K (offsetSet J r t) θ' (r * ψ) := by
    field_simp
  rw [hcancel] at hh'
  change Tendsto _ _ (𝓝 (finsetLimit (d.enlargeExceptional T hS hprime) T K
    (offsetSet J r t) (windowTheta sites d.S₀ T k K r t ht J
      (fun v => θ v.1 v.2.1 v.2.2)) (r * ψ))) at hh'
  rw [finsetLimit_windowTheta d hr ht hS hsub hrsub hprime hK J θ ψ] at hh'
  have hscale : Tendsto (fun Y : ℝ => (r : ℝ) * Y) atTop atTop :=
    tendsto_id.const_mul_atTop hrR
  have hdil := hh'.comp hscale
  apply hdil.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  symm
  unfold finiteProxyWindowMean
  have hsum :
      (∑ m ∈ phasePositions (phasePeriod r t) ψ Y,
        phaseChar (finiteProxyWindowArgument d sites k J θ m)) =
      ∑ m ∈ phasePositions (phasePeriod r t) ψ Y,
        finsetTest (d.enlargeExceptional T hS hprime) T K ht
          (offsetSet J r t) θ' (r * m) := by
    apply sum_congr rfl
    intro m hm
    exact (finsetTest_windowTheta d hr ht hS hsub hrsub hprime hK J θ m).symm
  rw [hsum]
  exact phase_normalized_sum_mul hr (phasePeriod r t) ψ
    (finsetTest (d.enlargeExceptional T hS hprime) T K ht (offsetSet J r t) θ') hY
/-- Paper: thm:res-general (Theorem 3.11),
all finite marked windows follow from the fully active theorem AS.
-/
theorem finiteProxyHittingAllScales_of_theoremAS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {c r t : ℕ} (d : GeneralLocalData (c ^ t)) (sites : Finset ℕ) (k : ℕ)
    (hr : 0 < r) (ht : 0 < t) (hprime : ∀ p ∈ sites, Nat.Prime p) :
    LambertDigits.Certificates.FiniteProxyHittingAllScales (r := r) d sites k := by
  let T := (sites ∪ d.S₀) ∪ r.factorization.support
  have hS : d.S₀ ⊆ T := by
    intro p hp
    exact mem_union_left _ (mem_union_right _ hp)
  have hsub : sites ⊆ T := by
    intro p hp
    exact mem_union_left _ (mem_union_left _ hp)
  have hrsub : r.factorization.support ⊆ T := by
    intro p hp
    exact mem_union_right _ hp
  have hprimeT : ∀ p ∈ T, Nat.Prime p := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · rcases mem_union.mp hp with hp | hp
      · exact hprime p hp
      · exact d.S₀_prime p hp
    · exact (Nat.mem_primeFactors.mp
        (by simpa only [Nat.support_factorization] using hp)).1
  let K := k + exponentBudget r
  let d' := d.enlargeExceptional T hS hprimeT
  apply finiteProxyHittingAllScales_of_rectangles d hr ht hS hsub hrsub hprimeT
    (show k + exponentBudget r ≤ K from le_rfl)
  intro R hR θ ψ
  have hq : 0 < phasePeriod r t :=
    Nat.div_pos (Nat.gcd_le_right r ht) (Nat.gcd_pos_of_pos_right r ht)
  exact rectangleProgression_allScales hAS d' T K ht hprimeT R hR θ
    (r * phasePeriod r t) (Nat.mul_pos hr hq) (phasePeriod_mul_dvd r t) ψ

end LambertDigits.Resonance.Natural
