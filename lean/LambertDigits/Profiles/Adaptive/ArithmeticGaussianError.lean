import LambertDigits.Profiles.Adaptive.SourceMeasure
import LambertDigits.Profiles.Adaptive.WindowRemainder
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FiniteProbability

/-! # The finite arithmetic-to-model error for the actual window coupling

The single vector coupling discrepancy is charged once. Each remainder
is then bounded under the unchanged arithmetic marginal by its actual
second moment. No independence of these objects is assumed.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Finset Real
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Averages
open scoped Classical Topology BigOperators NNReal
namespace LambertDigits.Profiles.Adaptive
open DiscreteLaw
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Step 2.
The existing finite second-moment Markov inequality in the current sample API.
-/
theorem sampleSecondMomentTail {ι : Type*} (S : Sample ι) (R : ι → ℕ)
    {a : ℝ} (ha : 0 < a) :
    sampleEvent S (fun x => a ≤ (R x : ℝ)) ≤ S.mean (fun x => (R x : ℝ) ^ 2) / a ^ 2 := by
  have h := LambertDigits.Digits.Foundation.Resonant.finite_markov_power S.s S.w
    (fun x => (R x : ℝ)) 2 S.w_nonneg (fun _ _ => Nat.cast_nonneg _) ha
  simpa only [sampleEvent, Sample.mean, mul_ite, mul_one, mul_zero, ← sum_filter] using h

namespace Window
open LambertDigits.Arithmetic.Model.PaperParameter (lambda nu)

/-- Paper: prop:bounded (Proposition F.33), Step 2.
The genuine remainder event on the coupling has the original sample bound.
-/
theorem couplingRemainderTail {B : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    (C : ArithmeticCoupling Y (lambda Y) 1 (offsets B Y) (primeWindow Y) (0 : Fin 1))
    (f : ℕ → ℕ) (j : Offset (offsets B Y)) {a : ℝ} (ha : 0 < a) :
    C.law.eventMass (fun nz => a ≤ (remainder f B Y nz.1 j : ℝ)) ≤
      (sourceSample Y hY).mean (fun n => (remainder f B Y n j : ℝ) ^ 2) / a ^ 2 := by
  rw [couplingSourceEvent hY C (fun n => a ≤ (remainder f B Y n j : ℝ))]
  exact sampleSecondMomentTail _ _ ha

/-- Paper: prop:bounded (Proposition F.33), Step 2.
The full finite vector error is at most 4/λ⁴+r M/(ε²h) on the same joint source.
-/
theorem arithmeticModelError {B : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    (C : ArithmeticCoupling Y (lambda Y) 1 (offsets B Y) (primeWindow Y) (0 : Fin 1))
    (r : ℕ) (e : Fin r → Offset (offsets B Y))
    {h ε M : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hrest : ∀ j : Fin r, (sourceSample Y hY).mean
      (fun n => (remainder f B Y n (e j) : ℝ) ^ 2) ≤ M) :
    (toMeasure C.law).real {nz | ε < ‖
      (fun j : Fin r => ((f (nz.1 + (e j).val) : ℝ) - h) / sqrt h) -
      (fun j : Fin r => ((nz.2 (e j) : ℝ) - h) / sqrt h)‖} ≤
      4 / lambda Y ^ 4 + (r : ℝ) * M / (ε ^ 2 * h) := by
  let bad := fun nz : ℕ × (Offset (offsets B Y) → ℕ) =>
    count (offsets B Y) (primeWindow Y) nz.1 ≠ nz.2
  let R := fun j : Fin r => fun nz : ℕ × (Offset (offsets B Y) → ℕ) =>
    ε * sqrt h ≤ (remainder f B Y nz.1 (e j) : ℝ)
  let E := fun nz : ℕ × (Offset (offsets B Y) → ℕ) =>
    ε < ‖(fun j : Fin r => ((f (nz.1 + (e j).val) : ℝ) - h) / sqrt h) -
      (fun j : Fin r => ((nz.2 (e j) : ℝ) - h) / sqrt h)‖
  have hsqrt : 0 < sqrt h := sqrt_pos.2 hh
  have hsub : ∀ nz, E nz → bad nz ∨ ∃ j, R j nz := by
    intro nz hnz
    by_cases hbad : bad nz
    · exact Or.inl hbad
    right
    have hgood : count (offsets B Y) (primeWindow Y) nz.1 = nz.2 :=
      not_ne_iff.mp hbad
    have hex : ∃ j : Fin r, ε < ‖
        ((f (nz.1 + (e j).val) : ℝ) - h) / sqrt h -
          ((nz.2 (e j) : ℝ) - h) / sqrt h‖ := by
      by_contra! hle
      have hall := (pi_norm_le_iff_of_nonneg hε.le).mpr hle
      exact (not_le_of_gt hnz) hall
    obtain ⟨j, hj⟩ := hex
    have hread : f (nz.1 + (e j).val) = nz.2 (e j) + remainder f B Y nz.1 (e j) := by
      have h := (counterAddRemainder hf B Y nz.1 (e j)).symm
      rw [hgood] at h
      exact h
    have hcoord : ((f (nz.1 + (e j).val) : ℝ) - h) / sqrt h -
        ((nz.2 (e j) : ℝ) - h) / sqrt h =
        (remainder f B Y nz.1 (e j) : ℝ) / sqrt h := by
      rw [hread]
      push_cast
      ring
    rw [hcoord, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hj
    exact ⟨j, ((lt_div_iff₀ hsqrt).mp hj).le⟩
  have hR : C.law.eventMass (fun nz => ∃ j, R j nz) ≤
      (r : ℝ) * M / (ε ^ 2 * h) := by
    apply (C.law.event_mass_exists_le_sum R).trans
    have hj (j : Fin r) : C.law.eventMass (R j) ≤ M / (ε ^ 2 * h) := by
      have hhR := couplingRemainderTail hY C f (e j) (mul_pos hε hsqrt)
      have hden : (ε * sqrt h) ^ 2 = ε ^ 2 * h := by
        rw [mul_pow, sq_sqrt hh.le]
      exact hhR.trans (by
        rw [hden]
        exact div_le_div_of_nonneg_right (hrest j) (by positivity))
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin r))) => hj j)
    simpa only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_assoc] using hsum
  change (toMeasure C.law).real {nz | E nz} ≤ _
  rw [toMeasureRealEvent]
  exact (C.law.event_mass_mono E (fun nz => bad nz ∨ ∃ j, R j nz) hsub).trans
    ((C.law.event_mass_or_le _ _).trans (add_le_add C.error hR))

end Window
end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.sampleSecondMomentTail
#print axioms LambertDigits.Profiles.Adaptive.Window.couplingRemainderTail
#print axioms LambertDigits.Profiles.Adaptive.Window.arithmeticModelError
