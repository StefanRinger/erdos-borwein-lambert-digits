import LambertDigits.Profiles.Adaptive.SampleEvents
import LambertDigits.Profiles.Adaptive.PoissonDeviation
import LambertDigits.Profiles.Adaptive.ConcentrationParameters
import LambertDigits.Profiles.Adaptive.WindowSample

/-! # The common counter event, retaining the single vector coupling error -/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Window
open LambertDigits.Averages LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Arithmetic.Model.PaperParameter (lambda nu)
set_option backward.isDefEq.respectTransparency false

theorem couplingFirstLaw {B : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    (C : ArithmeticCoupling Y (lambda Y) 1 (offsets B Y) (primeWindow Y) (0 : Fin 1)) :
    C.law.image Prod.fst = DiscreteDistribution.uniformFinsetLaw
      (source Y) (sourceNonempty hY) := by
  apply DiscreteDistribution.ext_mass
  intro n
  rw [couplingSource C n]
  simp only [DiscreteDistribution.uniform_finset_law_mass, uniformMass, one_div]

theorem couplingSourceEvent {B : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    (C : ArithmeticCoupling Y (lambda Y) 1 (offsets B Y) (primeWindow Y) (0 : Fin 1))
    (E : ℕ → Prop) :
    C.law.eventMass (fun nz => E nz.1) = sampleEvent (sourceSample Y hY) E := by
  rw [← DiscreteDistribution.event_mass_image C.law Prod.fst E,
    couplingFirstLaw hY C, uniformLawEvent]
  rfl

theorem couplingPoissonCoordinate {B : ℕ} {Y : ℝ}
    (C : ArithmeticCoupling Y (lambda Y) 1 (offsets B Y) (primeWindow Y) (0 : Fin 1))
    (j : Offset (offsets B Y)) :
    C.law.image (fun nz => nz.2 j) = poissonDistribution (mu Y) (muNonneg Y) := by
  have hmu : mean (primeWindow Y) = mu Y := by simp only [mean, mu, one_div]
  calc
    _ = (C.law.image Prod.snd).image (fun z => z j) := by
      rw [DiscreteDistribution.image_composition]
    _ = (poissonLaw (offsets B Y) (primeWindow Y)).image (fun z => z j) := by rw [C.model]
    _ = _ := by
      simpa only [poissonLaw, hmu, DiscreteDistribution.product_law_nat_eq] using
        DiscreteDistribution.product_law_image_coordinate
          (fun _ : Offset (offsets B Y) =>
            poissonDistribution (mean (primeWindow Y)) (mean_nonneg (primeWindow Y))) j

/-- Paper: lem:window (Lemma F.31(c)), the actual joint counter tail.
Only one vector discrepancy is charged, independently of the number of offsets.
-/
theorem counterEventBound {B : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    (C : ArithmeticCoupling Y (lambda Y) 1 (offsets B Y) (primeWindow Y) (0 : Fin 1))
    {d : ℝ} (hmu : 0 < mu Y) (hd : 0 < d) (hdmu : d ≤ mu Y) :
    sampleEvent (sourceSample Y hY)
      (fun n => ∃ j : Offset (offsets B Y),
        d < |(count (offsets B Y) (primeWindow Y) n j : ℝ) - mu Y|) ≤
      4 / lambda Y ^ 4 + 2 * (length B Y : ℝ) * exp (-(d ^ 2 / (4 * mu Y))) := by
  let E := fun nz : ℕ × (Offset (offsets B Y) → ℕ) =>
    count (offsets B Y) (primeWindow Y) nz.1 ≠ nz.2
  let P := fun j (nz : ℕ × (Offset (offsets B Y) → ℕ)) =>
    d ≤ |(nz.2 j : ℝ) - mu Y|
  have hpoint (j : Offset (offsets B Y)) :
      C.law.eventMass (P j) ≤ 2 * exp (-(d ^ 2 / (4 * mu Y))) := by
    have heq : C.law.eventMass (P j) =
        LambertDigits.Digits.Foundation.EntropyTransfer.poissonEventMass (mu Y) {k | d ≤ |(k : ℝ) - mu Y|} := by
      rw [← DiscreteDistribution.event_mass_image C.law (fun nz => nz.2 j)
        (fun k => d ≤ |(k : ℝ) - mu Y|), couplingPoissonCoordinate C j]
      rfl
    rw [heq]
    exact poissonAbsoluteDeviation hmu hd hdmu
  have hsum := C.law.event_mass_exists_le_sum P
  have hsum' : C.law.eventMass (fun nz => ∃ j, P j nz) ≤
      2 * (length B Y : ℝ) * exp (-(d ^ 2 / (4 * mu Y))) := by
    apply hsum.trans
    have hs := sum_le_sum (s := (univ : Finset (Offset (offsets B Y)))) (fun j _ => hpoint j)
    simpa only [sum_const, nsmul_eq_mul, card_univ, Offset, Fintype.card_coe,
      offsetsCard, mul_assoc, mul_comm, mul_left_comm] using hs
  rw [← couplingSourceEvent hY C]
  calc
    _ ≤ C.law.eventMass (fun nz => E nz ∨ ∃ j, P j nz) := by
      apply C.law.event_mass_mono
      intro nz hbad
      by_cases he : E nz
      · exact Or.inl he
      · right
        obtain ⟨j, hj⟩ := hbad
        have heq : count (offsets B Y) (primeWindow Y) nz.1 = nz.2 := by
          simpa only [E, not_not] using he
        refine ⟨j, ?_⟩
        change d ≤ |(nz.2 j : ℝ) - mu Y|
        rw [← heq]
        exact hj.le
    _ ≤ C.law.eventMass E + C.law.eventMass (fun nz => ∃ j, P j nz) :=
      C.law.event_mass_or_le _ _
    _ ≤ _ := add_le_add C.error hsum'

/-- Paper: lem:window (Lemma F.31(c)), the literal tighter counter radius
has a vanishing union bound for all real scales.
-/
theorem commonCounterBound {B : ℕ} (hB : 2 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∃ hY : 2 ≤ Y,
      sampleEvent (sourceSample Y hY)
        (fun n => ∃ j : Offset (offsets B Y), concentrationRadius ε Y <
          |(count (offsets B Y) (primeWindow Y) n j : ℝ) - mu Y|) ≤
      4 / lambda Y ^ 4 + 2 * lengthConstant B *
        (lambda Y * exp (-(ε ^ 2 / 36) * nu Y ^ 2)) := by
  filter_upwards [concentrationRadiusData hε, couplingEventually hB,
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 1,
    eventually_ge_atTop (2 : ℝ)] with Y hrad hC hlam hY
  obtain ⟨C⟩ := hC
  refine ⟨hY, ?_⟩
  have hmu : 0 < mu Y := hrad.1
  have hbase := counterEventBound hY C hrad.1 hrad.2.1 hrad.2.2.1
  have hpower : concentrationRadius ε Y ^ 2 = ε ^ 2 * lambda Y * nu Y ^ 2 / 9 := by
    unfold concentrationRadius
    rw [div_pow, mul_pow, mul_pow, sq_sqrt (by linarith : 0 ≤ lambda Y)]
    ring
  have hexponent : ε ^ 2 / 36 * nu Y ^ 2 ≤
      concentrationRadius ε Y ^ 2 / (4 * mu Y) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * mu Y)).mpr
    rw [hpower]
    have hmul := mul_le_mul_of_nonneg_left hrad.2.2.2.2.1
      (mul_nonneg (sq_nonneg ε) (sq_nonneg (nu Y)))
    nlinarith
  have hexp := exp_le_exp.mpr (neg_le_neg hexponent)
  have hK := lengthLinearBound hB hlam
  apply hbase.trans
  apply add_le_add (le_refl _)
  calc
    _ ≤ 2 * (length B Y : ℝ) * exp (-(ε ^ 2 / 36) * nu Y ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [neg_mul] using hexp
    _ ≤ 2 * (lengthConstant B * lambda Y) * exp (-(ε ^ 2 / 36) * nu Y ^ 2) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    _ = _ := by ring

end LambertDigits.Profiles.Adaptive.Window
#print axioms LambertDigits.Profiles.Adaptive.Window.couplingSourceEvent
#print axioms LambertDigits.Profiles.Adaptive.Window.couplingPoissonCoordinate
#print axioms LambertDigits.Profiles.Adaptive.Window.counterEventBound
#print axioms LambertDigits.Profiles.Adaptive.Window.commonCounterBound
