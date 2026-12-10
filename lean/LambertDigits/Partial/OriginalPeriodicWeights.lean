import LambertDigits.Partial.OriginalLabelWeights
import LambertDigits.NumberFields.Galois.ResonanceMarksMoments
import LambertDigits.Collision.MarksAutocorrelation
import LambertDigits.Collision.PeriodicMean

/-!
# Fixed original mark and phase autocorrelations

The selected original unit class is retained in every phase indicator.
The periodic weight counts all source residue pairs with the same phase,
including distinct source residues; it is not a diagonal residue count.
-/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Classical Topology
namespace LambertDigits.Partial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

private instance originalMarkPeriodNeZero (r P k : ℕ) :
    NeZero (d.markPeriod r P k) := ⟨(d.markPeriod_pos r P k).ne'⟩

/-- Paper: prop:res-collision-upper (Proposition 3.4), an actual
periodic indicator of the prescribed original mark and one phase. -/
def recordedPhaseTest (r R γ P k φ : ℕ) (a : ZMod (d.markPeriod r P k)) : ℝ :=
  if d.residueMarkPredicate r R γ φ (d.periodicMarkLabel r P k a.val) then 1 else 0

/-- Paper: prop:res-collision-upper (Proposition 3.4), reading a
natural source representative gives exactly the existing periodic label. -/
theorem recordedPhaseTestNatCast (r R γ P k φ n : ℕ) :
    recordedPhaseTest d r R γ P k φ (n : ZMod (d.markPeriod r P k)) =
      if d.residueMarkPredicate r R γ φ (d.periodicMarkLabel r P k n) then 1 else 0 := by
  unfold recordedPhaseTest
  rw [ZMod.val_natCast, (d.periodicMarkLabel_periodic r P k).map_mod_nat]

/-- Paper: prop:res-collision-upper (Proposition 3.4), the exact
period mean is the already established original capped class density. -/
theorem recordedPhaseTestMean (r R γ P k φ : ℕ) :
    (d.markPeriod r P k : ℝ)⁻¹ *
      ∑ a : ZMod (d.markPeriod r P k), recordedPhaseTest d r R γ P k φ a =
      d.cappedClassDensity r R γ φ P k := by
  rw [sum_zmod_eq_sum_fin]
  simp_rw [recordedPhaseTestNatCast]
  rw [Fin.sum_univ_eq_sum_range (fun n => if d.residueMarkPredicate r R γ φ
    (d.periodicMarkLabel r P k n) then (1 : ℝ) else 0)]
  unfold LambertDigits.NumberFields.Galois.PartiallyActiveData.cappedClassDensity
    LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity
  simp only [Finset.sum_boole]
  ring

/-- Paper: prop:res-collision-upper (Proposition 3.4), the sum of
phase pair indicators is precisely the selected original class test. -/
theorem recordedPhasePairIndicator (r R γ P k n m : ℕ) :
    (∑ φ ∈ range t,
      (if d.residueMarkPredicate r R γ φ (d.periodicMarkLabel r P k n) then (1 : ℝ) else 0) *
      (if d.residueMarkPredicate r R γ φ (d.periodicMarkLabel r P k m) then (1 : ℝ) else 0)) =
      if acceptedOriginalLabels c t r R γ
        (d.periodicMarkLabel r P k n) (d.periodicMarkLabel r P k m) then 1 else 0 := by
  have hphase : d.phaseIndex (d.periodicMarkLabel r P k n).2 =
      d.phaseIndex (d.periodicMarkLabel r P k m).2 ↔
      (d.periodicMarkLabel r P k n).2 = (d.periodicMarkLabel r P k m).2 := by
    constructor
    · intro h
      have hh := congrArg (fun a : ℕ => (a : ℤ)) h
      simpa only [d.periodicMarkLabel_phaseIndex_cast] using hh
    · intro h
      rw [h]
  have haccept : acceptedOriginalLabels c t r R γ
      (d.periodicMarkLabel r P k n) (d.periodicMarkLabel r P k m) ↔
      d.unitClass r R γ (d.periodicMarkLabel r P k n) ∧
      d.unitClass r R γ (d.periodicMarkLabel r P k m) ∧
      d.phaseIndex (d.periodicMarkLabel r P k n).2 =
        d.phaseIndex (d.periodicMarkLabel r P k m).2 := by
    rw [hphase]
    simp only [acceptedOriginalLabels, LambertDigits.NumberFields.Galois.PartiallyActiveData.unitClass]
    tauto
  simp_rw [haccept, d.residueMarkPredicate_iff_phaseIndex]
  by_cases hn : d.unitClass r R γ (d.periodicMarkLabel r P k n)
  · by_cases hm : d.unitClass r R γ (d.periodicMarkLabel r P k m)
    · simp only [hn, hm, true_and]
      by_cases hp : d.phaseIndex (d.periodicMarkLabel r P k n).2 =
          d.phaseIndex (d.periodicMarkLabel r P k m).2
      · rw [hp]
        simp [d.phaseIndex_lt]
      · rw [if_neg hp]
        apply sum_eq_zero
        intro φ hφ
        by_cases hφn : d.phaseIndex (d.periodicMarkLabel r P k n).2 = φ
        · have hφm : d.phaseIndex (d.periodicMarkLabel r P k m).2 ≠ φ := by
            intro hh
            exact hp (hφn.trans hh.symm)
          simp [hφm]
        · simp [hφn]
    · simp [hm]
  · simp [hn]

/-- Paper: prop:res-collision-upper (Proposition 3.4), the complete
real autocorrelation of the fixed selected mark/phase indicators. -/
def originalPeriodicWeightReal (r R γ P k : ℕ) (b : ℤ) : ℝ :=
  ∑ φ ∈ range t, (d.markPeriod r P k : ℝ)⁻¹ *
    ∑ a : ZMod (d.markPeriod r P k), recordedPhaseTest d r R γ P k φ a *
      recordedPhaseTest d r R γ P k φ (a + (b : ZMod (d.markPeriod r P k)))

/-- Paper: prop:res-collision-upper (Proposition 3.4), complex
embedding of the unchanged fixed-period original pair weight. -/
def originalPeriodicWeight (r R γ P k : ℕ) (b : ℤ) : ℂ :=
  (originalPeriodicWeightReal d r R γ P k b : ℂ)

/-- Paper: prop:res-collision-upper (Proposition 3.4), the fixed
period is independent of the source gap. -/
theorem originalPeriodicWeightPeriodic (r R γ P k : ℕ) :
    Function.Periodic (originalPeriodicWeight d r R γ P k) (d.markPeriod r P k : ℤ) := by
  intro b
  simp only [originalPeriodicWeight, originalPeriodicWeightReal, Int.cast_add,
    Int.cast_natCast, ZMod.natCast_self, add_zero]

/-- Paper: prop:res-collision-upper (Proposition 3.4), exchanging
the two actual source residues makes the full pair weight even. -/
theorem originalPeriodicWeightEven (r R γ P k : ℕ) (b : ℤ) :
    originalPeriodicWeight d r R γ P k (-b) = originalPeriodicWeight d r R γ P k b := by
  unfold originalPeriodicWeight originalPeriodicWeightReal
  apply congrArg (fun x : ℝ => (x : ℂ))
  apply sum_congr rfl
  intro φ hφ
  apply congrArg (fun x : ℝ => (d.markPeriod r P k : ℝ)⁻¹ * x)
  simpa only [Int.cast_neg] using
    periodic_autocorrelation_neg (recordedPhaseTest d r R γ P k φ)
      (b : ZMod (d.markPeriod r P k))

/-- Paper: prop:res-collision-upper (Proposition 3.4), the mean
of all actual residue pairs is the square sum of the actual phase masses. -/
theorem originalPeriodicWeightMean (r R γ P k : ℕ) :
    periodicWeightMean (d.markPeriod r P k) (originalPeriodicWeight d r R γ P k) =
      ∑ φ ∈ range t, (d.cappedClassDensity r R γ φ P k : ℂ) ^ 2 := by
  have hmean (φ : ℕ) := periodic_autocorrelation_mean
    (recordedPhaseTest d r R γ P k φ) (d.markPeriod r P k : ℝ)⁻¹
  have hmean' (φ : ℕ) : (d.markPeriod r P k : ℝ)⁻¹ *
      (∑ b : Fin (d.markPeriod r P k), (d.markPeriod r P k : ℝ)⁻¹ *
        ∑ a : ZMod (d.markPeriod r P k), recordedPhaseTest d r R γ P k φ a *
          recordedPhaseTest d r R γ P k φ (a + (b.val : ZMod (d.markPeriod r P k)))) =
      d.cappedClassDensity r R γ φ P k ^ 2 := by
    have hh := hmean φ
    rw [recordedPhaseTestMean] at hh
    rw [sum_zmod_eq_sum_fin] at hh
    exact hh
  unfold periodicWeightMean originalPeriodicWeight originalPeriodicWeightReal
  simp only [Complex.ofReal_sum]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro φ hφ
  have hm := congrArg (fun x : ℝ => (x : ℂ)) (hmean' φ)
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_pow, Int.cast_natCast] using hm

/-- Paper: prop:res-collision-upper (Proposition 3.4), after the
original rational-grid factor and unordered-pair factor the fixed
period means approach exactly the original collision constant. -/
theorem originalPeriodicCollisionConstantTendsto (r R γ : ℕ) :
    Tendsto (fun P : ℕ => ((t : ℂ) / r / 2) *
      periodicWeightMean (d.markPeriod r P (2 * P))
        (originalPeriodicWeight d r R γ P (2 * P))) atTop
      (𝓝 (d.collisionConstant r R γ : ℂ)) := by
  have hh := (Complex.continuous_ofReal.tendsto _).comp (d.classSquareMass_tendsto r R γ)
  have hh' := hh.div_const (2 : ℂ)
  have he (P : ℕ) : ((t : ℂ) / r / 2) *
      periodicWeightMean (d.markPeriod r P (2 * P))
        (originalPeriodicWeight d r R γ P (2 * P)) =
      (d.classSquareMass r R γ P (2 * P) : ℂ) / 2 := by
    rw [originalPeriodicWeightMean]
    unfold LambertDigits.NumberFields.Galois.PartiallyActiveData.classSquareMass
    push_cast
    ring
  simpa only [Function.comp_apply, ← he, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)] using hh'

end LambertDigits.Partial
