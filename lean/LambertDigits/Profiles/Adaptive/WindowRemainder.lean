import LambertDigits.Profiles.Adaptive.WindowSample
import LambertDigits.Profiles.Adaptive.RemainderScales
import LambertDigits.Profiles.Adaptive.RemainderDecomposition
import LambertDigits.Profiles.Adaptive.MomentTransport

/-! # The complete second remainder moment on the literal source -/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Window
open LambertDigits.Averages LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Arithmetic.Model.PaperParameter (lambda nu)
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:window (Lemma F.31), the actual remainder at every offset.
-/
def remainder (f : ℕ → ℕ) (B : ℕ) (Y : ℝ) (n : ℕ) (j : Offset (offsets B Y)) : ℕ :=
  f (n + j.val) - count (offsets B Y) (primeWindow Y) n j

/-- Paper: lem:window (Lemma F.31), the exact counter and remainder identity.
-/
theorem counterAddRemainder {f : ℕ → ℕ} (hf : IsFactorCount f)
    (B : ℕ) (Y : ℝ) (n : ℕ) (j : Offset (offsets B Y)) :
    count (offsets B Y) (primeWindow Y) n j + remainder f B Y n j = f (n + j.val) := by
  have hP : ∀ p ∈ primeWindow Y, p.Prime := by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hn : n + j.val ≠ 0 := by have hj := (mem_Icc.mp j.property).1; omega
  exact primeCountAddRemainder hf (primeWindow Y) hP (n + j.val) hn

/-- Paper: lem:window (Lemma F.31(b)), a finite second-moment bound on the
actual shifted sample, uniform in the chosen coordinate.
-/
theorem remainderSecondMomentFinite {B : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    (hK : (length B Y : ℝ) ≤ Y)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    (hXx : (⌊5 * Y⌋₊ : ℝ) < (Y ^ (1 / 3 : ℝ)) ^ 4)
    (j : Offset (offsets B Y)) :
    (sourceSample Y hY).mean (fun n => (remainder f B Y n j : ℝ) ^ 2) ≤
      3 * (10 * (primeSubsetMass (omittedPrimes Y) ^ 2 +
        3 * primeSubsetMass (omittedPrimes Y) + 6) + 9 + 10 * (16 * exp 9)) := by
  obtain ⟨hX, hm, hmass⟩ := shiftedSourcePointMasses hY hK j
  have hP : ∀ p ∈ primeWindow Y, p.Prime := by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hO : ∀ p ∈ omittedPrimes Y, p.Prime := by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
  have hcard : ((omittedPrimes Y).card : ℝ) ^ 2 ≤ (⌊5 * Y⌋₊ : ℝ) := by
    exact_mod_cast omittedPrimesCardSquaredBound (show 1 ≤ Y by linarith)
  apply remainderSecondMomentUnderPointMasses (sourceSample Y hY)
    (fun n => ((n + j.val : ℕ) : ℤ)) (fun n => remainder f B Y n j)
    (omittedPrimes Y) hO ⌊5 * Y⌋₊ hX hcard 10 (by norm_num) hm (fun k _ => hmass k)
  intro n hn
  have hnj : 0 < n + j.val := by have hj := (mem_Icc.mp j.property).1; omega
  have hnjX : n + j.val ≤ ⌊5 * Y⌋₊ := by
    have h := (mem_Ico.mp (hm n hn)).2
    omega
  have hsize : ((n + j.val : ℕ) : ℝ) < (Y ^ (1 / 3 : ℝ)) ^ 4 :=
    (show ((n + j.val : ℕ) : ℝ) ≤ (⌊5 * Y⌋₊ : ℝ) by exact_mod_cast hnjX).trans_lt hXx
  simpa only [remainder, primeRemainder, primeDivisorCount, count,
    omittedPrimes, Int.natAbs_natCast] using
    primeRemainderBound hf (primeWindow Y) hP (n + j.val) hnj
      (Real.one_le_rpow (show 1 ≤ Y by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 3)) hsize

/-- Paper: lem:window (Lemma F.31(b)), an absolute remainder-moment constant.
-/
def remainderMomentConstant : ℝ :=
  3 * (10 * ((21 : ℝ) ^ 2 + 3 * 21 + 6) + 9 + 10 * (16 * exp 9))

/-- Paper: lem:window (Lemma F.31(b)), the complete uniform O(nu²) bound.
-/
theorem remainderSecondMomentEventually {B : ℕ} (hB : 2 ≤ B)
    {f : ℕ → ℕ} (hf : IsFactorCount f) :
    ∀ᶠ Y : ℝ in atTop, ∃ hY : 2 ≤ Y,
      ∀ j : Offset (offsets B Y),
        (sourceSample Y hY).mean (fun n => (remainder f B Y n j : ℝ) ^ 2) ≤
          remainderMomentConstant * nu Y ^ 2 := by
  filter_upwards [remainderScalesEventually, lengthLeScaleEventually hB,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1,
    eventually_ge_atTop (2 : ℝ)] with Y hscale hK hnu hY
  refine ⟨hY, ?_⟩
  intro j
  have hraw := remainderSecondMomentFinite hY hK hf hscale.2.2.1 j
  refine hraw.trans ?_
  have hσ : primeSubsetMass (omittedPrimes Y) ≤ 21 * nu Y := by
    simpa only [primeSubsetMass, omittedPrimeMass, one_div] using hscale.2.2.2.2
  have hσ0 := primeSubsetMassNonneg (omittedPrimes Y)
  have hσsq := pow_le_pow_left₀ hσ0 hσ 2
  have hνsq : nu Y ≤ nu Y ^ 2 := by nlinarith
  have h1sq : 1 ≤ nu Y ^ 2 := by nlinarith
  have hΩsq := mul_le_mul_of_nonneg_left h1sq (by positivity : 0 ≤ 16 * exp (9 : ℝ))
  unfold remainderMomentConstant
  nlinarith

end LambertDigits.Profiles.Adaptive.Window
#print axioms LambertDigits.Profiles.Adaptive.Window.counterAddRemainder
#print axioms LambertDigits.Profiles.Adaptive.Window.remainderSecondMomentFinite
#print axioms LambertDigits.Profiles.Adaptive.Window.remainderSecondMomentEventually
