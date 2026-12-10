import LambertDigits.Profiles.Adaptive.SmallExponentMoment
import LambertDigits.Profiles.Adaptive.RemainderEvents

/-! # Small exponential moments of the actual dependent arithmetic remainder -/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Window
open LambertDigits.Averages LambertDigits.Arithmetic.Model.ModelImport
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The true omitted-prime and repeated-prime terms are evaluated at the same
shifted source integer, and their deterministic sum bounds the remainder.
-/
theorem remainderBoundOnSource {B : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    (hK : (length B Y : ℝ) ≤ Y) {f : ℕ → ℕ} (hf : IsFactorCount f)
    (hXx : (⌊5 * Y⌋₊ : ℝ) < (Y ^ (1 / 3 : ℝ)) ^ 4)
    (j : Offset (offsets B Y)) (n : ℕ) (hn : n ∈ (sourceSample Y hY).s) :
    (remainder f B Y n j : ℝ) ≤
      (restrictedPrimeCount (omittedPrimes Y : Set ℕ) (n + j.val) : ℝ) + 3 +
        (omegaExcess (n + j.val) : ℝ) := by
  obtain ⟨_, hm, _⟩ := shiftedSourcePointMasses hY hK j
  have hP : ∀ p ∈ primeWindow Y, p.Prime := by
    intro p hp; exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hO : ∀ p ∈ omittedPrimes Y, p.Prime := by
    intro p hp; exact (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
  have hnj : 0 < n + j.val := by have := (mem_Icc.mp j.property).1; omega
  have hnjX : n + j.val ≤ ⌊5 * Y⌋₊ := by
    have h := (mem_Ico.mp (hm n hn)).2
    omega
  have hsize : ((n + j.val : ℕ) : ℝ) < (Y ^ (1 / 3 : ℝ)) ^ 4 :=
    (show ((n + j.val : ℕ) : ℝ) ≤ (⌊5 * Y⌋₊ : ℝ) by exact_mod_cast hnjX).trans_lt hXx
  have hrest := primeRemainderBound hf (primeWindow Y) hP (n + j.val) hnj
    (Real.one_le_rpow (show 1 ≤ Y by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 3)) hsize
  change (remainder f B Y n j : ℝ) ≤
    primeSubsetCount (omittedPrimes Y) ((n + j.val : ℕ) : ℤ) + 3 + (omegaExcess (n + j.val) : ℝ) at hrest
  rw [primeSubsetCountEqRestricted _ hO _ hnj.ne'] at hrest
  exact hrest

/-- Paper: prop:bounded (Proposition F.33), Step 3.
A small exponential moment of the genuine dependent remainder, uniform
in all coordinates of the original source.
-/
theorem remainderSmallExponentialMomentFinite {B : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    (hK : (length B Y : ℝ) ≤ Y) {f : ℕ → ℕ} (hf : IsFactorCount f)
    (hXx : (⌊5 * Y⌋₊ : ℝ) < (Y ^ (1 / 3 : ℝ)) ^ 4)
    (j : Offset (offsets B Y)) {q : ℝ} (hq : 0 ≤ q)
    (hqsmall : 2 * q ≤ log (3 / 2 : ℝ)) :
    (sourceSample Y hY).mean (fun n => exp (q * (remainder f B Y n j : ℝ))) ≤
      exp (3 * q) * exp ((log 10 + (omittedPrimeMass Y / 2 + 9)) *
        ((2 * q) / log (3 / 2 : ℝ))) := by
  let S := sourceSample Y hY
  let A := fun n => (restrictedPrimeCount (omittedPrimes Y : Set ℕ) (n + j.val) : ℝ)
  let E := fun n => (omegaExcess (n + j.val) : ℝ)
  let D := log 10 + (omittedPrimeMass Y / 2 + 9)
  have hb : 0 < log (3 / 2 : ℝ) := log_pos (by norm_num)
  have hex (k : ℕ) : exp (log (3 / 2 : ℝ) * (k : ℝ)) = (3 / 2 : ℝ) ^ k := by
    rw [mul_comm, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
  have hD : exp D = 10 * exp (omittedPrimeMass Y / 2 + 9) := by
    dsimp only [D]
    rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 10)]
  have hA : S.mean (fun n => exp (log (3 / 2 : ℝ) * A n)) ≤ exp D := by
    simpa only [S, A, hex, hD] using omittedExponentialMomentOnSource hY hK j
  have hmass : 0 ≤ omittedPrimeMass Y := sum_nonneg (fun _ _ => by positivity)
  have hE : S.mean (fun n => exp (log (3 / 2 : ℝ) * E n)) ≤ exp D := by
    rw [hD]
    apply (show S.mean (fun n => exp (log (3 / 2 : ℝ) * E n)) ≤ 10 * exp 9 from by
      simpa only [S, E, hex] using excessExponentialMomentOnSource hY hK j).trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
  have hq2 : 0 ≤ 2 * q := by positivity
  have hAsmall := sampleExponentialInterpolation S A hb hq2 hqsmall hA
  have hEsmall := sampleExponentialInterpolation S E hb hq2 hqsmall hE
  have hsum := sampleExponentialOfSumBound S
    (fun n => (remainder f B Y n j : ℝ)) A E hq
    (fun n hn => remainderBoundOnSource hY hK hf hXx j n hn)
  have hmean := add_le_add hAsmall hEsmall
  have hmul := mul_le_mul_of_nonneg_left hmean
    (show 0 ≤ exp (q * 3) / 2 by positivity)
  have hfinal := hsum.trans hmul
  convert! hfinal using 1 <;> simp only [mul_comm q 3, D] <;> ring

end LambertDigits.Profiles.Adaptive.Window
#print axioms LambertDigits.Profiles.Adaptive.Window.remainderBoundOnSource
#print axioms LambertDigits.Profiles.Adaptive.Window.remainderSmallExponentialMomentFinite
