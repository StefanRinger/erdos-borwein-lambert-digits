import LambertDigits.Profiles.Adaptive.ExponentialTransport
import LambertDigits.Profiles.Adaptive.WindowRemainder
import LambertDigits.Profiles.Adaptive.ConcentrationParameters

/-! # The common arithmetic remainder event in the tighter window -/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages
set_option backward.isDefEq.respectTransparency false

theorem primeSubsetCountEqRestricted (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) (hn : n ≠ 0) :
    primeSubsetCount P (n : ℤ) = (restrictedPrimeCount (P : Set ℕ) n : ℝ) := by
  rw [primeSubsetCountEqCardFilter]
  congr 1
  unfold restrictedPrimeCount
  congr 1
  ext p
  simp only [mem_filter, Nat.mem_primeFactors, Set.mem_setOf_eq, mem_coe]
  constructor
  · rintro ⟨hp, hdvd⟩
    exact ⟨⟨hP p hp, by exact_mod_cast hdvd, hn⟩, hp⟩
  · rintro ⟨⟨_, hdvd, _⟩, hp⟩
    exact ⟨hp, by exact_mod_cast hdvd⟩

namespace Window
open LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Arithmetic.Model.PaperParameter (lambda nu)

/-- Paper: lem:window (Lemma F.31(c)), an exponential tail for the
actual dependent remainder at any one coordinate.
-/
theorem remainderEventBound {B : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    (hK : (length B Y : ℝ) ≤ Y)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    (hXx : (⌊5 * Y⌋₊ : ℝ) < (Y ^ (1 / 3 : ℝ)) ^ 4)
    (j : Offset (offsets B Y)) {t : ℝ} (ht : 9 ≤ t) :
    sampleEvent (sourceSample Y hY) (fun n => t < (remainder f B Y n j : ℝ)) ≤
      20 * exp (omittedPrimeMass Y / 2 + 9 - log (3 / 2 : ℝ) * (t / 3)) := by
  let A := fun n => restrictedPrimeCount (omittedPrimes Y : Set ℕ) (n + j.val)
  let E := fun n => omegaExcess (n + j.val)
  have hsubset : ∀ n ∈ (sourceSample Y hY).s,
      t < (remainder f B Y n j : ℝ) → t / 3 < (A n : ℝ) ∨ t / 3 < (E n : ℝ) := by
    intro n hn hbad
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
      primeSubsetCount (omittedPrimes Y) ((n + j.val : ℕ) : ℤ) + 3 + (E n : ℝ) at hrest
    rw [primeSubsetCountEqRestricted _ hO _ hnj.ne'] at hrest
    change (remainder f B Y n j : ℝ) ≤ (A n : ℝ) + 3 + (E n : ℝ) at hrest
    by_contra h
    push_neg at h
    linarith
  have hA := sampleExponentialTail (sourceSample Y hY) A
    (omittedExponentialMomentOnSource hY hK j) (t / 3)
  have hE := sampleExponentialTail (sourceSample Y hY) E
    (excessExponentialMomentOnSource hY hK j) (t / 3)
  have hmass0 : 0 ≤ omittedPrimeMass Y := sum_nonneg (fun _ _ => by positivity)
  have hle : exp 9 ≤ exp (omittedPrimeMass Y / 2 + 9) := exp_le_exp.mpr (by linarith)
  calc
    _ ≤ sampleEvent (sourceSample Y hY) (fun n => t / 3 < (A n : ℝ) ∨ t / 3 < (E n : ℝ)) :=
      sampleEventMono _ _ _ hsubset
    _ ≤ sampleEvent (sourceSample Y hY) (fun n => t / 3 < (A n : ℝ)) +
        sampleEvent (sourceSample Y hY) (fun n => t / 3 < (E n : ℝ)) := sampleEventOr _ _ _
    _ ≤ (10 * exp (omittedPrimeMass Y / 2 + 9) + 10 * exp 9) *
        exp (-log (3 / 2 : ℝ) * (t / 3)) := by nlinarith [hA, hE]
    _ ≤ 20 * exp (omittedPrimeMass Y / 2 + 9) * exp (-log (3 / 2 : ℝ) * (t / 3)) := by
      have he := exp_pos (-log (3 / 2 : ℝ) * (t / 3))
      nlinarith
    _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

/-- Paper: lem:window (Lemma F.31(c)), the uniform common remainder
bound, obtained by a union bound without assuming independence.
-/
theorem commonRemainderBound {B : ℕ} (hB : 2 ≤ B)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∃ hY : 2 ≤ Y,
      sampleEvent (sourceSample Y hY)
        (fun n => ∃ j : Offset (offsets B Y),
          concentrationRadius ε Y < (remainder f B Y n j : ℝ)) ≤
      20 * exp 9 * lengthConstant B *
        (lambda Y * exp ((21 / 2 : ℝ) * nu Y -
          (log (3 / 2 : ℝ) * ε / 9) * sqrt (lambda Y) * nu Y)) := by
  filter_upwards [concentrationRadiusData hε, remainderScalesEventually,
    lengthLeScaleEventually hB, LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 1,
    eventually_ge_atTop (2 : ℝ)] with Y hrad hscale hK hlam hY
  refine ⟨hY, ?_⟩
  have hpoint (j : Offset (offsets B Y)) :=
    remainderEventBound hY hK hf hscale.2.2.1 j hrad.2.2.2.2.2
  have hσ := hscale.2.2.2.2
  have hKlin := lengthLinearBound hB hlam
  have hsum := sampleEventFiniteUnion (sourceSample Y hY)
    (univ : Finset (Offset (offsets B Y)))
    (fun j n => concentrationRadius ε Y < (remainder f B Y n j : ℝ))
  simp only [mem_univ, true_and] at hsum
  calc
    _ ≤ ∑ j : Offset (offsets B Y), sampleEvent (sourceSample Y hY)
        (fun n => concentrationRadius ε Y < (remainder f B Y n j : ℝ)) := hsum
    _ ≤ (length B Y : ℝ) *
        (20 * exp (omittedPrimeMass Y / 2 + 9 -
          log (3 / 2 : ℝ) * (concentrationRadius ε Y / 3))) := by
      have hs := sum_le_sum (s := (univ : Finset (Offset (offsets B Y))))
        (fun j _ => hpoint j)
      simpa only [sum_const, nsmul_eq_mul, card_univ, Offset, Fintype.card_coe,
        offsetsCard] using hs
    _ ≤ (lengthConstant B * lambda Y) *
        (20 * exp (21 * nu Y / 2 + 9 -
          log (3 / 2 : ℝ) * (concentrationRadius ε Y / 3))) := by
      apply mul_le_mul hKlin
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num))
        (by positivity) (by positivity [lengthConstantPos hB])
    _ = _ := by
      unfold concentrationRadius
      rw [show 21 * nu Y / 2 + 9 - log (3 / 2 : ℝ) * (ε * sqrt (lambda Y) * nu Y / 3 / 3) =
        9 + ((21 / 2 : ℝ) * nu Y - (log (3 / 2 : ℝ) * ε / 9) * sqrt (lambda Y) * nu Y) by ring,
        exp_add]
      ring

end Window
end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Window.remainderEventBound
#print axioms LambertDigits.Profiles.Adaptive.Window.commonRemainderBound
