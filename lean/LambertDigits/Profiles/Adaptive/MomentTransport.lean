import LambertDigits.Profiles.Adaptive.PrimeSubsetSecondMoment

/-! # Second moments under the actual point-mass bound -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:window (Lemma F.31(b)), exact conversion between the two
integer conventions for a positive finite prefix.
-/
theorem sumNatAbsInterval (F : ℕ → ℝ) (X : ℕ) :
    (∑ k ∈ Ico (1 : ℤ) ((X : ℤ) + 1), F k.natAbs) =
      ∑ n ∈ Ioc 0 X, F n := by
  apply sum_bij (fun k _ => k.natAbs)
  · intro k hk
    obtain ⟨hk1, hkX⟩ := mem_Ico.mp hk
    have he : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg (by omega)
    apply mem_Ioc.mpr
    constructor <;> omega
  · intro a ha b hb hab
    have ha0 : 0 ≤ a := by have := (mem_Ico.mp ha).1; omega
    have hb0 : 0 ≤ b := by have := (mem_Ico.mp hb).1; omega
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) hab
    simpa only [Int.natAbs_of_nonneg ha0, Int.natAbs_of_nonneg hb0] using hcast
  · intro n hn
    refine ⟨(n : ℤ), ?_, by simp⟩
    obtain ⟨hn0, hnX⟩ := mem_Ioc.mp hn
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro k _
    rfl

/-- Paper: lem:window (Lemma F.31(b)), the absolute second excess moment on
the exact integer interval used by the point-mass transport.
-/
theorem omegaExcessIntervalSecondMoment (X : ℕ) (hX : 0 < X) :
    (intervalSample 1 ((X : ℤ) + 1) (by omega)).mean
      (fun k => (omegaExcess k.natAbs : ℝ) ^ 2) ≤ 16 * Real.exp 9 := by
  rw [intervalMeanEqSumDiv X hX, sumNatAbsInterval (fun n => (omegaExcess n : ℝ) ^ 2) X]
  apply (div_le_iff₀ (by exact_mod_cast hX : (0 : ℝ) < X)).mpr
  simpa only [mul_assoc, mul_comm, mul_left_comm] using omegaExcessSecondMoment X

/-- Paper: lem:window (Lemma F.31(b)), excess transport under a point-mass
bound; the observable may depend on every other coordinate.
-/
theorem omegaExcessSecondMomentUnderPointMasses {ι : Type*}
    (S : Sample ι) (m : ι → ℤ) (X : ℕ) (hX : 0 < X)
    (A : ℝ) (hA : 0 ≤ A)
    (hm : ∀ i ∈ S.s, m i ∈ Ico (1 : ℤ) ((X : ℤ) + 1))
    (hmass : ∀ k ∈ Ico (1 : ℤ) ((X : ℤ) + 1), S.law m k ≤ A / (X : ℝ)) :
    S.mean (fun i => (omegaExcess (m i).natAbs : ℝ) ^ 2) ≤
      A * (16 * Real.exp 9) :=
  (meanUnderPointMasses S m X hX A hA hm hmass
    (fun k => (omegaExcess k.natAbs : ℝ) ^ 2) (fun k _ => sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (omegaExcessIntervalSecondMoment X hX) hA)

/-- Paper: lem:window (Lemma F.31(b)), the second-moment consequence of the
deterministic prime-remainder decomposition. No independence is assumed.
-/
theorem remainderSecondMomentUnderPointMasses {ι : Type*}
    (S : Sample ι) (m : ι → ℤ) (r : ι → ℕ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (X : ℕ) (hX : 0 < X)
    (hcard : (P.card : ℝ) ^ 2 ≤ X) (A : ℝ) (hA : 0 ≤ A)
    (hm : ∀ i ∈ S.s, m i ∈ Ico (1 : ℤ) ((X : ℤ) + 1))
    (hmass : ∀ k ∈ Ico (1 : ℤ) ((X : ℤ) + 1), S.law m k ≤ A / (X : ℝ))
    (hrest : ∀ i ∈ S.s, (r i : ℝ) ≤
      primeSubsetCount P (m i) + 3 + (omegaExcess (m i).natAbs : ℝ)) :
    S.mean (fun i => (r i : ℝ) ^ 2) ≤
      3 * (A * (primeSubsetMass P ^ 2 + 3 * primeSubsetMass P + 6) +
        9 + A * (16 * Real.exp 9)) := by
  have hsmall := primeSubsetCountSecondMomentUnderPointMasses
    S m P hP X hX hcard A hA hm hmass
  have hexcess := omegaExcessSecondMomentUnderPointMasses S m X hX A hA hm hmass
  have hpoint : ∀ i ∈ S.s, (r i : ℝ) ^ 2 ≤
      3 * (primeSubsetCount P (m i) ^ 2 + 9 + (omegaExcess (m i).natAbs : ℝ) ^ 2) := by
    intro i hi
    have ha0 := primeSubsetCountNonneg P (m i)
    have he0 : (0 : ℝ) ≤ omegaExcess (m i).natAbs := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r i := Nat.cast_nonneg _
    have hbound := pow_le_pow_left₀ hr0 (hrest i hi) 2
    nlinarith [sq_nonneg (primeSubsetCount P (m i) - 3),
      sq_nonneg (primeSubsetCount P (m i) - (omegaExcess (m i).natAbs : ℝ)),
      sq_nonneg ((omegaExcess (m i).natAbs : ℝ) - 3)]
  calc
    _ ≤ S.mean (fun i => 3 * (primeSubsetCount P (m i) ^ 2 + 9 +
        (omegaExcess (m i).natAbs : ℝ) ^ 2)) := S.mean_mono hpoint
    _ = 3 * (S.mean (fun i => primeSubsetCount P (m i) ^ 2) + 9 +
        S.mean (fun i => (omegaExcess (m i).natAbs : ℝ) ^ 2)) := by
      rw [S.mean_const_mul, S.mean_add, S.mean_add, S.mean_const]
    _ ≤ _ := by linarith

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.sumNatAbsInterval
#print axioms LambertDigits.Profiles.Adaptive.omegaExcessIntervalSecondMoment
#print axioms LambertDigits.Profiles.Adaptive.omegaExcessSecondMomentUnderPointMasses
#print axioms LambertDigits.Profiles.Adaptive.remainderSecondMomentUnderPointMasses
