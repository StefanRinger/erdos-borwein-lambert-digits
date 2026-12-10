import LambertDigits.Normality.Divergence.ActiveMoment
import LambertDigits.Normality.Divergence.ActiveProfileMean

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem activeLinearSum_le (S : Finset ℕ) (P : Set ℕ) (N : ℕ) :
    (∑ p ∈ N.primesLE,
      if p ∈ (S : Set ℕ) ∪ P then 1 / (2 * (p : ℝ)) else 0) ≤
      (∑ p ∈ S, 1 / (2 * (p : ℝ))) +
        LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P (N : ℝ) / 2 := by
  have hpoint (p : ℕ) :
      (if p ∈ (S : Set ℕ) ∪ P then 1 / (2 * (p : ℝ)) else 0) ≤
      (if p ∈ S then 1 / (2 * (p : ℝ)) else 0) +
        (if p ∈ P then 1 / (2 * (p : ℝ)) else 0) := by
    have hnonneg : 0 ≤ 1 / (2 * (p : ℝ)) := by positivity
    by_cases hpS : p ∈ S <;> by_cases hpP : p ∈ P <;>
      simp [hpS, hpP] <;> linarith
  have hS : (∑ p ∈ N.primesLE,
      if p ∈ S then 1 / (2 * (p : ℝ)) else 0) ≤
      ∑ p ∈ S, 1 / (2 * (p : ℝ)) := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact (mem_filter.mp hp).2
    · intro p _ _
      positivity
  have hP : (∑ p ∈ N.primesLE,
      if p ∈ P then 1 / (2 * (p : ℝ)) else 0) =
      LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P (N : ℝ) / 2 := by
    unfold LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum
    simp only [Nat.floor_natCast, sum_filter, sum_div]
    apply sum_congr rfl
    intro p _
    by_cases hp : p ∈ P <;>
      simp [hp, div_eq_mul_inv, mul_inv_rev] <;> ring
  calc
    _ ≤ ∑ p ∈ N.primesLE,
        ((if p ∈ S then 1 / (2 * (p : ℝ)) else 0) +
          (if p ∈ P then 1 / (2 * (p : ℝ)) else 0)) :=
      sum_le_sum (fun p _ => hpoint p)
    _ = _ := sum_add_distrib
    _ ≤ _ := add_le_add hS hP.le

/-- Paper: lem:active-mean (Lemma F.4), active-prime moment bound. -/
theorem activeMeanBound {a : ℕ} (d : MStarDataDiv a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        |(d.coeff n : ℝ)| ^ (Real.log (3 / 2) / Real.log d.K)) ≤
        C * x * Real.exp (activeMass d.P₀ x / 2) := by
  let c0 : ℝ := ∏ p ∈ d.S₀, d.C p
  let E : ℝ := ∑ p ∈ d.S₀, 1 / (2 * (p : ℝ))
  let C : ℝ := c0 ^ d.tailExponent * Real.exp (E + 9)
  have hc0 : 0 < c0 := by
    exact prod_pos (fun p hp => lt_of_lt_of_le zero_lt_one (d.one_le_C p hp))
  have hmoment0 : 0 < c0 ^ d.tailExponent := Real.rpow_pos_of_pos hc0 _
  have hC : 0 < C := mul_pos hmoment0 (Real.exp_pos _)
  have hnat (N : ℕ) :
      (∑ n ∈ Ioc 0 N, |(d.coeff n : ℝ)| ^ d.tailExponent) ≤
        C * (N : ℝ) * Real.exp (activeMass d.P₀ (N : ℝ) / 2) := by
    let S : Set ℕ := (d.S₀ : Set ℕ) ∪ d.P₀
    have hlinear := activeLinearSum_le d.S₀ d.P₀ N
    have hprof := activeProfileMeanBound S N
    have hsum :
        (∑ p ∈ N.primesLE,
          @ite ℝ (p ∈ S) (Classical.propDecidable _)
            (1 / (2 * (p : ℝ))) 0) =
        (∑ p ∈ N.primesLE,
          if p ∈ S then 1 / (2 * (p : ℝ)) else 0) := by
      apply sum_congr rfl
      intro p _
      split_ifs <;> rfl
    rw [hsum] at hprof
    calc
      _ ≤ ∑ n ∈ Ioc 0 N,
          c0 ^ d.tailExponent * primeProfile (activeWeight S) n := by
        apply sum_le_sum
        intro n hn
        exact coefficientMoment_le_activeProfile d (mem_Ioc.mp hn).1
      _ = c0 ^ d.tailExponent *
          ∑ n ∈ Ioc 0 N, primeProfile (activeWeight S) n :=
        (mul_sum _ _ _).symm
      _ ≤ c0 ^ d.tailExponent *
          ((N : ℝ) * Real.exp
            ((∑ p ∈ N.primesLE,
              if p ∈ S then 1 / (2 * (p : ℝ)) else 0) + 9)) :=
        mul_le_mul_of_nonneg_left hprof hmoment0.le
      _ ≤ c0 ^ d.tailExponent *
          ((N : ℝ) * Real.exp
            (E + LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum d.P₀ (N : ℝ) / 2 + 9)) := by
        apply mul_le_mul_of_nonneg_left _ hmoment0.le
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
        exact Real.exp_le_exp.mpr (add_le_add hlinear le_rfl)
      _ = C * (N : ℝ) * Real.exp
          (LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum d.P₀ (N : ℝ) / 2) := by
        dsimp only [C]
        rw [show E + LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum d.P₀ (N : ℝ) / 2 + 9 =
          (E + 9) + LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum d.P₀ (N : ℝ) / 2 by ring,
          Real.exp_add]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg hC.le (Nat.cast_nonneg N))
        apply Real.exp_le_exp.mpr
        unfold activeMass
        linarith
  refine ⟨C, hC, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hcut : activeMass d.P₀ (⌊x⌋₊ : ℝ) = activeMass d.P₀ x := by
    simp [activeMass, LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum]
  change (∑ n ∈ Ioc 0 ⌊x⌋₊, |(d.coeff n : ℝ)| ^ d.tailExponent) ≤ _
  calc
    _ ≤ C * (⌊x⌋₊ : ℝ) * Real.exp (activeMass d.P₀ (⌊x⌋₊ : ℝ) / 2) :=
      hnat ⌊x⌋₊
    _ = C * (⌊x⌋₊ : ℝ) * Real.exp (activeMass d.P₀ x / 2) := by rw [hcut]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.floor_le hx0) hC.le) (Real.exp_pos _).le

/-- Paper: lem:active-mean (Lemma F.4), an arbitrary coefficient sequence
    with the given positive-index local representation. -/
theorem activeMeanBound_of_representation {a : ℕ} (d : MStarDataDiv a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      (∑ n ∈ Ioc 0 ⌊x⌋₊, |(u n : ℝ)| ^ d.tailExponent) ≤
        C * x * Real.exp (activeMass d.P₀ x / 2) := by
  obtain ⟨C, hC, hbound⟩ := activeMeanBound d
  refine ⟨C, hC, ?_⟩
  intro x hx
  have hs : (∑ n ∈ Ioc 0 ⌊x⌋₊, |(u n : ℝ)| ^ d.tailExponent) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, |(d.coeff n : ℝ)| ^ d.tailExponent := by
    apply sum_congr rfl
    intro n hn
    rw [hu n (mem_Ioc.mp hn).1]
  rw [hs]
  exact hbound x hx

/-- Paper: lem:active-mean (Lemma F.4), class-membership form retaining
    the data that determine the specified exponent and active scale. -/
theorem activeMeanBound_of_isMStarDiv {a : ℕ} {u : ℕ → ℤ}
    (hu : IsMStarDiv a u) :
    ∃ d : MStarDataDiv a, (∀ n : ℕ, 0 < n → u n = d.coeff n) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
        (∑ n ∈ Ioc 0 ⌊x⌋₊, |(u n : ℝ)| ^ d.tailExponent) ≤
          C * x * Real.exp (activeMass d.P₀ x / 2) := by
  obtain ⟨d, hd⟩ := hu
  exact ⟨d, hd, activeMeanBound_of_representation d hd⟩

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.activeLinearSum_le
#print axioms LambertDigits.Normality.Divergence.activeLinearSum_le
#check LambertDigits.Normality.Divergence.activeMeanBound
#print axioms LambertDigits.Normality.Divergence.activeMeanBound
#check LambertDigits.Normality.Divergence.activeMeanBound_of_representation
#print axioms LambertDigits.Normality.Divergence.activeMeanBound_of_representation
#check LambertDigits.Normality.Divergence.activeMeanBound_of_isMStarDiv
#print axioms LambertDigits.Normality.Divergence.activeMeanBound_of_isMStarDiv
