import LambertDigits.Foundations.Analytic.PaperSaturationBounds

/-! # The finite arithmetic mass of the literal common bad event -/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology BigOperators
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:res-global-bad (Equation C.9), the literal three failures
on one signed source, bounded on the unchanged positive prefix. -/
theorem paperSourceBadPrefixCountLe (X u : ℝ) (S : Finset ℕ) (b : ℤ) (V : ℕ)
    (hP : 1 ≤ P X) (hlambda : 0 < lambda X)
    (hS : ∀ n ∈ S, 1 ≤ (n : ℤ) + b ∧ (n : ℤ) + b ≤ (V : ℤ))
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    (∑ n ∈ S, if ¬ paperSourceGood X u (signedSource n b) then (1 : ℝ) else 0) ≤
      (V : ℝ) / P X + (V : ℝ) * (P X : ℝ) * (lambda X) ^ (-30 : ℝ) +
        z ^ (-(w X : ℝ)) * (V : ℝ) *
          exp ((z - 1) * ∑ p ∈ V.primesLE.filter
            (fun p => p ∈ outsidePrimes X u), (p : ℝ)⁻¹ + momentError z) := by
  have hpoint (n : ℕ) :
      (if ¬ paperSourceGood X u (signedSource n b) then (1 : ℝ) else 0) ≤
      (if ∃ p : ℕ, p.Prime ∧ P X < p ∧ p ^ 2 ∣ signedSource n b then 1 else 0) +
      (if ∃ p ∈ (P X).primesLE,
        p ^ LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X p ∣ signedSource n b then 1 else 0) +
      (if w X < OmegaIn (outsidePrimes X u) (signedSource n b) then 1 else 0) := by
    by_cases hbad : ¬ paperSourceGood X u (signedSource n b)
    · obtain hs | hp | ho := (paperSourceBadIff X u (signedSource n b)).mp hbad
      · simp only [if_pos hbad, if_pos hs]
        split_ifs <;> norm_num
      · simp only [if_pos hbad, if_pos hp]
        split_ifs <;> norm_num
      · simp only [if_pos hbad, if_pos ho]
        split_ifs <;> norm_num
    · simp only [if_neg hbad]
      positivity
  have hsquare := signedPrimeSquareCountLe S b V hP hS
  have hsaturation := signedPaperSaturationCountLe X hlambda S b V hS
  have homega := signedOmegaTailCountLe (outsidePrimes X u) S b V
    (B := (w X : ℝ)) hz1 hz2 hS
  simp only [Nat.cast_lt] at homega
  calc
    _ ≤ ∑ n ∈ S,
        ((if ∃ p : ℕ, p.Prime ∧ P X < p ∧ p ^ 2 ∣ signedSource n b then (1 : ℝ) else 0) +
        (if ∃ p ∈ (P X).primesLE,
          p ^ LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X p ∣ signedSource n b then 1 else 0) +
        (if w X < OmegaIn (outsidePrimes X u) (signedSource n b) then 1 else 0)) :=
      sum_le_sum (fun n hn => hpoint n)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib]
      exact add_le_add (add_le_add hsquare hsaturation) homega

/-- Paper: eq:res-global-bad (Equation C.9), one finite union contains
all 2H+1 signed gaps and the exact printed three-source failure event. -/
theorem paperGlobalBadCountLe (X u : ℝ) (S : Finset ℕ) (V : ℕ)
    (hP : 1 ≤ P X) (hlambda : 0 < lambda X)
    (hS : ∀ b ∈ paperSignedGaps (H X), ∀ n ∈ S,
      1 ≤ (n : ℤ) + b ∧ (n : ℤ) + b ≤ (V : ℤ))
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    ((S.filter fun n => ¬ paperGlobalGood X u n).card : ℝ) ≤
      (2 * H X + 1 : ℕ) * (V : ℝ) *
        (1 / (P X : ℝ) + (P X : ℝ) * (lambda X) ^ (-30 : ℝ) +
          z ^ (-(w X : ℝ)) *
            exp ((z - 1) * ∑ p ∈ V.primesLE.filter
              (fun p => p ∈ outsidePrimes X u), (p : ℝ)⁻¹ + momentError z)) := by
  let B : ℝ := (V : ℝ) *
    (1 / (P X : ℝ) + (P X : ℝ) * (lambda X) ^ (-30 : ℝ) +
      z ^ (-(w X : ℝ)) *
        exp ((z - 1) * ∑ p ∈ V.primesLE.filter
          (fun p => p ∈ outsidePrimes X u), (p : ℝ)⁻¹ + momentError z))
  have hsite (b : ℤ) (hb : b ∈ paperSignedGaps (H X)) :
      (∑ n ∈ S, if ¬ paperSourceGood X u (signedSource n b) then (1 : ℝ) else 0) ≤ B := by
    have hbnd := paperSourceBadPrefixCountLe X u S b V hP hlambda (hS b hb) hz1 hz2
    convert hbnd using 1 <;> simp only [B] <;> ring
  have hpoint (n : ℕ) :
      (if ¬ paperGlobalGood X u n then (1 : ℝ) else 0) ≤
        ∑ b ∈ paperSignedGaps (H X),
          if ¬ paperSourceGood X u (signedSource n b) then (1 : ℝ) else 0 := by
    by_cases hbad : ¬ paperGlobalGood X u n
    · rw [if_pos hbad]
      obtain ⟨b, hb, hsource⟩ := (paperGlobalBadIff X u n).mp hbad
      have hs := single_le_sum (s := paperSignedGaps (H X))
        (f := fun b : ℤ => if ¬ paperSourceGood X u (signedSource n b) then (1 : ℝ) else 0)
        (fun b hb => by positivity) hb
      simpa only [if_pos hsource] using hs
    · rw [if_neg hbad]
      positivity
  calc
    _ = ∑ n ∈ S, if ¬ paperGlobalGood X u n then (1 : ℝ) else 0 := by
      simp only [Finset.sum_boole]
    _ ≤ ∑ n ∈ S, ∑ b ∈ paperSignedGaps (H X),
        if ¬ paperSourceGood X u (signedSource n b) then (1 : ℝ) else 0 :=
      sum_le_sum (fun n hn => hpoint n)
    _ = ∑ b ∈ paperSignedGaps (H X), ∑ n ∈ S,
        if ¬ paperSourceGood X u (signedSource n b) then (1 : ℝ) else 0 := sum_comm
    _ ≤ ∑ _b ∈ paperSignedGaps (H X), B := sum_le_sum hsite
    _ = _ := by simp only [sum_const, nsmul_eq_mul, cardPaperSignedGaps, B]; ring

/-- Paper: eq:res-global-bad (Equation C.9), finite normalized arithmetic
mass on the actual real source, uniform in every inner u with H≤u. -/
theorem paperGlobalBadMassMomentLe {X u : ℝ} (hu : 0 < u)
    (hH : (H X : ℝ) ≤ u) (hP : 1 ≤ P X) (hlambda : 0 < lambda X)
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    paperGlobalBadMass X u ≤ 3 * (2 * H X + 1 : ℕ) *
      (1 / (P X : ℝ) + (P X : ℝ) * (lambda X) ^ (-30 : ℝ) +
        z ^ (-(w X : ℝ)) * exp ((z - 1) * outsidePrimeSum X u + momentError z)) := by
  have hS : ∀ b ∈ paperSignedGaps (H X), ∀ n ∈ LambertDigits.Arithmetic.Model.sample u,
      1 ≤ (n : ℤ) + b ∧ (n : ℤ) + b ≤ (⌊3 * u⌋₊ : ℤ) := by
    intro b hb n hn
    exact signedSourceDyadicPrefix hu.le hH ((memPaperSignedGaps _ _).mp hb) hn
  have hcount := paperGlobalBadCountLe X u (LambertDigits.Arithmetic.Model.sample u) ⌊3 * u⌋₊
    hP hlambda hS hz1 hz2
  let B : ℝ := 1 / (P X : ℝ) + (P X : ℝ) * (lambda X) ^ (-30 : ℝ) +
    z ^ (-(w X : ℝ)) * exp ((z - 1) * outsidePrimeSum X u + momentError z)
  have hz0 : 0 ≤ z := by linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  change ((paperGlobalBadSources X u).card : ℝ) ≤
    (2 * H X + 1 : ℕ) * (⌊3 * u⌋₊ : ℝ) * B at hcount
  have hfloor : (⌊3 * u⌋₊ : ℝ) ≤ 3 * u := Nat.floor_le (by positivity)
  calc
    paperGlobalBadMass X u ≤
        ((2 * H X + 1 : ℕ) * (⌊3 * u⌋₊ : ℝ) * B) / u :=
      div_le_div_of_nonneg_right hcount hu.le
    _ ≤ ((2 * H X + 1 : ℕ) * (3 * u) * B) / u :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg _)) hB) hu.le
    _ = _ := by dsimp [B]; field_simp <;> ring

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.paperSourceBadPrefixCountLe
#print axioms LambertDigits.Foundations.Analytic.paperGlobalBadCountLe
#print axioms LambertDigits.Foundations.Analytic.paperGlobalBadMassMomentLe
