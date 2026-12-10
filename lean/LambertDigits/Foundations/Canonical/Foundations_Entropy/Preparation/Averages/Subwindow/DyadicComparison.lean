import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.CeilingBlocks

/-! # Dyadic laws under integer division

The quotient map `n ↦ ceil(n/d)` changes the dyadic empirical law by a boundary
error `O(d/N)`. These estimates concern arbitrary observables, so they apply to
every fixed word alphabet in the proof of Theorem.
-/

open Finset

namespace LambertDigits.Averages

/-- Modulus one gives the full integer interval `(N,2N]`. -/
theorem progressionSet_one_eq (N : ℝ) :
    progressionSet N 1 0 = Ico (⌊N⌋ + 1) (⌊2 * N⌋ + 1) := by
  simp [progressionSet, progressionIndices, progressionStart, progressionStop]

/-- The full integer dyadic interval is nonempty once `N≥2`. -/
theorem dyadicIntEndpoints_lt {N : ℝ} (hN : 2 ≤ N) :
    ⌊N⌋ + 1 < ⌊2 * N⌋ + 1 := by
  simpa only [progressionStart, progressionStop, Nat.cast_one, Int.cast_zero,
    sub_zero, div_one] using
    progressionStart_lt_stop (by decide : 0 < 1) (by simpa using hN) (0 : ℤ)

/-- The modulus-one progression law is exactly the full interval law. -/
theorem progressionSample_one_law_eq {α : Type*} [DecidableEq α]
    {N : ℝ} (hN : 2 ≤ N) (X : ℤ → α) (v : α) :
    (progressionSample N 1 0 (by decide) (by simpa using hN)).law X v =
      (intervalSample (⌊N⌋ + 1) (⌊2 * N⌋ + 1) (dyadicIntEndpoints_lt hN)).law X v := by
  simp only [progressionSample, intervalSample, Sample.law_uniformOn, progressionSet_one_eq]

/-- The full dyadic interval has real cardinality at least `N/2`. -/
theorem dyadicInt_length_lower {N : ℝ} (hN : 2 ≤ N) :
    N / 2 ≤ ((⌊2 * N⌋ + 1 : ℤ) : ℝ) - (⌊N⌋ + 1 : ℤ) := by
  have h := (card_progressionSet_bounds (by decide : 0 < 1)
    (by simpa using hN) (0 : ℤ)).1
  rw [progressionSet_one_eq, card_Ico_real _ _ (dyadicIntEndpoints_lt hN).le] at h
  simpa only [Nat.cast_one, mul_one] using h

/-- Rounding to a complete `d`-block moves an endpoint left by less than `d`. -/
theorem floor_mul_div_bounds {d : ℕ} (hd : 0 < d) (x : ℝ) :
    (d : ℤ) * ⌊x / d⌋ ≤ ⌊x⌋ ∧ ⌊x⌋ - (d : ℤ) * ⌊x / d⌋ < d := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo := (le_div_iff₀ hdr).mp (Int.floor_le (x / d))
  have hhi := (div_lt_iff₀ hdr).mp (Int.lt_floor_add_one (x / d))
  constructor
  · apply Int.le_floor.mpr
    push_cast
    nlinarith
  · have hR : (⌊x⌋ : ℝ) - (d : ℝ) * ⌊x / d⌋ < d := by
      nlinarith [Int.floor_le x]
    exact_mod_cast hR

/-- The uniformly mixed residue law differs from the full dyadic law by `O(L/N)`.
The bound is uniform in the finite observable.
-/
theorem abs_progressionMixture_law_sub_le_div {α : Type*} [DecidableEq α]
    {N : ℝ} {L : ℕ} (hL : 0 < L) (hN : 2 * (L : ℝ) ≤ N) (hN2 : 2 ≤ N)
    (X : ℤ → α) (a : α) :
    |(progressionMixture N L hL hN).law (fun p => X p.2) a -
      (progressionSample N 1 0 (by decide) (by simpa using hN2)).law X a| ≤
        2 * ((L : ℝ) + 1) / N := by
  have hNpos : 0 < N := by linarith
  have hJ := (card_progressionSet_bounds (by decide : 0 < 1)
    (by simpa using hN2) (0 : ℤ)).1
  simp only [Nat.cast_one, mul_one] at hJ
  calc _ ≤ ((L : ℝ) + 1) / (progressionSet N 1 0).card :=
      abs_progressionMixture_law_sub_le hL hN hN2 X a
    _ ≤ ((L : ℝ) + 1) / (N / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hJ
    _ = _ := by ring

/-- The ceiling pushforward of the full dyadic law is within `8d/N` of the
dyadic law at scale `N/d`.
-/
theorem abs_dyadic_law_ceil_sub_le {α : Type*} [DecidableEq α]
    {N : ℝ} {d : ℕ} (hd : 0 < d) (hN : 2 ≤ N) (hNd : 2 ≤ N / d)
    (X : ℤ → α) (v : α) :
    |(progressionSample N 1 0 (by decide) (by simpa using hN)).law
        (fun n => X ⌈(n : ℝ) / d⌉) v -
      (progressionSample (N / d) 1 0 (by decide) (by simpa using hNd)).law X v| ≤
        8 * (d : ℝ) / N := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hNpos : 0 < N := by linarith
  have hfloor := floor_mul_div_bounds hd N
  have hfloor2 := floor_mul_div_bounds hd (2 * N)
  have hab : ⌊N / d⌋ < ⌊2 * N / d⌋ := by
    have h := dyadicIntEndpoints_lt hNd
    rw [show 2 * (N / d) = 2 * N / d by ring] at h
    omega
  have hcomp := abs_intervalSample_law_sub_le (⌊N⌋ + 1) (⌊2 * N⌋ + 1)
    ((d : ℤ) * ⌊N / d⌋ + 1) ((d : ℤ) * ⌊2 * N / d⌋ + 1)
    (dyadicIntEndpoints_lt hN) (ceilBlock_interval_lt hd hab)
    (by omega) (by omega) (fun n => X ⌈(n : ℝ) / d⌉) v
  rw [intervalSample_law_ceilBlocks hd _ _ hab,
    ← progressionSample_one_law_eq hN] at hcomp
  have heq : (intervalSample (⌊N / d⌋ + 1) (⌊2 * N / d⌋ + 1) (by omega)).law X v =
      (progressionSample (N / d) 1 0 (by decide) (by simpa using hNd)).law X v := by
    rw [progressionSample_one_law_eq hNd]
    simp only [intervalSample, Sample.law_uniformOn, show 2 * (N / d) = 2 * N / d by ring]
  rw [heq] at hcomp
  have hE : (((⌊2 * N⌋ + 1 : ℤ) : ℝ) - ((d : ℤ) * ⌊2 * N / d⌋ + 1 : ℤ)) +
      (((⌊N⌋ + 1 : ℤ) : ℝ) - ((d : ℤ) * ⌊N / d⌋ + 1 : ℤ)) ≤ 2 * d := by
    have h₁ : ((⌊N⌋ - (d : ℤ) * ⌊N / d⌋ : ℤ) : ℝ) < d := by
      exact_mod_cast hfloor.2
    have h₂ : ((⌊2 * N⌋ - (d : ℤ) * ⌊2 * N / d⌋ : ℤ) : ℝ) < d := by
      exact_mod_cast hfloor2.2
    push_cast at h₁ h₂ ⊢
    linarith
  have hgap := dyadicInt_length_lower hN
  have hgap0 : 0 < ((⌊2 * N⌋ + 1 : ℤ) : ℝ) - (⌊N⌋ + 1 : ℤ) :=
    lt_of_lt_of_le (by positivity) hgap
  calc _ ≤ _ := hcomp
    _ ≤ (4 * d) / (((⌊2 * N⌋ + 1 : ℤ) : ℝ) - (⌊N⌋ + 1 : ℤ)) :=
      div_le_div_of_nonneg_right (by nlinarith) hgap0.le
    _ ≤ (4 * d) / (N / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hgap
    _ = _ := by ring

end LambertDigits.Averages
