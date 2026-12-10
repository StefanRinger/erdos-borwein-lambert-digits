import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.ProgressionCounts
import Mathlib.Algebra.Order.Floor.Ring

/-! # The paper's progression sample

The set `I_{N,s}` in Lemma is exactly the affine image of an integer interval.
The explicit endpoints and cardinality bounds connect the finite CRT model to the
real cutoffs used in the paper, with the dependence on `L` visible in `1/J` only.
-/

open Finset

namespace LambertDigits.Averages

/-- First progression index with `N < L*k+s`.
-/
noncomputable def progressionStart (N : ℝ) (L : ℕ) (s : ℤ) : ℤ :=
  ⌊(N - s) / L⌋ + 1

/-- Exclusive upper progression index with `L*k+s ≤ 2N`.
-/
noncomputable def progressionStop (N : ℝ) (L : ℕ) (s : ℤ) : ℤ :=
  ⌊(2 * N - s) / L⌋ + 1

/-- The consecutive indices parametrizing the paper's progression.
-/
noncomputable def progressionIndices (N : ℝ) (L : ℕ) (s : ℤ) : Finset ℤ :=
  Ico (progressionStart N L s) (progressionStop N L s)

/-- The paper's finite set `I_{N,s}`, parametrized by consecutive indices. -/
noncomputable def progressionSet (N : ℝ) (L : ℕ) (s : ℤ) : Finset ℤ :=
  (progressionIndices N L s).image fun k => (L : ℤ) * k + s

/-- Affine parametrization by a positive modulus is injective.
-/
theorem progression_affine_injective {L : ℕ} (hL : 0 < L) (s : ℤ) :
    Function.Injective (fun k : ℤ => (L : ℤ) * k + s) := by
  intro a b h
  exact mul_left_cancel₀ (by exact_mod_cast hL.ne') (add_right_cancel h)

/-- Membership of a progression index is exactly the two real-cutoff inequalities. -/
theorem mem_progressionIndices_iff {N : ℝ} {L : ℕ} (hL : 0 < L) (s k : ℤ) :
    k ∈ progressionIndices N L s ↔ N < (L : ℝ) * k + s ∧ (L : ℝ) * k + s ≤ 2 * N := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  simp only [progressionIndices, mem_Ico, progressionStart, progressionStop]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hlo' : (N - s) / L < (k : ℝ) := Int.floor_lt.mp (by omega)
    have hhi' : (k : ℝ) ≤ (2 * N - s) / L := Int.le_floor.mp (by omega)
    have h₁ := (div_lt_iff₀ hLr).mp hlo'
    have h₂ := (le_div_iff₀ hLr).mp hhi'
    constructor <;> nlinarith
  · rintro ⟨hlo, hhi⟩
    have hlo' : ⌊(N - s) / L⌋ < k :=
      Int.floor_lt.mpr ((div_lt_iff₀ hLr).mpr (by nlinarith))
    have hhi' : k ≤ ⌊(2 * N - s) / L⌋ :=
      Int.le_floor.mpr ((le_div_iff₀ hLr).mpr (by nlinarith))
    constructor <;> omega

/-- The parametrized set is exactly `N<n≤2N` with `n≡s (mod L)`, as in Lemma.
-/
theorem mem_progressionSet_iff {N : ℝ} {L : ℕ} (hL : 0 < L) (s n : ℤ) :
    n ∈ progressionSet N L s ↔ N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ n ≡ s [ZMOD L] := by
  constructor
  · rintro hn
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
    have hbounds := (mem_progressionIndices_iff hL s k).mp hk
    refine ⟨by exact_mod_cast hbounds.1, by exact_mod_cast hbounds.2, ?_⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨-k, by ring⟩
  · rintro ⟨hlo, hhi, hmod⟩
    obtain ⟨k, hk⟩ := hmod.symm.dvd
    have heq : (L : ℤ) * k + s = n := by linarith
    refine mem_image.mpr ⟨k, (mem_progressionIndices_iff hL s k).mpr ?_, heq⟩
    rw [← heq] at hlo hhi
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- The progression-index length differs from `N/L` by at most one.
-/
theorem abs_progression_length_sub_div_le_one (N : ℝ) (L : ℕ) (s : ℤ) :
    |((progressionStop N L s : ℤ) : ℝ) - progressionStart N L s - N / L| ≤ 1 := by
  have h₁ := Int.floor_le ((N - s) / L)
  have h₂ := Int.lt_floor_add_one ((N - s) / L)
  have h₃ := Int.floor_le ((2 * N - s) / L)
  have h₄ := Int.lt_floor_add_one ((2 * N - s) / L)
  have hdiff : (2 * N - s) / L - (N - s) / L = N / L := by ring
  simp only [progressionStart, progressionStop, Int.cast_add, Int.cast_one]
  rw [abs_le]
  constructor <;> linarith

/-- Explicit lower and upper progression-index lengths, uniformly in the residue. -/
theorem progression_length_bounds {N : ℝ} {L : ℕ} (hL : 0 < L)
    (hN : 2 * (L : ℝ) ≤ N) (s : ℤ) :
    N / (2 * L) ≤ (progressionStop N L s : ℝ) - progressionStart N L s ∧
      (progressionStop N L s : ℝ) - progressionStart N L s ≤ 2 * N / L := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hratio : (2 : ℝ) ≤ N / L := (le_div_iff₀ hLr).mpr hN
  have he := abs_le.mp (abs_progression_length_sub_div_le_one N L s)
  have hhalf : N / (2 * L) = (N / L) / 2 := by ring
  have hdouble : 2 * N / L = 2 * (N / L) := by ring
  rw [hhalf, hdouble]
  constructor <;> linarith [he.1, he.2]

/-- Under `N≥2L`, the progression-index interval is nonempty.
-/
theorem progressionStart_lt_stop {N : ℝ} {L : ℕ} (hL : 0 < L)
    (hN : 2 * (L : ℝ) ≤ N) (s : ℤ) :
    progressionStart N L s < progressionStop N L s := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hNpos : 0 < N := by linarith
  have hlo := (progression_length_bounds hL hN s).1
  have hp : (0 : ℝ) < N / (2 * L) := by positivity
  exact_mod_cast (sub_pos.mp (hp.trans_le hlo))

/-- The parametrized progression is nonempty under the paper's lower cutoff. -/
theorem progressionSet_nonempty {N : ℝ} {L : ℕ} (hL : 0 < L)
    (hN : 2 * (L : ℝ) ≤ N) (s : ℤ) : (progressionSet N L s).Nonempty := by
  apply Nonempty.image
  exact nonempty_Ico.mpr (progressionStart_lt_stop hL hN s)

/-- The real cardinality of the progression equals the difference of its index endpoints. -/
theorem card_progressionSet_real {N : ℝ} {L : ℕ} (hL : 0 < L)
    (hN : 2 * (L : ℝ) ≤ N) (s : ℤ) :
    ((progressionSet N L s).card : ℝ) =
      (progressionStop N L s : ℝ) - progressionStart N L s := by
  rw [progressionSet, card_image_of_injective _ (progression_affine_injective hL s)]
  exact card_Ico_real _ _ (progressionStart_lt_stop hL hN s).le

/-- The exact cardinality bounds `N/(2L) ≤ J_s ≤ 2N/L` in Lemma.
-/
theorem card_progressionSet_bounds {N : ℝ} {L : ℕ} (hL : 0 < L)
    (hN : 2 * (L : ℝ) ≤ N) (s : ℤ) :
    N / (2 * L) ≤ ((progressionSet N L s).card : ℝ) ∧
      ((progressionSet N L s).card : ℝ) ≤ 2 * N / L := by
  rw [card_progressionSet_real hL hN s]
  exact progression_length_bounds hL hN s

/-- Uniform law on the exact progression `I_{N,s}` from Lemma.
-/
noncomputable def progressionSample (N : ℝ) (L : ℕ) (s : ℤ) (hL : 0 < L)
    (hN : 2 * (L : ℝ) ≤ N) : Sample ℤ :=
  Sample.uniformOn (progressionSet N L s) (progressionSet_nonempty hL hN s)

/-- Expectations on `I_{N,s}` are exactly expectations on the consecutive index interval. -/
theorem progressionSample_mean_eq {N : ℝ} {L : ℕ} (hL : 0 < L)
    (hN : 2 * (L : ℝ) ≤ N) (s : ℤ) (F : ℤ → ℝ) :
    (progressionSample N L s hL hN).mean F =
      (intervalSample (progressionStart N L s) (progressionStop N L s)
        (progressionStart_lt_stop hL hN s)).mean (fun k => F ((L : ℤ) * k + s)) := by
  simp only [Sample.mean, progressionSample, intervalSample, Sample.uniformOn, progressionSet]
  rw [card_image_of_injective _ (progression_affine_injective hL s)]
  rw [sum_image (fun a _ b _ h => progression_affine_injective hL s h)]
  rfl

/-- Complex expectations on the paper's progression agree with the affine index model. -/
theorem progressionSample_complexMean_eq {N : ℝ} {L : ℕ} (hL : 0 < L)
    (hN : 2 * (L : ℝ) ≤ N) (s : ℤ) (F : ℤ → ℂ) :
    (progressionSample N L s hL hN).complexMean F =
      (intervalSample (progressionStart N L s) (progressionStop N L s)
        (progressionStart_lt_stop hL hN s)).complexMean (fun k => F ((L : ℤ) * k + s)) := by
  simp only [Sample.complexMean, progressionSample, intervalSample, Sample.uniformOn,
    progressionSet]
  rw [card_image_of_injective _ (progression_affine_injective hL s)]
  rw [sum_image (fun a _ b _ h => progression_affine_injective hL s h)]
  rfl

/-- Variance is preserved by the exact affine parametrization.
-/
theorem progressionSample_variance_eq {N : ℝ} {L : ℕ} (hL : 0 < L)
    (hN : 2 * (L : ℝ) ≤ N) (s : ℤ) (F : ℤ → ℝ) :
    (progressionSample N L s hL hN).variance F =
      (intervalSample (progressionStart N L s) (progressionStop N L s)
        (progressionStart_lt_stop hL hN s)).variance (fun k => F ((L : ℤ) * k + s)) := by
  simp only [Sample.variance, progressionSample_mean_eq]

/-- An atom's law is the expectation of its indicator (finite sample framework). -/
theorem Sample.law_eq_mean_ite {ι α : Type*} [DecidableEq α] (S : Sample ι)
    (X : ι → α) (v : α) : S.law X v = S.mean (fun i => if X i = v then 1 else 0) := by
  simp only [Sample.law, Sample.mean, sum_filter, mul_ite, mul_one, mul_zero]

/-- Laws on the progression are exactly the laws on the affine index model. -/
theorem progressionSample_law_eq {N : ℝ} {L : ℕ} (hL : 0 < L)
    (hN : 2 * (L : ℝ) ≤ N) (s : ℤ) {α : Type*} [DecidableEq α] (X : ℤ → α) (v : α) :
    (progressionSample N L s hL hN).law X v =
      (intervalSample (progressionStart N L s) (progressionStop N L s)
        (progressionStart_lt_stop hL hN s)).law (fun k => X ((L : ℤ) * k + s)) v := by
  simp only [Sample.law_eq_mean_ite, progressionSample_mean_eq]

/-- Word and vector entropies are preserved by the exact progression parametrization. -/
theorem progressionSample_H_eq {N : ℝ} {L : ℕ} (hL : 0 < L)
    (hN : 2 * (L : ℝ) ≤ N) (s : ℤ) {α : Type*} [DecidableEq α] (X : ℤ → α) :
    (progressionSample N L s hL hN).H X =
      (intervalSample (progressionStart N L s) (progressionStop N L s)
        (progressionStart_lt_stop hL hN s)).H (fun k => X ((L : ℤ) * k + s)) := by
  have himage : (progressionSample N L s hL hN).s.image X =
      (intervalSample (progressionStart N L s) (progressionStop N L s)
        (progressionStart_lt_stop hL hN s)).s.image (fun k => X ((L : ℤ) * k + s)) := by
    simp only [progressionSample, intervalSample, Sample.uniformOn, progressionSet,
      progressionIndices, image_image, Function.comp_def]
  simp only [Sample.H, himage, progressionSample_law_eq]

end LambertDigits.Averages
