import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.ProgressionSample
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.FiniteMixture

/-! # Averaging the residue-class samples

Theorem averages uniformly over the residue classes modulo `L`. Their sizes
differ by at most one from `N/L`. The resulting mixture is compared here with
the uniform integer sample on `(N,2N]`, for arbitrary finite observables.
-/

open Finset

namespace LambertDigits.Averages

/-- The canonical finite residue index of an integer. -/
def intResidue {L : ℕ} (hL : 0 < L) (n : ℤ) : Fin L :=
  ⟨(n % (L : ℤ)).toNat, by
    have hlo := Int.emod_nonneg n (by exact_mod_cast hL.ne' : (L : ℤ) ≠ 0)
    have hhi := Int.emod_lt_of_pos n (by exact_mod_cast hL : (0 : ℤ) < L)
    omega⟩

/-- The integer value of the canonical finite residue index is the Euclidean remainder. -/
theorem intResidue_cast {L : ℕ} (hL : 0 < L) (n : ℤ) :
    ((intResidue hL n).val : ℤ) = n % (L : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg n (by exact_mod_cast hL.ne'))

/-- Congruence with a canonical finite index is equality of residue indices. -/
theorem modEq_fin_iff {L : ℕ} (hL : 0 < L) (n : ℤ) (s : Fin L) :
    n ≡ (s.val : ℤ) [ZMOD L] ↔ intResidue hL n = s := by
  have hs0 : (0 : ℤ) ≤ s.val := by positivity
  have hsL : (s.val : ℤ) < L := by exact_mod_cast s.isLt
  change n % (L : ℤ) = (s.val : ℤ) % L ↔ _
  rw [Int.emod_eq_of_lt hs0 hsL, ← intResidue_cast hL]
  constructor
  · intro h
    exact Fin.ext (Int.ofNat_inj.mp h)
  · intro h
    rw [h]

/-- A residue-class progression is exactly a residue filter of the full dyadic set. -/
theorem progressionSet_eq_filter {L : ℕ} (hL : 0 < L) (N : ℝ) (s : Fin L) :
    progressionSet N L s.val =
      (progressionSet N 1 0).filter (fun n => intResidue hL n = s) := by
  ext n
  rw [mem_filter, mem_progressionSet_iff hL, mem_progressionSet_iff (by decide)]
  simp only [modEq_fin_iff hL]
  have hmod : n ≡ (0 : ℤ) [ZMOD (1 : ℕ)] := by simp [Int.ModEq]
  tauto

/-- Summing the classes once each recovers the full dyadic integer sum.
-/
theorem sum_progressionSet_residues {A : Type*} [AddCommMonoid A] {L : ℕ}
    (hL : 0 < L) (N : ℝ) (F : ℤ → A) :
    ∑ s : Fin L, ∑ n ∈ progressionSet N L s.val, F n =
      ∑ n ∈ progressionSet N 1 0, F n := by
  classical
  simp only [progressionSet_eq_filter hL, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun n _ => by simp

/-- The class cardinalities add to the cardinality of the full dyadic interval. -/
theorem sum_card_progressionSet {L : ℕ} (hL : 0 < L) (N : ℝ) :
    (∑ s : Fin L, ((progressionSet N L s.val).card : ℝ)) =
      ((progressionSet N 1 0).card : ℝ) := by
  simpa only [sum_const, nsmul_eq_mul, mul_one] using
    sum_progressionSet_residues hL N (fun _ => (1 : ℝ))

/-- Uniformly choose a residue class and then a uniformly distributed integer in
that class, exactly as in the proof of Theorem.
-/
noncomputable def progressionMixture (N : ℝ) (L : ℕ) (hL : 0 < L)
    (hN : 2 * (L : ℝ) ≤ N) : Sample (Σ _s : Fin L, ℤ) :=
  (Sample.uniformOn univ ⟨⟨0, hL⟩, mem_univ _⟩).mixture
    (fun s => progressionSample N L s.val hL hN)

/-- The residue mixture law is the exact arithmetic average of the class laws. -/
theorem progressionMixture_law {α : Type*} [DecidableEq α] {N : ℝ} {L : ℕ}
    (hL : 0 < L) (hN : 2 * (L : ℝ) ≤ N) (X : ℤ → α) (a : α) :
    (progressionMixture N L hL hN).law (fun p => X p.2) a =
      ∑ s : Fin L, (1 / (L : ℝ)) * (progressionSample N L s.val hL hN).law X a := by
  rw [progressionMixture, Sample.mixture_law]
  simp only [Sample.uniformOn, card_univ, Fintype.card_fin]

/-- A uniform finite law is the normalized sum of its atom indicator. -/
theorem Sample.uniformOn_law_eq_sum {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (hs : s.Nonempty) (X : ι → α) (a : α) :
    (Sample.uniformOn s hs).law X a =
      (∑ i ∈ s, if X i = a then (1 : ℝ) else 0) / s.card := by
  simp only [Sample.law, Sample.uniformOn, sum_filter, sum_div, ite_div, zero_div]

/-- Weighting each class by its size recovers the full uniform dyadic law exactly. -/
theorem dyadic_law_eq_size_weighted_progressions {α : Type*} [DecidableEq α]
    {N : ℝ} {L : ℕ} (hL : 0 < L) (hN : 2 * (L : ℝ) ≤ N) (hN2 : 2 ≤ N)
    (X : ℤ → α) (a : α) :
    (progressionSample N 1 0 (by decide) (by simpa using hN2)).law X a =
      ∑ s : Fin L, (((progressionSet N L s.val).card : ℝ) /
        (progressionSet N 1 0).card) * (progressionSample N L s.val hL hN).law X a := by
  have hterm (s : Fin L) :
      (((progressionSet N L s.val).card : ℝ) / (progressionSet N 1 0).card) *
        (progressionSample N L s.val hL hN).law X a =
      (∑ n ∈ progressionSet N L s.val, if X n = a then (1 : ℝ) else 0) /
        (progressionSet N 1 0).card := by
    have hc : ((progressionSet N L s.val).card : ℝ) ≠ 0 := by
      exact_mod_cast (progressionSet_nonempty hL hN s.val).card_pos.ne'
    rw [progressionSample, Sample.uniformOn_law_eq_sum]
    field_simp
  simp_rw [hterm]
  rw [← sum_div, sum_progressionSet_residues hL]
  exact Sample.uniformOn_law_eq_sum _ _ X a

/-- Multiplying the class-size rounding error by `L` gives a bound independent of `s`. -/
theorem abs_mul_card_progressionSet_sub_le {N : ℝ} {L : ℕ}
    (hL : 0 < L) (hN : 2 * (L : ℝ) ≤ N) (s : ℤ) :
    |(L : ℝ) * (progressionSet N L s).card - N| ≤ L := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have he := abs_progression_length_sub_div_le_one N L s
  rw [← card_progressionSet_real hL hN s] at he
  have hid : (L : ℝ) * (progressionSet N L s).card - N =
      L * (((progressionSet N L s).card : ℝ) - N / L) := by
    field_simp
  rw [hid, abs_mul, abs_of_pos hLr]
  exact (mul_le_mul_of_nonneg_left he hLr.le).trans_eq (mul_one _)

/-- The two choices of class weights differ by at most the normalized rounding error. -/
theorem progression_class_weight_error {N : ℝ} {L : ℕ}
    (hL : 0 < L) (hN : 2 * (L : ℝ) ≤ N) (hN2 : 2 ≤ N) (s : Fin L) :
    |1 / (L : ℝ) - (progressionSet N L s.val).card /
        ((progressionSet N 1 0).card : ℝ)| ≤
      ((L : ℝ) + 1) / ((L : ℝ) * (progressionSet N 1 0).card) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hN1 : 2 * ((1 : ℕ) : ℝ) ≤ N := by simpa using hN2
  have hJ : (0 : ℝ) < (progressionSet N 1 0).card := by
    exact_mod_cast (progressionSet_nonempty (by decide : 0 < 1) hN1 0).card_pos
  have hfull := abs_mul_card_progressionSet_sub_le (by decide : 0 < 1) hN1 (0 : ℤ)
  simp only [Nat.cast_one, one_mul] at hfull
  have hclass := abs_mul_card_progressionSet_sub_le hL hN s.val
  have hnum : |((progressionSet N 1 0).card : ℝ) -
      L * (progressionSet N L s.val).card| ≤ L + 1 := by
    calc _ ≤ |((progressionSet N 1 0).card : ℝ) - N| +
        |N - L * (progressionSet N L s.val).card| := abs_sub_le _ _ _
      _ ≤ 1 + L := add_le_add hfull (by simpa only [abs_sub_comm] using hclass)
      _ = L + 1 := add_comm _ _
  have hid : 1 / (L : ℝ) - (progressionSet N L s.val).card /
      ((progressionSet N 1 0).card : ℝ) =
      (((progressionSet N 1 0).card : ℝ) - L * (progressionSet N L s.val).card) /
        ((L : ℝ) * (progressionSet N 1 0).card) := by field_simp
  rw [hid, abs_div, abs_of_pos (mul_pos hLr hJ)]
  exact div_le_div_of_nonneg_right hnum (mul_pos hLr hJ).le

/-- Every finite observable has asymptotically the same law under the uniformly
mixed residue classes and the uniform dyadic sample.
-/
theorem abs_progressionMixture_law_sub_le {α : Type*} [DecidableEq α]
    {N : ℝ} {L : ℕ} (hL : 0 < L) (hN : 2 * (L : ℝ) ≤ N) (hN2 : 2 ≤ N)
    (X : ℤ → α) (a : α) :
    |(progressionMixture N L hL hN).law (fun p => X p.2) a -
      (progressionSample N 1 0 (by decide) (by simpa using hN2)).law X a| ≤
      ((L : ℝ) + 1) / (progressionSet N 1 0).card := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  rw [progressionMixture_law, dyadic_law_eq_size_weighted_progressions hL hN hN2,
    ← sum_sub_distrib]
  calc _ ≤ ∑ s : Fin L, |(1 / (L : ℝ) - (progressionSet N L s.val).card /
      ((progressionSet N 1 0).card : ℝ)) *
        (progressionSample N L s.val hL hN).law X a| := by
          simp only [sub_mul]
          exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Fin L, ((L : ℝ) + 1) /
        ((L : ℝ) * (progressionSet N 1 0).card) := by
      apply sum_le_sum
      intro s _
      rw [abs_mul, abs_of_nonneg ((progressionSample N L s.val hL hN).law_nonneg X a)]
      exact (mul_le_mul_of_nonneg_left
        ((progressionSample N L s.val hL hN).law_le_one X a) (abs_nonneg _)).trans
          (by simpa only [mul_one] using progression_class_weight_error hL hN hN2 s)
    _ = ((L : ℝ) + 1) / (progressionSet N 1 0).card := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

end LambertDigits.Averages
