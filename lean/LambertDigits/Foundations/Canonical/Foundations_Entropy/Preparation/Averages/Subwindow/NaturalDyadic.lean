import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.DyadicShift
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.BoundedCode

/-!
# Integer and natural-number dyadic samples

The arithmetic progression calculations use integer samples, whereas the digit
orbit measures use nonnegative time indices. Above a positive dyadic cutoff the
two are exactly the same finite law, with no asymptotic replacement.
-/

open Finset

namespace LambertDigits.Averages

/-- The full integer dyadic interval is the cast image of the paper's natural
dyadic set when the cutoff is nonnegative. -/
theorem progressionSet_one_eq_natImage {N : ℝ} (hN : 0 ≤ N) :
    progressionSet N 1 0 = (dyadicSet N).image (fun n : ℕ => (n : ℤ)) := by
  have hf : ((⌊N⌋₊ : ℕ) : ℤ) = ⌊N⌋ := Int.natCast_floor_eq_floor hN
  have hf2 : ((⌊2 * N⌋₊ : ℕ) : ℤ) = ⌊2 * N⌋ :=
    Int.natCast_floor_eq_floor (by positivity)
  rw [progressionSet_one_eq]
  ext n
  simp only [mem_Ico, mem_image, dyadicSet, mem_Ioc]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hn0 : 0 ≤ n := by omega
    refine ⟨n.toNat, ⟨?_, ?_⟩, Int.toNat_of_nonneg hn0⟩
    · omega
    · omega
  · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
    constructor <;> omega

/-- Casting a natural sample time to an integer preserves every dyadic atom law. -/
theorem progressionSample_one_law_nat {α : Type*} [DecidableEq α]
    {N : ℝ} (hN : 2 ≤ N) (X : ℕ → α) (v : α) :
    (progressionSample N 1 0 (by decide) (by simpa using hN)).law
      (fun n => X n.toNat) v = (dyadicSample N (by linarith)).law X v := by
  have hN0 : 0 ≤ N := by linarith
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := Nat.cast_injective
  rw [progressionSample, Sample.uniformOn_law_eq_sum, progressionSet_one_eq_natImage hN0,
    card_image_of_injective _ hinj, sum_image (fun _ _ _ _ h => hinj h)]
  simp only [Int.toNat_natCast, dyadicSample, Sample.ofWeights_law,
    sum_const, nsmul_eq_mul, mul_one, sum_boole]

/-- The full integer dyadic sample therefore gives precisely the theorem's word
frequencies at natural orbit times. -/
theorem progressionSample_one_wordCode_law {B : ℕ} (R : ℕ) (α N : ℝ)
    (hN : 2 ≤ N) (v : ℕ) :
    (progressionSample N 1 0 (by decide) (by simpa using hN)).law
      (fun n => wordCode B R ((B : ℝ) ^ n.toNat * α)) v = dyadicFreq B R α N v := by
  rw [progressionSample_one_law_nat hN (fun m => wordCode B R ((B : ℝ) ^ m * α)),
    dyadicSample_law_wordCode]

/-- Shifting a natural dyadic observable has the same law as shifting its integer
extension, since every sampled time is nonnegative. -/
theorem dyadicSample_law_shift_eq_int {α : Type*} [DecidableEq α]
    {N : ℝ} (hN : 2 ≤ N) (h : ℕ) (X : ℕ → α) (v : α) :
    (dyadicSample N (by linarith)).law (fun n => X (n + h)) v =
      (progressionSample N 1 0 (by decide) (by simpa using hN)).law
        (fun n => X (n + h).toNat) v := by
  rw [← progressionSample_one_law_nat hN]
  unfold Sample.law
  congr 1
  apply filter_congr
  intro n hn
  change n ∈ progressionSet N 1 0 at hn
  have hnreal := (mem_progressionSet_iff (by decide : 0 < 1) (0 : ℤ) n).mp hn
  have hn0 : (0 : ℤ) ≤ n := by
    have : (0 : ℝ) ≤ n := by linarith [hnreal.1]
    exact_mod_cast this
  simp only [Int.toNat_add hn0 (by positivity : (0 : ℤ) ≤ h), Int.toNat_natCast]

/-- Every finite natural-valued orbit law is stable under a fixed shift, with
the same explicit boundary error as the integer sample. -/
theorem abs_dyadicSample_law_shift_sub_le {α : Type*} [DecidableEq α]
    {N : ℝ} (hN : 2 ≤ N) (h : ℕ) (X : ℕ → α) (v : α) :
    |(dyadicSample N (by linarith)).law (fun n => X (n + h)) v -
      (dyadicSample N (by linarith)).law X v| ≤ 8 * (h : ℝ) / N := by
  rw [dyadicSample_law_shift_eq_int hN,
    ← progressionSample_one_law_nat hN X]
  exact abs_dyadic_law_shift_sub_le hN h (fun n => X n.toNat) v

end LambertDigits.Averages
