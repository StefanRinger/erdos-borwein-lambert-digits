import LambertDigits.Rates.MeanWords
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.SignedAPSeriesNormality

/-! Exact identification of the genuine digit names and ordinary orbit codes. -/
noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Averages
open scoped Classical
namespace LambertDigits.Rates

theorem name_eq_iff_orbitWord_eq {B : ℕ} (hB : 0 < B) (r : ℕ) (x : ℝ) (m n : ℕ) :
    name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r m = name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r n ↔
      LambertDigits.Digits.Foundation.EntropyTransfer.orbitWord hB r x m = LambertDigits.Digits.Foundation.EntropyTransfer.orbitWord hB r x n := by
  have he : name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r m = name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r n ↔
      LambertDigits.Digits.Foundation.EntropyTransfer.wordAt (LambertDigits.Digits.Foundation.EntropyTransfer.canonicalDigits hB x) m r =
        LambertDigits.Digits.Foundation.EntropyTransfer.wordAt (LambertDigits.Digits.Foundation.EntropyTransfer.canonicalDigits hB x) n r := by
    constructor
    · intro h
      funext j
      apply Fin.ext
      exact congrFun h j
    · intro h
      funext j
      exact congrArg Fin.val (congrFun h j)
  rw [he, LambertDigits.Digits.Foundation.EntropyTransfer.wordAt_canonical_shift hB r m,
    LambertDigits.Digits.Foundation.EntropyTransfer.wordAt_canonical_shift hB r n,
    LambertDigits.Digits.Foundation.EntropyTransfer.wordAt_canonical_eq_iff hB, Fin.ext_iff]
  rfl

theorem sample_names_entropy_eq_orbit {ι : Type*} (S : LambertDigits.Averages.Sample ι)
    {B : ℕ} (hB : 0 < B) (r : ℕ) (x : ℝ) (T : ι → ℕ) :
    S.H (fun i => name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r (T i)) =
      S.H (fun i => LambertDigits.Digits.Foundation.EntropyTransfer.orbitWord hB r x (T i)) := by
  apply le_antisymm
  · exact S.H_le_of_determined _ _ (fun i _ j _ he => (name_eq_iff_orbitWord_eq hB r x (T j) (T i)).mpr he)
  · exact S.H_le_of_determined _ _ (fun i _ j _ he => (name_eq_iff_orbitWord_eq hB r x (T j) (T i)).mp he)

theorem empirical_names_entropy_eq_orbit {B : ℕ} (hB : 0 < B) (r : ℕ) (x : ℝ)
    {Y : ℝ} (hY : 1 ≤ Y) :
    empiricalNamesEntropy (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r Y =
      (LambertDigits.Averages.dyadicSample Y hY).H (LambertDigits.Digits.Foundation.EntropyTransfer.orbitWord hB r x) := by
  rw [empirical_names_entropy_eq_dyadic_sample _ _ _ hY]
  exact sample_names_entropy_eq_orbit _ hB r x id

theorem dyadicSample_nat_law {α : Type*} [DecidableEq α] (X : ℕ → α)
    {N : ℕ} (hN : 0 < N) (v : α) :
    (LambertDigits.Averages.dyadicSample (N : ℝ) (by exact_mod_cast hN)).law X v =
      LambertDigits.Digits.Foundation.EntropyTransfer.dyadicLaw X N v := by
  rw [LambertDigits.Averages.dyadicSample, LambertDigits.Averages.Sample.ofWeights_law]
  simp only [LambertDigits.Averages.dyadicSet, Nat.floor_natCast,
    ← Nat.cast_mul, Nat.floor_natCast, sum_const, nsmul_eq_mul, mul_one,
    LambertDigits.Digits.Foundation.EntropyTransfer.dyadicLaw, Nat.card_Ioc]
  have he : 2 * N - N = N := by omega
  rw [show (2 : ℝ) * N = ((2 * N : ℕ) : ℝ) by norm_cast, Nat.floor_natCast, he]

theorem dyadicSample_nat_entropy {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) {N : ℕ} (hN : 0 < N) :
    (LambertDigits.Averages.dyadicSample (N : ℝ) (by exact_mod_cast hN)).H X =
      LambertDigits.Digits.Foundation.EntropyTransfer.dyadicEntropy X N / log 2 := by
  rw [LambertDigits.Averages.Sample.H_eq_finiteEntropy, entropy_bit_eq_nat_div_log_two]
  congr 1
  congr 1
  funext v
  exact dyadicSample_nat_law X hN v

end LambertDigits.Rates

#print axioms LambertDigits.Rates.sample_names_entropy_eq_orbit
#print axioms LambertDigits.Rates.dyadicSample_nat_entropy
