import LambertDigits.MultiValue.Model.Parameters
import LambertDigits.MultiValue.Model.Growth
import LambertDigits.Foundations.Analytic.RealCommonTail

/-!
# The literal common tail bound for several active values

The positive majorant preserves the active mass and all geometric scales.
Only the prefix-moment adapter is repeated; the real-source tail inequality
and its scale absorption are used unchanged.
-/

noncomputable section
open Finset Filter Real LambertDigits.Foundations.Analytic LambertDigits.Normality.Divergence LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology BigOperators

namespace LambertDigits.Rates.Effective

set_option backward.isDefEq.respectTransparency false

/-- `lem:tail`, the real residue mixture has the
unchanged fractional moment bound for the actual multi-value coefficients.
-/
theorem multiValue_real_residue_integer_moment_bound
    {r : ℕ} {a : Fin r → ℕ} (d : LambertDigits.MultiValue.Model.MultiValueData a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
      (hN : 2 * (Q : ℝ) ≤ N) {e : ℕ}, 0 < e →
      integerLocalShiftMomentBound
        (Pisot.entropySampleInBits (realResidueMixtureSample N Q hQ hN))
        (fun k => (u k : ℝ)) (fun ω => ceilIndex e ω.2) d.tailExponent
        (C * (e : ℝ) * Real.exp (d.activeMass (4 * N) / 2)) N := by
  obtain ⟨C, hC, hprefix⟩ := LambertDigits.MultiValue.Model.activeMeanBound_of_representation d hu
  refine ⟨8 * C, by positivity, ?_⟩
  intro N Q hQ hN e he
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h4N : 1 ≤ 4 * N := by linarith
  have hp := hprefix (4 * N) h4N
  have hh := realResidueIntegerMomentOfPrefix hQ hN he
    (fun k => (u k : ℝ)) d.tailExponent_pos
    (M := C * Real.exp (d.activeMass (4 * N) / 2))
    (by convert hp using 1 <;> ring)
  convert hh using 1 <;> ring

/-- `lem:tail`, the common absolute-tail event
has probability at most `1 / nu`, at every sufficiently large real scale.
-/
theorem multiValue_real_common_tail_probability
    {r B : ℕ} {a : Fin r → ℕ} (d : LambertDigits.MultiValue.Model.MultiValueData a)
    (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    ∀ᶠ Y : ℝ in atTop,
      realAverageAPBadProbability (d.activeSampleSize Y)
        (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y))
        (fun _ n => realCommonAbsoluteTailEvent (fun k => (g k : ℝ)) B
          (d.activeDilation Y) ⌊d.activeScale Y ^ (2 : ℕ)⌋₊
          ⌈4 * d.activeScale Y / (d.tailExponent * log (B : ℝ))⌉₊ n) ≤
        1 / d.activeNu Y := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  obtain ⟨C, hC, hmoment⟩ := multiValue_real_residue_integer_moment_bound d hg
  obtain ⟨T, hT, e, hgrowth⟩ :=
    LambertDigits.MultiValue.Model.polynomialGrowth (show LambertDigits.MultiValue.Model.IsMultiValue a g from ⟨d, hg⟩)
  have hgrowth' : ∃ T : ℝ, 0 ≤ T ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |(g n : ℝ)| ≤ T * ((n : ℝ) + 1) ^ e := by
    refine ⟨T, hT.le, e, ?_⟩
    intro n hn
    exact (hgrowth n hn).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) e) hT.le)
  obtain ⟨K, hK, error, herror0, herror, hfinite⟩ :=
    realCommonAbsoluteTailProbabilityBound (fun k => (g k : ℝ))
      hB1 d.tailExponent_pos d.tailExponent_le_one hgrowth'
  filter_upwards [realActiveSampleAdmissible d.majorantModel,
    realActiveTailTruncationAdmissible d.majorantModel hB d.tailExponent_pos,
    realActiveTailScaleRate d.majorantModel hB d.tailExponent_pos
      (mul_nonneg hK.le hC.le) error herror] with Y hN hcut hrate
  have hq := LambertDigits.Foundations.Entropy.framework_modulus_pos (d.activeDilation Y)
  exact (hfinite hq hN (d.activeDilation Y) ⌊d.activeScale Y ^ (2 : ℕ)⌋₊
    ⌈4 * d.activeScale Y / (d.tailExponent * log (B : ℝ))⌉₊
    C (exp (d.activeMass (4 * d.activeSampleSize Y) / 2))
    hC.le (exp_pos _).le hcut (fun e he => hmoment hq hN he)).trans hrate

/-- `lem:tail`, the complete multi-value tail
conclusion, including the same common exceptional event and every signed tail.
-/
theorem multiValue_real_common_tail
    {r B : ℕ} {a : Fin r → ℕ} (d : LambertDigits.MultiValue.Model.MultiValueData a)
    (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    ∀ᶠ Y : ℝ in atTop,
      let D := d.activeDilation Y
      let ell := ⌊d.activeScale Y ^ (2 : ℕ)⌋₊
      let H := ⌈4 * d.activeScale Y / (d.tailExponent * log (B : ℝ))⌉₊
      let E := realCommonAbsoluteTailEvent (fun k => (g k : ℝ)) B D ell H
      realAverageAPBadProbability (d.activeSampleSize Y)
        (LambertDigits.Foundations.Entropy.frameworkModulus D) (fun _ n => E n) ≤ 1 / d.activeNu Y ∧
      ∀ n : ℕ, ¬ E n → ∀ e ∈ Ioc (D / 2) D,
        |signedSeriesFarTail g B (ceilIndex e n) (ell + H)| <
          1 / (B : ℝ) ^ ell := by
  obtain ⟨C, hC, hpoint⟩ := LambertDigits.MultiValue.Model.activeMomentPointwiseBound d hg
  filter_upwards [multiValue_real_common_tail_probability d hB hg] with Y hprob
  refine ⟨hprob, ?_⟩
  intro n hn e he
  apply realSignedTailGoodOfMoment hB d.tailExponent_pos d.tailExponent_le_one hpoint
  exact lt_of_not_ge (fun h => hn ⟨e, he, by simpa only [Nat.cast_add] using h⟩)

#print axioms multiValue_real_residue_integer_moment_bound
#print axioms multiValue_real_common_tail_probability
#print axioms multiValue_real_common_tail

end LambertDigits.Rates.Effective
