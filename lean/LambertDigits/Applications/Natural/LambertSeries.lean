import LambertDigits.Applications.Classical.QLogDefinitions
import LambertDigits.Applications.Natural.LambertCoefficients

/-!
Paper: cor:qlog-dichotomy (Corollary 9.2).

# The actual plus Lambert series in all integer bases

The coefficients are connected to the actual series through
absolute convergence and the injection `n ↦ 2*n`. The negative branch
preserves the signs and initial term at one. The original alternating
q-logarithm normalization is connected separately in the normalization module.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Applications.Classical

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private theorem qLog_base_square_ge_two {B : ℕ} (hB : 2 ≤ B) : 2 ≤ B ^ 2 := by
  nlinarith

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private theorem qLog_square_pow (B n : ℕ) :
    ((B ^ 2 : ℕ) : ℝ) ^ n = ((B : ℝ) ^ n) ^ 2 := by
  rw [Nat.cast_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Paper: cor:qlog-dichotomy (Corollary 9.2). The original binary plus value is preserved exactly. -/
theorem plusLambertValueAt_two : plusLambertValueAt 2 = LambertDigits.Binary.plusLambertValue := rfl

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
theorem plusLambertValueAt_term_identity {B : ℕ} (hB : 2 ≤ B) (n : ℕ+) :
    1 / ((B : ℝ) ^ (n : ℕ) + 1) =
      1 / ((B : ℝ) ^ (n : ℕ) - 1) -
        2 * (1 / (((B ^ 2 : ℕ) : ℝ) ^ (n : ℕ) - 1)) := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hx : (1 : ℝ) < (B : ℝ) ^ (n : ℕ) :=
    one_lt_pow₀ hb (Nat.ne_of_gt n.pos)
  have hminus : (B : ℝ) ^ (n : ℕ) - 1 ≠ 0 := by linarith
  have hplus : (B : ℝ) ^ (n : ℕ) + 1 ≠ 0 := by positivity
  have hsquare : ((B : ℝ) ^ (n : ℕ)) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [qLog_square_pow]
  field_simp
  <;> ring

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
theorem summable_plusLambertValueAt_pos_terms {B : ℕ} (hB : 2 ≤ B) :
    Summable (fun n : ℕ+ => 1 / ((B : ℝ) ^ (n : ℕ) + 1)) := by
  have hs := LambertDigits.Digits.Foundation.BinaryObstruction.summable_erdosBorwein_terms hB
  have hs₂ := LambertDigits.Digits.Foundation.BinaryObstruction.summable_erdosBorwein_terms
    (qLog_base_square_ge_two hB)
  exact (hs.sub (hs₂.mul_left 2)).congr
    (fun n => (plusLambertValueAt_term_identity hB n).symm)

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
theorem plusLambertValueAt_nat_eq_difference {B : ℕ} (hB : 2 ≤ B) :
    plusLambertValueAt (B : ℝ) = LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B -
      2 * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2) := by
  have hs := LambertDigits.Digits.Foundation.BinaryObstruction.summable_erdosBorwein_terms hB
  have hs₂ := LambertDigits.Digits.Foundation.BinaryObstruction.summable_erdosBorwein_terms
    (qLog_base_square_ge_two hB)
  unfold plusLambertValueAt LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein
  simp_rw [plusLambertValueAt_term_identity hB]
  simpa only [tsum_mul_left] using hs.tsum_sub (hs₂.mul_left 2)

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private def qLogEvenPart (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 2 ∣ n then f n else 0

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private theorem hasSum_qLogEvenPart_of_double {f : ℕ → ℝ} {s : ℝ}
    (hs : HasSum (fun n => f (2 * n)) s) : HasSum (qLogEvenPart f) s := by
  have hi : Function.Injective (fun n : ℕ => 2 * n) := by
    intro m n h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have hz : ∀ n ∉ Set.range (fun k : ℕ => 2 * k), qLogEvenPart f n = 0 := by
    intro n hn
    have hd : ¬ 2 ∣ n := by
      rintro ⟨k, hk⟩
      exact hn ⟨k, hk.symm⟩
    simp [qLogEvenPart, hd]
  apply (hi.hasSum_iff hz).mp
  exact hs.congr_fun (fun n => by simp [qLogEvenPart])

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private def qLogPlusTerms (q : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else 1 / (q ^ n + 1)

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private def qLogUnitTerms (B : ℕ) (n : ℕ) : ℝ :=
  1 / ((B : ℝ) ^ n - 1)

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private theorem hasSum_qLogUnitTerms {B : ℕ} (hB : 2 ≤ B) :
    HasSum (qLogUnitTerms B) (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B) := by
  have hs : HasSum (fun n : ℕ+ => qLogUnitTerms B n)
      (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B) :=
    (LambertDigits.Digits.Foundation.BinaryObstruction.summable_erdosBorwein_terms hB).hasSum
  simpa [qLogUnitTerms] using (hasSum_pnat_iff.mp hs)

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private theorem hasSum_qLogPlusTerms_pos {B : ℕ} (hB : 2 ≤ B) :
    HasSum (qLogPlusTerms (B : ℝ)) (plusLambertValueAt (B : ℝ)) := by
  have hs : HasSum (fun n : ℕ+ => qLogPlusTerms (B : ℝ) n)
      (plusLambertValueAt (B : ℝ)) := by
    apply (summable_plusLambertValueAt_pos_terms hB).hasSum.congr_fun
    intro n
    simp [qLogPlusTerms, Nat.ne_of_gt n.pos]
  simpa [qLogPlusTerms] using (hasSum_pnat_iff.mp hs)

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private theorem qLogPlusTerms_neg_identity (B n : ℕ) :
    qLogPlusTerms (-(B : ℝ)) n = -qLogUnitTerms B n +
      qLogEvenPart (qLogUnitTerms B) n +
      qLogEvenPart (qLogPlusTerms (B : ℝ)) n := by
  by_cases hn : n = 0
  · subst n
    simp [qLogPlusTerms, qLogUnitTerms, qLogEvenPart]
  · by_cases hd : 2 ∣ n
    · have he : Even n := even_iff_two_dvd.mpr hd
      simp [qLogPlusTerms, qLogUnitTerms, qLogEvenPart, hn, hd, he.neg_pow]
    · have ho : Odd n := Nat.not_even_iff_odd.mp (fun he => hd he.two_dvd)
      simp only [qLogPlusTerms, qLogUnitTerms, qLogEvenPart, if_neg hn, if_neg hd,
        add_zero, ho.neg_pow]
      rw [show -(B : ℝ) ^ n + 1 = -((B : ℝ) ^ n - 1) by ring, div_neg]

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private theorem hasSum_qLogPlusTerms_neg {B : ℕ} (hB : 2 ≤ B) :
    HasSum (qLogPlusTerms (-(B : ℝ)))
      (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B + LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2) +
        plusLambertValueAt ((B ^ 2 : ℕ) : ℝ)) := by
  have hs := hasSum_qLogUnitTerms hB
  have hs₂ : HasSum (qLogEvenPart (qLogUnitTerms B))
      (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2)) := by
    apply hasSum_qLogEvenPart_of_double
    apply (hasSum_qLogUnitTerms (qLog_base_square_ge_two hB)).congr_fun
    intro n
    simp [qLogUnitTerms, Nat.cast_pow, pow_mul]
  have hp₂ : HasSum (qLogEvenPart (qLogPlusTerms (B : ℝ)))
      (plusLambertValueAt ((B ^ 2 : ℕ) : ℝ)) := by
    apply hasSum_qLogEvenPart_of_double
    apply (hasSum_qLogPlusTerms_pos (qLog_base_square_ge_two hB)).congr_fun
    intro n
    by_cases hn : n = 0 <;> simp [qLogPlusTerms, hn, Nat.cast_pow, pow_mul]
  exact ((hs.neg.add hs₂).add hp₂).congr_fun (qLogPlusTerms_neg_identity B)

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private theorem hasSum_plusLambertValueAt_neg_terms {B : ℕ} (hB : 2 ≤ B) :
    HasSum (fun n : ℕ+ => 1 / ((-(B : ℝ)) ^ (n : ℕ) + 1))
      (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B + LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2) +
        plusLambertValueAt ((B ^ 2 : ℕ) : ℝ)) := by
  have hs : HasSum (fun n : ℕ+ => qLogPlusTerms (-(B : ℝ)) n)
      (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B + LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2) +
        plusLambertValueAt ((B ^ 2 : ℕ) : ℝ)) := by
    apply hasSum_pnat_iff.mpr
    simpa [qLogPlusTerms] using hasSum_qLogPlusTerms_neg hB
  exact hs.congr_fun (fun n => by simp [qLogPlusTerms, Nat.ne_of_gt n.pos])

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
theorem summable_plusLambertValueAt_neg_terms {B : ℕ} (hB : 2 ≤ B) :
    Summable (fun n : ℕ+ => 1 / ((-(B : ℝ)) ^ (n : ℕ) + 1)) :=
  (hasSum_plusLambertValueAt_neg_terms hB).summable

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
theorem plusLambertValueAt_neg_nat_eq_difference {B : ℕ} (hB : 2 ≤ B) :
    plusLambertValueAt (-(B : ℝ)) = -LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B +
      LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (B ^ 2) +
      plusLambertValueAt ((B ^ 2 : ℕ) : ℝ) :=
  (hasSum_plusLambertValueAt_neg_terms hB).tsum_eq

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private def qLogSeriesTerm (B : ℕ) (g : ℕ → ℤ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (g n : ℝ) / (B : ℝ) ^ n

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private def qLogEvenCoefficientTerm (B : ℕ) (g : ℕ → ℤ) (n : ℕ) : ℝ :=
  qLogEvenPart (qLogSeriesTerm B (fun m => g (m / 2))) n

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private theorem hasSum_qLogEvenCoefficientTerm {B : ℕ} {g : ℕ → ℤ} {s : ℝ}
    (hs : HasSum (qLogSeriesTerm (B ^ 2) g) s) :
    HasSum (qLogEvenCoefficientTerm B g) s := by
  apply hasSum_qLogEvenPart_of_double
  apply hs.congr_fun
  intro n
  by_cases hn : n = 0 <;>
    simp [qLogSeriesTerm, hn, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.cast_pow, pow_mul]

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private theorem hasSum_qLogTauSeries {B : ℕ} (hB : 2 ≤ B) :
    HasSum (qLogSeriesTerm B LambertDigits.Resonance.ZeroBlocks.tauCoefficients)
      (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B) := by
  have hs : HasSum (fun n : ℕ => (LambertDigits.Digits.Foundation.BinaryObstruction.tau n : ℝ) / (B : ℝ) ^ n)
      (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B) := by
    rw [← LambertDigits.Digits.Foundation.BinaryObstruction.coeffValue_eq_erdosBorwein hB]
    exact (LambertDigits.Digits.Foundation.BinaryObstruction.summable_coeffTerms hB).hasSum
  apply hs.congr_fun
  intro n
  by_cases hn : n = 0 <;>
    simp [qLogSeriesTerm, hn, LambertDigits.Resonance.ZeroBlocks.tauCoefficients, LambertDigits.Digits.Foundation.BinaryObstruction.tau]

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private theorem seriesValue_eq_of_hasSum_qLogSeriesTerm {B : ℕ} {g : ℕ → ℤ} {s : ℝ}
    (hs : HasSum (qLogSeriesTerm B g) s) : LambertDigits.Resonance.ZeroBlocks.seriesValue B g = s := by
  have hsum : LambertDigits.Resonance.ZeroBlocks.seriesValue B g = ∑' n : ℕ, qLogSeriesTerm B g n := by
    rw [← tsum_pnat_eq_tsum_of_eq_zero
      (f := qLogSeriesTerm B g) (by simp [qLogSeriesTerm])]
    unfold LambertDigits.Resonance.ZeroBlocks.seriesValue
    apply tsum_congr
    intro n
    simp [qLogSeriesTerm, Nat.ne_of_gt n.pos]
  rw [hsum, hs.tsum_eq]

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private theorem hasSum_qLogPlusCoefficientTerms {B : ℕ} (hB : 2 ≤ B) :
    HasSum (qLogSeriesTerm B LambertDigits.Binary.plusLambertCoeff)
      (plusLambertValueAt (B : ℝ)) := by
  rw [plusLambertValueAt_nat_eq_difference hB]
  have hs := (hasSum_qLogTauSeries hB).sub
    ((hasSum_qLogEvenCoefficientTerm
      (hasSum_qLogTauSeries (qLog_base_square_ge_two hB))).mul_left 2)
  apply hs.congr_fun
  intro n
  by_cases hn : n = 0
  · subst n
    simp [qLogSeriesTerm, qLogEvenCoefficientTerm, qLogEvenPart]
  · simp only [qLogSeriesTerm, if_neg hn]
    rw [LambertDigits.Binary.plusLambertCoeff_eq_tau_difference (Nat.pos_of_ne_zero hn)]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_ite, Int.cast_zero]
    by_cases hd : 2 ∣ n <;>
      simp [qLogEvenCoefficientTerm, qLogEvenPart, qLogSeriesTerm, hn, hd] <;> ring

/-- Paper: cor:qlog-dichotomy (Corollary 9.2). The actual signed plus coefficients give the full positive-argument series. -/
theorem seriesValue_plusLambertCoeff {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue B LambertDigits.Binary.plusLambertCoeff =
      plusLambertValueAt (B : ℝ) :=
  seriesValue_eq_of_hasSum_qLogSeriesTerm (hasSum_qLogPlusCoefficientTerms hB)

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
private theorem hasSum_qLogMinusCoefficientTerms {B : ℕ} (hB : 2 ≤ B) :
    HasSum (qLogSeriesTerm B qLogMinusCoeff) (plusLambertValueAt (-(B : ℝ))) := by
  rw [plusLambertValueAt_neg_nat_eq_difference hB]
  have hs := ((hasSum_qLogTauSeries hB).neg.add
    (hasSum_qLogEvenCoefficientTerm
      (hasSum_qLogTauSeries (qLog_base_square_ge_two hB)))).add
    (hasSum_qLogEvenCoefficientTerm
      (hasSum_qLogPlusCoefficientTerms (qLog_base_square_ge_two hB)))
  apply hs.congr_fun
  intro n
  by_cases hn : n = 0
  · subst n
    simp [qLogSeriesTerm, qLogEvenCoefficientTerm, qLogEvenPart]
  · simp only [qLogSeriesTerm, if_neg hn]
    rw [qLogMinusCoeff_eq_tau_even (Nat.pos_of_ne_zero hn)]
    simp only [Int.cast_neg, Int.cast_add, Int.cast_ite, Int.cast_zero]
    by_cases hd : 2 ∣ n <;>
      simp [qLogEvenCoefficientTerm, qLogEvenPart, qLogSeriesTerm, hn, hd] <;> ring

/-- Paper: cor:qlog-dichotomy (Corollary 9.2). The signed negative-argument coefficients give the actual negative-q series. -/
theorem seriesValue_qLogMinusCoeff {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue B qLogMinusCoeff =
      plusLambertValueAt (-(B : ℝ)) :=
  seriesValue_eq_of_hasSum_qLogSeriesTerm (hasSum_qLogMinusCoefficientTerms hB)

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.plusLambertValueAt_nat_eq_difference
#print axioms LambertDigits.Applications.Classical.plusLambertValueAt_neg_nat_eq_difference
#check @LambertDigits.Applications.Classical.seriesValue_plusLambertCoeff
#print axioms LambertDigits.Applications.Classical.seriesValue_plusLambertCoeff
#check @LambertDigits.Applications.Classical.seriesValue_qLogMinusCoeff
#print axioms LambertDigits.Applications.Classical.seriesValue_qLogMinusCoeff
