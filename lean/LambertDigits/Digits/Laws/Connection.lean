import LambertDigits.Digits.Laws.Heights
import LambertDigits.Digits.Laws.LimitArgument
import LambertDigits.Digits.Laws.Marks

/-! # The two nonnormality endpoints

The established arithmetic series identities, hit count law, finite
Fourier products and explicit tail bounds are assembled here. All
assumptions occur in the theorem statement: only S-T/log in the
unmarked case, and S-T/log together with the natural mark densities
from Lemma in the marked case.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable section

def columnsMinus : ℕ → ℕ := columnMass hMinus unitMark
def columnsTau : ℕ → ℕ := columnMass hTau markU

theorem sourcesMinus_eq_filter (a : ℕ) :
    sourcesMinus a = (Icc 1 (2 * a)).filter (fun n => hMinus n = a) := by
  ext n
  simp only [mem_sourcesMinus, mem_filter, mem_Icc]
  constructor
  · intro h
    exact ⟨⟨h.1, h.2 ▸ source_bound_hMinus n⟩, h.2⟩
  · exact fun h => ⟨h.1.1, h.2⟩

theorem sourcesTau_eq_filter (a : ℕ) :
    sourcesTau a = (Icc 1 (2 * a)).filter (fun n => hTau n = a) := by
  ext n
  simp only [mem_sourcesTau, mem_filter, mem_Icc]
  constructor
  · intro h
    exact ⟨⟨h.1, h.2 ▸ source_bound_hTau n⟩, h.2⟩
  · exact fun h => ⟨h.1.1, h.2⟩

theorem columnsMinus_eq_card (a : ℕ) : columnsMinus a = (sourcesMinus a).card := by
  unfold columnsMinus columnMass
  rw [← sum_filter, ← sourcesMinus_eq_filter]
  calc
    _ = ∑ _n ∈ sourcesMinus a, (1 : ℕ) := by
      apply sum_congr rfl
      intro n hn
      have hnpos := (mem_sourcesMinus.mp hn).1
      simp [unitMark, show n ≠ 0 by omega]
    _ = _ := by simp

theorem columnsTau_eq_sum (a : ℕ) :
    columnsTau a = ∑ n ∈ sourcesTau a, markU n := by
  unfold columnsTau columnMass
  rw [← sum_filter, ← sourcesTau_eq_filter]

theorem columnsMinus_prefix (N : ℕ) :
    (∑ a ∈ Icc 1 N, (columnsMinus a : ℝ)) ≤ 2 * N := by
  simpa only [columnsMinus, mul_one] using
    columnMass_prefix_le hMinus unitMark source_bound_hMinus unitMark_prefix_le N

theorem columnsTau_prefix (N : ℕ) :
    (∑ a ∈ Icc 1 N, (columnsTau a : ℝ)) ≤ 8 * N := by
  have hu (M : ℕ) : (∑ n ∈ Icc 1 M, (markU n : ℝ)) ≤ 4 * M := by
    have heq : Ioc 0 M = Icc 1 M := by ext n; simp; omega
    simpa only [heq] using sum_markU_le_four_mul M
  simpa only [columnsTau, show (2 : ℝ) * 4 = 8 by norm_num] using
    columnMass_prefix_le hTau markU source_bound_hTau hu N

theorem summable_columnsMinus :
    Summable (fun a : ℕ => (columnsMinus a : ℝ) / (2 : ℝ) ^ a) :=
  (hasSum_columnMass hMinus unitMark source_bound_hMinus
    (by simp [unitMark]) summable_unit_height).summable

theorem summable_columnsTau :
    Summable (fun a : ℕ => (columnsTau a : ℝ) / (2 : ℝ) ^ a) :=
  (hasSum_columnMass hTau markU source_bound_hTau
    (by simp [markU, LambertDigits.Digits.Foundation.BinaryObstruction.tau]) summable_mark_height).summable

theorem binarySeries_columnsMinus : binarySeries columnsMinus = qTwo := by
  rw [qTwo_eq_height_series]
  exact (hasSum_columnMass hMinus unitMark source_bound_hMinus
    (by simp [unitMark]) summable_unit_height).tsum_eq

theorem binarySeries_columnsTau :
    binarySeries columnsTau = LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 := by
  rw [erdosBorwein_eq_height_series]
  exact (hasSum_columnMass hTau markU source_bound_hTau
    (by simp [markU, LambertDigits.Digits.Foundation.BinaryObstruction.tau]) summable_mark_height).tsum_eq

theorem phase_finite_columnsMinus (R m : ℕ) (k : ℤ) :
    phaseChar ((k : ℝ) * finiteColumnSum columnsMinus R m) =
      testMinus R (thetaMinus R k) m := by
  unfold testMinus thetaMinus finiteColumnSum
  rw [← expI_two_pi]
  congr 1
  simp only [mul_sum, columnsMinus_eq_card, hitMinus, Nat.add_assoc]
  apply sum_congr rfl
  intro j _
  ring

theorem phase_finite_columnsTau (R : ℕ) (hR : 1 ≤ R) (m : ℕ) (k : ℤ) :
    phaseChar ((k : ℝ) * finiteColumnSum columnsTau R m) =
      testTau R (thetaTau R k) m := by
  simpa only [finiteColumnSum, columnsTau_eq_sum, Nat.cast_sum, Nat.add_assoc] using
    phaseChar_marked_columns_eq_test R hR m k

/-- Unmarked logarithmic Fourier means cannot tend to zero. Paper Corollary.
-/
theorem qTwo_log_not_tendsto_zero (hT : hitLawMinusLog) :
    ¬ Tendsto (logMean (fun m => phaseChar ((2 : ℝ) ^ m * qTwo)))
      atTop (𝓝 0) := by
  apply logMean_not_tendsto_zero_of_finite_tests
    (a := fun m => phaseChar ((2 : ℝ) ^ m * qTwo))
    (f := fun R => testMinus R (thetaMinus R 1))
    (P := fun R => poissonMinus R (thetaMinus R 1))
    (C := 4 * Real.pi) (δ := Real.exp (-(2 * Real.pi)))
  · exact Real.exp_pos _
  · intro R _
    simpa using norm_poissonMinus_ge R 1
  · intro R hR
    exact logMean_tendsto_of_logMeanReal (hT R hR (thetaMinus R 1))
  · intro R N hR hN
    have h := log_binary_fourier_error columnsMinus summable_columnsMinus
      (by norm_num : (0 : ℝ) ≤ 2) columnsMinus_prefix R N hN 1
    have htest (m : ℕ) : phaseChar (finiteColumnSum columnsMinus R m) =
        testMinus R (thetaMinus R 1) m := by
      simpa using phase_finite_columnsMinus R m 1
    simp only [binarySeries_columnsMinus,
      Int.cast_one, one_mul, abs_one, mul_one] at h
    simp_rw [htest] at h
    convert h using 1 <;> ring

/-- The requested unmarked nonnormality theorem, under exactly S-T/log. -/
theorem qTwo_not_normal (hT : hitLawMinusLog) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 qTwo := by
  apply not_normal_of_fourier_log_not_tendsto_zero (by decide : 2 ≤ 2)
    (k := 1) (by decide)
  simpa using qTwo_log_not_tendsto_zero hT

/-- Marked logarithmic Fourier means cannot tend to zero; no original limit is assumed. -/
theorem erdosBorwein_two_log_not_tendsto_zero {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) :
    ¬ Tendsto (logMean (fun m => phaseChar
        ((2 : ℝ) ^ m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))) atTop (𝓝 0) := by
  apply logMean_not_tendsto_zero_of_finite_tests
    (a := fun m => phaseChar ((2 : ℝ) ^ m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))
    (f := fun R => testTau R (thetaTau R 1))
    (P := fun R => poissonTau π R (thetaTau R 1))
    (C := 16 * Real.pi) (δ := Real.exp (-(8 * Real.pi)))
  · exact Real.exp_pos _
  · intro R hR
    have h := norm_poissonTau_ge π R 1 (C := 4)
      (hπ.nonneg R hR) (by norm_num) (hπ.moment_le_four R hR)
    convert h using 1 <;> norm_num <;> ring
  · intro R hR
    exact logMean_tendsto_of_logMeanReal (hT R hR (thetaTau R 1))
  · intro R N hR hN
    have h := log_binary_fourier_error columnsTau summable_columnsTau
      (by norm_num : (0 : ℝ) ≤ 8) columnsTau_prefix R N hN 1
    have htest (m : ℕ) : phaseChar (finiteColumnSum columnsTau R m) =
        testTau R (thetaTau R 1) m := by
      simpa using phase_finite_columnsTau R hR m 1
    simp only [binarySeries_columnsTau,
      Int.cast_one, one_mul, abs_one, mul_one] at h
    simp_rw [htest] at h
    convert h using 1 <;> ring

/-- The E(2) theorem for the canonical digit convention.
-/
theorem erdosBorwein_two_not_normal {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauLog π) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) := by
  apply not_normal_of_fourier_log_not_tendsto_zero (by decide : 2 ≤ 2)
    (k := 1) (by decide)
  simpa using erdosBorwein_two_log_not_tendsto_zero hπ hT

end
end LambertDigits.Digits.Laws
