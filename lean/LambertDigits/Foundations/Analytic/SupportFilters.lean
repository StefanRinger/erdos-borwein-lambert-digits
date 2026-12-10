import LambertDigits.Normality.Divergence.ZeroEndpoints
import LambertDigits.Resonance.ZeroBlocks.FilterCoefficients
import LambertDigits.Resonance.ZeroBlocks.SupportFilter
import Mathlib.Data.ZMod.Basic

/-! The original binary squarefree and coprimality-filtered series of Corollary.
-/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Resonance.ZeroBlocks

/-- Paper: cor:binary-support (Corollary 9.4), the already proved
support criterion at the literal common base a = B = 2. -/
theorem binarySupportCriterion {g : ℕ → ℤ}
    (hg : LambertDigits.Normality.Divergence.IsMStarDiv 2 g)
    (hδ : supportDensity g < Real.log 2) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (seriesValue 2 g) := by
  simpa only [pow_one] using
    LambertDigits.Normality.Divergence.notNormalOfSupport (c := 2) (r := 1) (t := 1)
      (by decide) le_rfl le_rfl hg hδ

/-- Paper: cor:binary-support (Corollary 9.4), the actual squarefree
coefficient filter has support density at most two thirds. -/
theorem squarefreeTauSupportDensity : supportDensity squarefreeTauCoefficients ≤ 2 / 3 :=
  supportDensity_le_two_thirds_of_square_filter
    (fun n _ hn => squarefreeTau_support_four_nine n hn)

/-- Paper: cor:binary-support (Corollary 9.4), the literal Möbius-square
times divisor-count series is not normal in base two. -/
theorem squarefreeTauNotNormal :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2
      (∑' n : ℕ+, (ArithmeticFunction.moebius (n : ℕ) : ℝ) ^ 2 *
        (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n : ℕ) : ℝ) / (2 : ℝ) ^ (n : ℕ)) := by
  have hg := LambertDigits.Normality.Divergence.isMStarDiv_of_isMStar squarefreeTauCoefficients_isMStar
  have hn := binarySupportCriterion hg
    (squarefreeTauSupportDensity.trans_lt two_thirds_lt_log_two)
  simpa only [seriesValue, squarefreeTauCoefficients, tauCoefficients,
    Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_ofNat] using hn

/-- Paper: cor:binary-support (Corollary 9.4), the actual coprimality
support is covered by exactly phi(q) residue classes modulo q. -/
theorem coprimeTauSupportDensity {q : ℕ} (hq : 0 < q) :
    supportDensity (coprimeTauCoefficients q) ≤ (q.totient : ℝ) / q := by
  let R : Finset ℕ := (range q).filter (fun a => a.Coprime q)
  have hcard : R.card = q.totient := by
    dsimp only [R]
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext n
    simp only [mem_filter]
    constructor
    · rintro ⟨hn, hc⟩
      exact ⟨hn, hc.symm⟩
    · rintro ⟨hn, hc⟩
      exact ⟨hn, hc.symm⟩
  have hb := supportDensity_le_residue_cover hq R (filter_subset _ _)
    (g := coprimeTauCoefficients q) (by
      intro n _ hn
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hq),
        (ZMod.coprime_mod_iff_coprime n q).mpr (coprimeTau_support q n hn)⟩)
  simpa only [hcard] using hb

/-- Paper: cor:binary-support (Corollary 9.4), the full coprimality
statement with exactly the original positive-index restricted series. -/
theorem coprimeTauNotNormal {q : ℕ} (hq : 0 < q)
    (hφ : (q.totient : ℝ) / q < Real.log 2) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2
      (∑' n : {n : ℕ+ // Nat.Coprime (n : ℕ) q},
        (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n.val : ℕ) : ℝ) / (2 : ℝ) ^ (n.val : ℕ)) := by
  have hg := LambertDigits.Normality.Divergence.isMStarDiv_of_isMStar (coprimeTauCoefficients_isMStar hq)
  have hn := binarySupportCriterion hg ((coprimeTauSupportDensity hq).trans_lt hφ)
  simpa only [seriesValue_coprimeTau_eq, Nat.cast_ofNat] using hn

/-- Paper: cor:binary-support (Corollary 9.4), the literal odd-index series. -/
theorem oddTauNotNormal :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2
      (∑' n : {n : ℕ+ // Odd (n : ℕ)},
        (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n.val : ℕ) : ℝ) / (2 : ℝ) ^ (n.val : ℕ)) := by
  have hφ : ((2 : ℕ).totient : ℝ) / 2 < Real.log 2 := by
    have ht : (2 : ℕ).totient = 1 := by decide
    rw [ht]
    simpa only [Nat.cast_one] using
      ((by norm_num : (1 / 2 : ℝ) < 2 / 3).trans two_thirds_lt_log_two)
  let e : {n : ℕ+ // Nat.Coprime (n : ℕ) 2} ≃ {n : ℕ+ // Odd (n : ℕ)} :=
    Equiv.subtypeEquivRight fun n => Nat.coprime_two_right
  have heq :
      (∑' n : {n : ℕ+ // Nat.Coprime (n : ℕ) 2},
        (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n.val : ℕ) : ℝ) / (2 : ℝ) ^ (n.val : ℕ)) =
      ∑' n : {n : ℕ+ // Odd (n : ℕ)},
        (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n.val : ℕ) : ℝ) / (2 : ℝ) ^ (n.val : ℕ) :=
    e.tsum_eq (fun n =>
      (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n.val : ℕ) : ℝ) / (2 : ℝ) ^ (n.val : ℕ))
  rw [← heq]
  exact coprimeTauNotNormal (q := 2) (by decide) hφ

/-- Paper: cor:binary-support (Corollary 9.4), the literal series with
indices not divisible by three. -/
theorem threeFilteredTauNotNormal :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2
      (∑' n : {n : ℕ+ // ¬ 3 ∣ (n : ℕ)},
        (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n.val : ℕ) : ℝ) / (2 : ℝ) ^ (n.val : ℕ)) := by
  have hφ : ((3 : ℕ).totient : ℝ) / 3 < Real.log 2 := by
    have ht : (3 : ℕ).totient = 2 := by decide
    simpa only [ht, Nat.cast_ofNat] using two_thirds_lt_log_two
  have hcop : ∀ n : ℕ, n.Coprime 3 ↔ ¬ 3 ∣ n := fun n =>
    Nat.coprime_comm.trans
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3))
  let e : {n : ℕ+ // Nat.Coprime (n : ℕ) 3} ≃ {n : ℕ+ // ¬ 3 ∣ (n : ℕ)} :=
    Equiv.subtypeEquivRight fun n => hcop (n : ℕ)
  have heq :
      (∑' n : {n : ℕ+ // Nat.Coprime (n : ℕ) 3},
        (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n.val : ℕ) : ℝ) / (2 : ℝ) ^ (n.val : ℕ)) =
      ∑' n : {n : ℕ+ // ¬ 3 ∣ (n : ℕ)},
        (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n.val : ℕ) : ℝ) / (2 : ℝ) ^ (n.val : ℕ) :=
    e.tsum_eq (fun n =>
      (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n.val : ℕ) : ℝ) / (2 : ℝ) ^ (n.val : ℕ))
  rw [← heq]
  exact coprimeTauNotNormal (q := 3) (by decide) hφ

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.binarySupportCriterion
#print axioms LambertDigits.Foundations.Analytic.squarefreeTauSupportDensity
#print axioms LambertDigits.Foundations.Analytic.squarefreeTauNotNormal
#print axioms LambertDigits.Foundations.Analytic.coprimeTauSupportDensity
#print axioms LambertDigits.Foundations.Analytic.coprimeTauNotNormal
#print axioms LambertDigits.Foundations.Analytic.oddTauNotNormal
#print axioms LambertDigits.Foundations.Analytic.threeFilteredTauNotNormal
