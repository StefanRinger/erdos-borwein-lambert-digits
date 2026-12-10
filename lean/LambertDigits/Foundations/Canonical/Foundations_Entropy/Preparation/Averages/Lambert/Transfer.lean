import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.CompanionEntropy
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Basic.ScaleLocal
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.WordReduction

/-! # Transferring scale-local entropy across a zero-entropy summand

Proposition first chooses a long comparison word, then finitely many scale
weights, and only then the sample threshold. The exact companion correction
proved in `Arithmetic.CorrectionSeries` supplies the required zero-entropy rate.
-/

open Finset Real Filter
open scoped Topology

namespace LambertDigits.Averages

/-- Choose a comparison length that makes the short-word boundary, carry bit
and correction entropy simultaneously small.
-/
theorem exists_zeroEntropy_comparison_length {B : ℕ} (hB : 2 ≤ B) (β : ℝ)
    (hzero : ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ᶠ N : ℝ in atTop,
      blockEntropy B R (dyadicFreq B R β N) ≤ ε * R)
    (r : ℕ) (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℕ, r ≤ R ∧ 2 * (r : ℝ) / R ≤ η ∧
      1 / (R : ℝ) ≤ η * logb 2 B ∧
        ∀ᶠ N : ℝ in atTop,
          blockEntropy B R (dyadicFreq B R β N) ≤ (η * logb 2 B) * R := by
  have hlog : 0 < logb 2 (B : ℝ) :=
    logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))
  have ht : Tendsto (fun R : ℕ => (R : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨R, hRzero, hRr, hR₁, hR₂⟩ :=
    ((hzero (η * logb 2 B) (mul_pos hη hlog)).and
      ((eventually_ge_atTop r).and
        ((ht.eventually_ge_atTop (2 * r / η)).and
          (ht.eventually_ge_atTop (1 / (η * logb 2 B)))))).exists
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  refine ⟨R, hRr, ?_, ?_, hRzero⟩
  · rw [div_le_iff₀ hRpos]
    have h := (div_le_iff₀ hη).mp hR₁
    nlinarith
  · rw [div_le_iff₀ hRpos]
    have h := (div_le_iff₀ (mul_pos hη hlog)).mp hR₂
    nlinarith

/-- The explicit short-word and carry errors fit into two entropy-tolerance
units at the selected comparison length.
-/
theorem comparison_word_errors_le {B r R : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hshort : 2 * (r : ℝ) / R ≤ η)
    (hcarry : 1 / (R : ℝ) ≤ η * logb 2 B) :
    2 * (r : ℝ) ^ 2 * logb 2 B / R ≤ η * (r * logb 2 B) ∧
      (r : ℝ) / R ≤ η * (r * logb 2 B) := by
  have hlog : 0 ≤ logb 2 (B : ℝ) :=
    (logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))).le
  have h₁ := mul_le_mul_of_nonneg_right hshort (mul_nonneg (Nat.cast_nonneg r) hlog)
  have h₂ := mul_le_mul_of_nonneg_left hcarry (Nat.cast_nonneg r)
  constructor
  · calc 2 * (r : ℝ) ^ 2 * logb 2 B / R = (2 * (r : ℝ) / R) * (r * logb 2 B) := by ring
      _ ≤ _ := h₁
  · calc (r : ℝ) / R = r * (1 / (R : ℝ)) := by ring
      _ ≤ r * (η * logb 2 B) := h₂
      _ = _ := by ring

/-- Long-word addition and short-word reduction give the pointwise entropy
comparison at every sufficiently large real scale.
-/
theorem eventually_dyadic_entropy_transfer {B r R : ℕ} (hB : 2 ≤ B)
    (hr : 1 ≤ r) (hrR : r ≤ R) (α β : ℝ) {η : ℝ} (hη : 0 < η)
    (hshort : 2 * (r : ℝ) / R ≤ η)
    (hcarry : 1 / (R : ℝ) ≤ η * logb 2 B)
    (hzero : ∀ᶠ N : ℝ in atTop,
      blockEntropy B R (dyadicFreq B R β N) ≤ (η * logb 2 B) * R) :
    ∀ᶠ N : ℝ in atTop,
      (r : ℝ) / R * blockEntropy B R (dyadicFreq B R (α + β) N) ≤
        blockEntropy B r (dyadicFreq B r α N) + 4 * η * (r * logb 2 B) := by
  have hB0 : 0 < B := by omega
  have hlog : 0 < logb 2 (B : ℝ) :=
    logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have herrors := comparison_word_errors_le hB hshort hcarry
  filter_upwards [eventually_ge_atTop (2 : ℝ), hzero,
    eventually_dyadic_wordEntropy_lower hB (by omega : 0 < r) hrR α
      (mul_pos hη (mul_pos hrpos hlog))] with N hN hz hred
  have hadd := mul_le_mul_of_nonneg_left
    (blockEntropy_dyadic_add_le hB0 R α β N (by linarith))
    (div_nonneg hrpos.le hRpos.le)
  have hzscale : (r : ℝ) / R * blockEntropy B R (dyadicFreq B R β N) ≤
      η * (r * logb 2 B) := by
    calc _ ≤ (r : ℝ) / R * ((η * logb 2 B) * R) :=
        mul_le_mul_of_nonneg_left hz (div_nonneg hrpos.le hRpos.le)
      _ = _ := by field_simp
  nlinarith [herrors.1, herrors.2]

/-- **Proposition, abstract transfer.** A zero dyadic word-entropy summand
does not change the scale-local maximal-entropy conclusion. Every hypothesis
concerns the actual real orbit, rather than a substitute sequence.
-/
theorem hasScaleLocalMaxEntropy_of_add_zeroEntropy {B : ℕ} (hB : 2 ≤ B)
    (α β : ℝ) (hsum : HasScaleLocalMaxEntropy B (α + β))
    (hzero : ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ᶠ N : ℝ in atTop,
      blockEntropy B R (dyadicFreq B R β N) ≤ ε * R) :
    HasScaleLocalMaxEntropy B α := by
  intro r hr ε hε
  obtain ⟨R, hrR, hshort, hcarry, hz⟩ :=
    exists_zeroEntropy_comparison_length hB β hzero r hr (by positivity : 0 < ε / 6)
  obtain ⟨D, hD, w, hw, hsumw, havg⟩ :=
    hsum R (by omega) (ε / 6) (by positivity)
  refine ⟨D, hD, w, hw, hsumw, ?_⟩
  have hpoint := eventually_dyadic_entropy_transfer hB hr hrR α β
    (by positivity : 0 < ε / 6) hshort hcarry hz
  have hall : ∀ᶠ N : ℝ in atTop, ∀ d : Fin D,
      (r : ℝ) / R * blockEntropy B R (dyadicFreq B R (α + β) (N / (d.val + 1 : ℕ))) ≤
        blockEntropy B r (dyadicFreq B r α (N / (d.val + 1 : ℕ))) +
          4 * (ε / 6) * (r * logb 2 B) := by
    apply eventually_all.mpr
    intro d
    exact (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < (d.val + 1 : ℕ))) hpoint
  filter_upwards [havg, hall] with N hN hcomp
  have hrR0 : 0 ≤ (r : ℝ) / R := by positivity
  have havg' := mul_le_mul_of_nonneg_left hN hrR0
  have hRne : (R : ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  have hcapacity : (r : ℝ) / R * ((1 - ε / 6) * (R * logb 2 B)) =
      (1 - ε / 6) * (r * logb 2 B) := by field_simp
  rw [hcapacity, mul_sum] at havg'
  have hweighted := sum_le_sum fun d (_ : d ∈ (univ : Finset (Fin D))) =>
    mul_le_mul_of_nonneg_left (hcomp d) (hw d)
  have hleft : (∑ d : Fin D, w d * ((r : ℝ) / R *
      blockEntropy B R (dyadicFreq B R (α + β) (N / (d.val + 1 : ℕ))))) =
      ∑ d : Fin D, (r : ℝ) / R * (w d *
        blockEntropy B R (dyadicFreq B R (α + β) (N / (d.val + 1 : ℕ)))) := by
    apply sum_congr rfl
    intros
    ring
  rw [hleft] at hweighted
  simp only [mul_add, sum_add_distrib, ← sum_mul, hsumw, one_mul] at hweighted
  have hlog : 0 ≤ logb 2 (B : ℝ) :=
    (logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))).le
  nlinarith [mul_nonneg hε.le (mul_nonneg (Nat.cast_nonneg r) hlog)]

/-- **Proposition, faithful arithmetic bridge.** Once Theorem is supplied
for the completely additive companion, the original additive series satisfies
the paper's scale-local inequality with arbitrary positive deficit.
-/
theorem hasScaleLocalMaxEntropy_of_companion {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {M : ℝ} (hM0 : 0 ≤ M) (hM : PrimePowerBound f M)
    {B : ℕ} (hB : 2 ≤ B)
    (hstar : HasScaleLocalMaxEntropy B (additiveSeries B (additiveCompanion f))) :
    HasScaleLocalMaxEntropy B (additiveSeries B f) := by
  apply hasScaleLocalMaxEntropy_of_add_zeroEntropy hB (additiveSeries B f)
    (additiveSeries B (additiveCompanion f) - additiveSeries B f)
  · simpa only [add_sub_cancel] using hstar
  · exact companionDifference_zeroEntropy_dyadic hf hM0 hM hB

end LambertDigits.Averages
