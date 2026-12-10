import LambertDigits.Additive.ConstantPrimeArcSource

/-! # Summed source-rest comparison before replacing the middle counts -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Additive.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.Additive
set_option backward.isDefEq.respectTransparency false

/-- The actual weighted middle-prime contribution; the original source
and its periodic phase are retained until the genuine model transfer. -/
def phaseMiddleKernelContribution {q : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : ZMod q → ι) (c : ℕ) (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (H X), sourcesMean u (fun n =>
    finiteColorPairTest σ b n *
      kernel (L₀ X) ((middlePrimeDifference X u n b : ℝ) + (b : ℝ) / c))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal low-arc contribution is exactly a sum of the original dyadic
source means; no source mass is conditioned or renormalized. -/
theorem arcLowContributionAsSourceMean (f : ℕ → ℕ) (c : ℕ) (X u : ℝ) :
    arcLowContribution f c X u = ∑ b ∈ Icc 1 (H X),
      sourcesMean u (fun n => arcResidueKernel c (L₀ X) (plusDefectF f n b)) := by
  unfold arcLowContribution sourcesMean LambertDigits.Arithmetic.Model.sample
  rw [← sum_div]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
One source gap is compared on the one actual outer-prime good event.
Its bounded periodic phase is preserved, and its dependent rest is
majorized by the existing unweighted derivative profile. -/
theorem constantPrimeArcSourceError {weight : ℕ → ℕ} {c : ℕ} (hc : 0 < c)
    (P k : ℕ) (hprime : ∀ p : ℕ, p.Prime → weight p = c)
    {X u M A : ℝ} {b : ℕ} (hu : 0 < u) (hb : b ≤ H X) (hA : 0 ≤ A)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M)
    (hshift : ∀ x δ : ℝ, |δ| ≤ constantPrimeArcRadius weight c P k X →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x) :
    ‖sourcesMean u (fun n =>
        arcResidueKernel c (L₀ X) (plusDefectF (primePreservingTruncation weight P k) n b)) -
      sourcesMean u (fun n => finiteColorPairTest (constantPrimeFinitePhase weight hc P k) b n *
        kernel (L₀ X) ((middlePrimeDifference X u n b : ℝ) + (b : ℝ) / c))‖ ≤
      A * (scaledSourceProfile c X u (L₀ X) b).re + 2 * M * globalException X u := by
  letI : NeZero (LambertDigits.Binary.typeModulus c P k) := ⟨(LambertDigits.Binary.typeModulus_pos hc P k).ne'⟩
  have hM : 0 ≤ M := (norm_nonneg (kernel (L₀ X) 0)).trans (hK 0)
  have hsource (n : ℕ) :
      ‖arcResidueKernel c (L₀ X) (plusDefectF (primePreservingTruncation weight P k) n b)‖ ≤ M := by
    unfold arcResidueKernel
    split_ifs
    · exact hK _
    · simpa using hM
  have hmiddle (n : ℕ) :
      ‖finiteColorPairTest (constantPrimeFinitePhase weight hc P k) b n *
        kernel (L₀ X) ((middlePrimeDifference X u n b : ℝ) + (b : ℝ) / c)‖ ≤ M := by
    rw [norm_mul]
    exact ((mul_le_mul_of_nonneg_right
      (finiteColorPairTestNorm (constantPrimeFinitePhase weight hc P k) b n)
      (norm_nonneg _)).trans_eq (one_mul _)).trans (hK _)
  have hh := sources_mean_bad_comparison (X := X) hu
    (fun n => arcResidueKernel c (L₀ X)
      (plusDefectF (primePreservingTruncation weight P k) n b))
    (fun n => finiteColorPairTest (constantPrimeFinitePhase weight hc P k) b n *
      kernel (L₀ X) ((middlePrimeDifference X u n b : ℝ) + (b : ℝ) / c))
    (fun n => A * gridProfile (L₀ X) ((middlePrimeDifference X u n b : ℝ) + (b : ℝ) / c))
    hsource hmiddle (fun n => mul_nonneg hA (gridProfile_nonneg _ _)) (by
      intro n hn hg
      have hnpos : 0 < n := by have hi := (mem_Ioc.mp hn).1; omega
      rw [constantPrimeArcKernelEq hc P k hprime (L₀ X) hnpos b,
        constantPrimeDefectOnGood hc P k hprime hnpos hg hb, ← mul_sub, norm_mul]
      calc
        _ ≤ 1 * ‖kernel (L₀ X)
            ((middlePrimeDifference X u n b : ℝ) + (b : ℝ) / c +
              constantPrimeArcRest weight c P k X u n b) -
            kernel (L₀ X) ((middlePrimeDifference X u n b : ℝ) + (b : ℝ) / c)‖ :=
          mul_le_mul_of_nonneg_right
            (finiteColorPairTestNorm (constantPrimeFinitePhase weight hc P k) b n) (norm_nonneg _)
        _ = _ := one_mul _
        _ ≤ _ := hshift _ _ (constantPrimeArcRestAbsLe weight hc P k X u n b))
  have he : (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
      A * gridProfile (L₀ X) ((middlePrimeDifference X u n b : ℝ) + (b : ℝ) / c)) / u =
      A * (scaledSourceProfile c X u (L₀ X) b).re := by
    rw [scaledSourceProfile, sources_mean_of_real_re, ← mul_sum]
    ring
  rwa [he] at hh

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual source-dependent rest is summed through its profile envelope.
Only the common genuine bad-event probability receives the gap count. -/
theorem constantPrimeArcMeanError {weight : ℕ → ℕ} {c : ℕ} (hc : 0 < c)
    (P k : ℕ) (hprime : ∀ p : ℕ, p.Prime → weight p = c)
    {X u M A : ℝ} (hu : 0 < u) (hA : 0 ≤ A)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M)
    (hshift : ∀ x δ : ℝ, |δ| ≤ constantPrimeArcRadius weight c P k X →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x) :
    ‖arcLowContribution (primePreservingTruncation weight P k) c X u -
      phaseMiddleKernelContribution (constantPrimeFinitePhase weight hc P k) c X u‖ ≤
      A * (∑ b ∈ Icc 1 (H X), (scaledSourceProfile c X u (L₀ X) b).re) +
        2 * M * (H X : ℝ) * globalException X u := by
  rw [arcLowContributionAsSourceMean, phaseMiddleKernelContribution, ← sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ Icc 1 (H X),
        ‖sourcesMean u (fun n => arcResidueKernel c (L₀ X)
          (plusDefectF (primePreservingTruncation weight P k) n b)) -
        sourcesMean u (fun n => finiteColorPairTest (constantPrimeFinitePhase weight hc P k) b n *
          kernel (L₀ X) ((middlePrimeDifference X u n b : ℝ) + (b : ℝ) / c))‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ Icc 1 (H X),
        (A * (scaledSourceProfile c X u (L₀ X) b).re + 2 * M * globalException X u) :=
      sum_le_sum (fun b hb => constantPrimeArcSourceError hc P k hprime hu
        (mem_Icc.mp hb).2 hA hK hshift)
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum]
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      ring

end LambertDigits.Additive
