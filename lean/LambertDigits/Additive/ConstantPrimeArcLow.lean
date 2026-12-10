import LambertDigits.Additive.ConstantPrimeArcMean
import LambertDigits.Additive.ConstantPrimeArcRates

/-! # The actual constant-prime low-frequency contribution, without model assumptions -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Additive.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.Additive
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual unweighted source profile is transferred by the closed sieve
model, simultaneously over all inner scales and source gaps. -/
theorem scaledSourceProfileModelUniform (c : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X →
        ‖scaledSourceProfile c X u (L₀ X) b -
          poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u))
            (fun j => (gridProfile (L₀ X) ((j : ℝ) + (b : ℝ) / c) : ℂ))‖ ≤
          16 / lambda X ^ 4 + 1 / u := by
  filter_upwards [two_shift_test_uniform LambertDigits.Sieve.model_lemma26_uniform,
    L₀_tendsto.eventually_gt_atTop 0] with X htest hL
  intro u hu b hb hbH
  have h := htest u hu b hb hbH
    (fun j => (gridProfile (L₀ X) ((j : ℝ) + (b : ℝ) / c) : ℂ)) 1
    (fun j => norm_profile_le_one hL _)
  simpa only [scaledSourceProfile, middlePrimeDifference, meanDifferenceMean,
    sourcesMean, mul_one, one_div] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual residue-sensitive arc sum differs from the actual fixed-period
Poisson sum by an explicit vanishing rate. Every arithmetic, coupling,
profile, and periodic counting input is discharged here. -/
theorem constantPrimeArcModelMajorant {weight : ℕ → ℕ} {c : ℕ} (hc : 0 < c)
    (P k : ℕ) (hprime : ∀ p : ℕ, p.Prime → weight p = c) :
    letI : NeZero (LambertDigits.Binary.typeModulus c P k) := ⟨(LambertDigits.Binary.typeModulus_pos hc P k).ne'⟩
    ∃ CK CR : ℝ, 0 < CK ∧ 0 < CR ∧ ∀ᶠ X : ℝ in atTop,
      ∀ u ∈ Set.Icc (sqrt X) X,
        ‖arcLowContribution (primePreservingTruncation weight P k) c X u -
          scaledPeriodicPoissonSum c (finiteColorPairWeight (constantPrimeFinitePhase weight hc P k))
            (ModelImport.mean (twoShiftPrimeWindow X u)) (L₀ X) (H X)‖ ≤
          constantPrimeArcModelError weight c P k CK CR X := by
  letI : NeZero (LambertDigits.Binary.typeModulus c P k) := ⟨(LambertDigits.Binary.typeModulus_pos hc P k).ne'⟩
  let σ := constantPrimeFinitePhase weight hc P k
  obtain ⟨CK, hCK, hkernel⟩ := kernel_uniform_bound
  obtain ⟨CR, hCR, hrest⟩ := kernel_small_shift_bound
  refine ⟨CK, CR, hCK, hCR, ?_⟩
  filter_upwards [finiteColorWeightedModelUniform σ, scaledSourceProfileModelUniform c,
    L₀_tendsto.eventually_ge_atTop 1,
    constantPrimeArcRadiusEventuallyLeWidth weight c P k,
    tendsto_sqrt_atTop.eventually_ge_atTop 2, global_exception_uniform]
    with X hweighted hprofile hL hRadius hsqrt hbad
  intro u hu
  have hLp : 0 < L₀ X := by linarith
  have hup : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (hsqrt.trans hu.1)
  have hsqrtp : 0 < sqrt X := by linarith
  let μ := ModelImport.mean (twoShiftPrimeWindow X u)
  let M := CK / L₀ X
  let A := CR * constantPrimeArcRadius weight c P k X / (L₀ X) ^ 2
  let ε₁ := 16 / lambda X ^ 4 + 1 / u
  let ε₂ := 16 / lambda X ^ 4 + (2 * (LambertDigits.Binary.typeModulus c P k : ℝ) + 1) / u
  have hμ : 0 ≤ μ := ModelImport.mean_nonneg _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hRad : 0 ≤ constantPrimeArcRadius weight c P k X := by
    unfold constantPrimeArcRadius
    positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M := hkernel (L₀ X) hLp
  have hshift : ∀ x δ : ℝ, |δ| ≤ constantPrimeArcRadius weight c P k X →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x :=
    hrest (L₀ X) hLp (constantPrimeArcRadius weight c P k X) hRad hRadius
  have hProfileSum := scaledSourceProfileSumLe hc hμ hL
    (fun b hb => hprofile u hu b (mem_Icc.mp hb).1 (mem_Icc.mp hb).2)
  have hSource := constantPrimeArcMeanError hc P k hprime hup hA hK hshift
  have hModel : ‖phaseMiddleKernelContribution σ c X u -
      scaledPeriodicPoissonSum c (finiteColorPairWeight σ) μ (L₀ X) (H X)‖ ≤
      (H X : ℝ) * (M * ε₂) := by
    unfold phaseMiddleKernelContribution scaledPeriodicPoissonSum
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ b ∈ Icc 1 (H X),
          ‖sourcesMean u (fun n => finiteColorPairTest σ b n *
            kernel (L₀ X) ((middlePrimeDifference X u n b : ℝ) + (b : ℝ) / c)) -
            finiteColorPairWeight σ b * poissonDifferenceMean μ
              (fun j => kernel (L₀ X) ((j : ℝ) - (b : ℝ) / c))‖ := norm_sum_le _ _
      _ ≤ ∑ _b ∈ Icc 1 (H X), M * ε₂ := by
        apply sum_le_sum
        intro b hb
        have hh := hweighted u hu b (mem_Icc.mp hb).1 (mem_Icc.mp hb).2
          (fun j => kernel (L₀ X) ((j : ℝ) + (b : ℝ) / c)) M (fun j => hK _)
        rw [poisson_kernel_plus_eq_minus] at hh
        exact hh
      _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hRate₁ : (H X : ℝ) * ε₁ ≤ modelSumsRate X :=
    model_sums_rate_u_le hsqrtp hu.1
  have hRate₂ : (H X : ℝ) * ε₂ ≤ fixedPeriodModelSumRate (LambertDigits.Binary.typeModulus c P k) X :=
    fixedPeriodModelSumRateAtInner _ hsqrtp hu.1
  have hBad : globalException X u ≤ globalBeta X := hbad u hu.1
  have hAL : A * (3 * (c : ℝ) * L₀ X) =
      (3 * (c : ℝ) * CR) * (constantPrimeArcRadius weight c P k X / L₀ X) := by
    dsimp only [A]
    field_simp
    <;> ring
  calc
    _ ≤ ‖arcLowContribution (primePreservingTruncation weight P k) c X u -
        phaseMiddleKernelContribution σ c X u‖ +
      ‖phaseMiddleKernelContribution σ c X u -
        scaledPeriodicPoissonSum c (finiteColorPairWeight σ) μ (L₀ X) (H X)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (A * (∑ b ∈ Icc 1 (H X), (scaledSourceProfile c X u (L₀ X) b).re) +
        2 * M * (H X : ℝ) * globalException X u) + (H X : ℝ) * (M * ε₂) :=
      add_le_add hSource hModel
    _ ≤ (A * (3 * (c : ℝ) * L₀ X + (H X : ℝ) * ε₁) +
        2 * M * (H X : ℝ) * globalException X u) + (H X : ℝ) * (M * ε₂) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hProfileSum hA) le_rfl) le_rfl
    _ = (3 * (c : ℝ) * CR) * (constantPrimeArcRadius weight c P k X / L₀ X) +
        A * ((H X : ℝ) * ε₁) + M * ((H X : ℝ) * ε₂) +
        (2 * CK) * ((H X : ℝ) * globalException X u / L₀ X) := by
      rw [mul_add, hAL]
      dsimp only [M]
      ring
    _ ≤ (3 * (c : ℝ) * CR) * (constantPrimeArcRadius weight c P k X / L₀ X) +
        A * modelSumsRate X + M * fixedPeriodModelSumRate (LambertDigits.Binary.typeModulus c P k) X +
        (2 * CK) * ((H X : ℝ) * globalBeta X / L₀ X) := by
      apply add_le_add
      · exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hRate₁ hA))
          (mul_le_mul_of_nonneg_left hRate₂ hM)
      · exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBad (Nat.cast_nonneg _)) hLp.le) (by positivity)
    _ = _ := by
      unfold constantPrimeArcModelError
      dsimp only [A, M]
      ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The true arc-source contribution converges to its genuine fixed-period
Poisson sum uniformly over all inner real scales, without assumptions
on model laws or independence of the source rest. -/
theorem constantPrimeArcModelUniform {weight : ℕ → ℕ} {c : ℕ} (hc : 0 < c)
    (P k : ℕ) (hprime : ∀ p : ℕ, p.Prime → weight p = c) (ε : ℝ) (hε : 0 < ε) :
    letI : NeZero (LambertDigits.Binary.typeModulus c P k) := ⟨(LambertDigits.Binary.typeModulus_pos hc P k).ne'⟩
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖arcLowContribution (primePreservingTruncation weight P k) c X u -
        scaledPeriodicPoissonSum c (finiteColorPairWeight (constantPrimeFinitePhase weight hc P k))
          (ModelImport.mean (twoShiftPrimeWindow X u)) (L₀ X) (H X)‖ ≤ ε := by
  letI : NeZero (LambertDigits.Binary.typeModulus c P k) := ⟨(LambertDigits.Binary.typeModulus_pos hc P k).ne'⟩
  obtain ⟨CK, CR, _hCK, _hCR, hbound⟩ := constantPrimeArcModelMajorant hc P k hprime
  filter_upwards [hbound,
    (constantPrimeArcModelErrorTendsto weight c P k CK CR).eventually (ge_mem_nhds hε)]
    with X hX hεX
  intro u hu
  exact (hX u hu).trans hεX

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual low-frequency contribution of the actual fixed truncation has
limit `(c/2)*sum(pi_b^2)`, with the original named natural phase densities.
Every model, source-rest, periodic-mean, and Poisson input is proved. -/
theorem constantPrimeArcLowUniform {weight : ℕ → ℕ} {c : ℕ} (hc : 0 < c)
    (P k : ℕ) (hprime : ∀ p : ℕ, p.Prime → weight p = c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖arcLowContribution (primePreservingTruncation weight P k) c X u -
        ((c : ℂ) * ∑ b : Fin c,
          (shiftResidueDensity (primePreservingTruncation weight P k) c b.val : ℂ) ^ 2) / 2‖ ≤ ε := by
  letI : NeZero (LambertDigits.Binary.typeModulus c P k) := ⟨(LambertDigits.Binary.typeModulus_pos hc P k).ne'⟩
  let σ := constantPrimeFinitePhase weight hc P k
  have hPoi := finiteColorPeriodicPoissonUniform hc σ (ε / 2) (half_pos hε)
  have hm (b : Fin c) : finiteColorMass σ b =
      shiftResidueDensity (primePreservingTruncation weight P k) c b.val :=
    constantPrimeFiniteMassEq hc P k hprime b
  simp only [hm] at hPoi
  filter_upwards [constantPrimeArcModelUniform hc P k hprime (ε / 2) (half_pos hε), hPoi]
    with X hmodel hpoisson
  intro u hu
  calc
    _ ≤ ‖arcLowContribution (primePreservingTruncation weight P k) c X u -
        scaledPeriodicPoissonSum c (finiteColorPairWeight σ)
          (ModelImport.mean (twoShiftPrimeWindow X u)) (L₀ X) (H X)‖ +
      ‖scaledPeriodicPoissonSum c (finiteColorPairWeight σ)
          (ModelImport.mean (twoShiftPrimeWindow X u)) (L₀ X) (H X) -
        ((c : ℂ) * ∑ b : Fin c,
          (shiftResidueDensity (primePreservingTruncation weight P k) c b.val : ℂ) ^ 2) / 2‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hmodel u hu) (hpoisson u hu)
    _ = ε := by ring

end LambertDigits.Additive
