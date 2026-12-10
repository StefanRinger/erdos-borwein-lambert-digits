import LambertDigits.NumberFields.Binary.Law.SignedDynamicPeriod
import LambertDigits.NumberFields.Binary.Law.ComplexPeriodic
import LambertDigits.NumberFields.Binary.Law.Doubled.DynamicOriginalKernel
import LambertDigits.NumberFields.Binary.Law.OriginalLabelWeights

/-! # The actual signed kernel reaches the doubled-width Poisson model

Case II. Bounded complex two-site products cost
twice the indicator mismatch constant. The source, normalization, actual
exponents, and signed unit mark remain unchanged throughout the transfer.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology BigOperators
namespace LambertDigits.NumberFields.Binary.Law

/-- A complex two-site source replacement retains the literal real
dyadic source and costs twelve times the original type error. -/
theorem sourceComplexPairMismatchLe (f g : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (P k b : ℕ) {u M : ℝ} (hu : 0 < u) (hb : (b : ℝ) ≤ u) (hM : 0 ≤ M)
    (hagree : ∀ n : ℕ, 0 < n → ¬LambertDigits.Binary.badType P k n → f n = g n)
    (K : ℕ → ℂ) (hK : ∀ n, ‖K n‖ ≤ M) :
    ‖sourcesMean u (fun n => complexPairTest f b n * K n) -
      sourcesMean u (fun n => complexPairTest g b n * K n)‖ ≤
      12 * M * LambertDigits.Binary.badTypeError P k := by
  let bad : ℕ → Prop := fun n => LambertDigits.Binary.badType P k n ∨ LambertDigits.Binary.badType P k (n + b)
  have hpoint (n : ℕ) (hn : n ∈ sample u) :
      ‖complexPairTest f b n * K n - complexPairTest g b n * K n‖ ≤
        if bad n then 2 * M else 0 := by
    have hn0 : 0 < n := by have := (mem_Ioc.mp hn).1; omega
    by_cases hbad : bad n
    · rw [if_pos hbad, ← sub_mul, norm_mul]
      have hdiff : ‖complexPairTest f b n - complexPairTest g b n‖ ≤ 2 := by
        exact (norm_sub_le _ _).trans ((add_le_add
          (complexPairTest_norm f hf b n) (complexPairTest_norm g hg b n)).trans (by norm_num))
      exact (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hK n) (by norm_num))
    · obtain ⟨hn, hnb⟩ := not_or.mp hbad
      simp only [if_neg hbad]
      have heq : complexPairTest f b n = complexPairTest g b n := by
        unfold complexPairTest
        rw [hagree n hn0 hn, hagree (n + b) (by omega) hnb]
      rw [heq, sub_self, norm_zero]
  have hsum : (∑ n ∈ sample u, if bad n then 2 * M else 0) =
      (((sample u).filter bad).card : ℝ) * (2 * M) := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul]
  calc
    _ ≤ (∑ n ∈ sample u,
        ‖complexPairTest f b n * K n - complexPairTest g b n * K n‖) / u :=
      sources_mean_difference_norm_le hu _ _
    _ ≤ (∑ n ∈ sample u, if bad n then 2 * M else 0) / u :=
      div_le_div_of_nonneg_right (sum_le_sum hpoint) hu.le
    _ = (((sample u).filter bad).card : ℝ) * (2 * M) / u := by rw [hsum]
    _ ≤ (6 * u * LambertDigits.Binary.badTypeError P k) * (2 * M) / u :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sourcePairBadCardLe P k b hu hb) (by positivity)) hu.le
    _ = _ := by field_simp; ring

/-- Finite bounded-kernel replacement for arbitrary complex pair tests. -/
theorem originalComplexPairKernelFiniteError {c t : ℕ} (d : PartiallyActiveData c t)
    (r P k : ℕ) (f g : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    {X u M : ℝ} (hu : 0 < u) (hM : 0 ≤ M)
    (hagree : ∀ n : ℕ, 0 < n → ¬LambertDigits.Binary.badType P k n → f n = g n)
    (S : Finset ℕ) (hgap : ∀ b ∈ S, (b : ℝ) ≤ u)
    (hK : ∀ x : ℝ, ‖kernel (Doubled.doubleWidth X) x‖ ≤ M) :
    ‖Doubled.originalRationalKernelSum d r 0 X u S (complexPairTest f) -
      Doubled.originalRationalKernelSum d r 0 X u S (complexPairTest g)‖ ≤
      12 * M * (S.card : ℝ) * LambertDigits.Binary.badTypeError P k := by
  unfold Doubled.originalRationalKernelSum
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ S, ‖Doubled.originalRealKernelMean d X u b (((r : ℝ) * b + (0 : ℤ)) / t)
        (complexPairTest f b) -
      Doubled.originalRealKernelMean d X u b (((r : ℝ) * b + (0 : ℤ)) / t)
        (complexPairTest g b)‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ S, 12 * M * LambertDigits.Binary.badTypeError P k := by
      apply sum_le_sum
      intro b hb
      exact sourceComplexPairMismatchLe f g hf hg P k b hu (hgap b hb) hM hagree
        (fun n => kernel (Doubled.doubleWidth X)
          (Doubled.originalRealDefect d b (((r : ℝ) * b + (0 : ℤ)) / t) n))
        (fun n => hK _)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- Case II: the literal signed two-site low kernel
converges uniformly to the actual Poisson model with its admissible dynamic
signed record. The prime identity is the already proved character law.
-/
theorem originalSignedDynamicModelUniform {c : ℕ} (d : PartiallyActiveData c 1)
    {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (P₀ : ℕ)
    (hχ : ∀ p : ℕ, p.Prime → P₀ < p → χ (p : ZMod q) = (-1 : ℂ) ^ d.e p 1)
    (T : ℤ → ℂ) (hT : ∀ u, ‖T u‖ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖Doubled.originalRationalKernelSum d 1 0 X u (Icc 1 (H X))
          (complexPairTest (d.signedMarkedTest T)) -
        Doubled.rationalModelKernelSum d 1 0 X u (Icc 1 (H X))
          (complexPairTest (d.signedPeriodicMark q (P X) (2 * P X) χ T))‖ ≤ ε := by
  obtain ⟨CK, hCK, hK⟩ := kernel_uniform_bound
  have hRate : Tendsto (fun X => (12 * CK) *
      ((H X : ℝ) * LambertDigits.Binary.badTypeError (P X) (2 * P X) / Doubled.doubleWidth X))
      atTop (𝓝 0) := by
    simpa using Doubled.dynamicMarkErrorGapRate.const_mul (12 * CK)
  filter_upwards [Doubled.dynamicOriginalKernelUniform d (ε / 2) (by linarith),
    hRate.eventually (ge_mem_nhds (show 0 < ε / 2 by linarith)),
    Doubled.doubleWidth_tendsto.eventually_ge_atTop 1,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 2, eventually_H_le_sqrt,
    LambertDigits.Arithmetic.Model.PaperParameter.P_tendsto.eventually_ge_atTop (d.factors.S₀.sup id),
    LambertDigits.Arithmetic.Model.PaperParameter.P_tendsto.eventually_ge_atTop P₀,
    dynamicSignedPeriodLeEighthPower hq, dynamicSignedPeriodFourLeInner hq,
    dynamicSignedPeriodCoprimeWindow hq]
    with X hModel hRateX hL hroot hH hP hP₀ hQpow hQfour hcop
  intro u hu
  have hup : 0 < u := by linarith [hu.1]
  have hLp : 0 < Doubled.doubleWidth X := by linarith
  have hS : ∀ p ∈ d.factors.S₀, p ≤ P X := by
    intro p hp
    exact (le_sup (f := id) hp).trans hP
  have hprime : ∀ p : ℕ, p.Prime → P X < p →
      χ (p : ZMod q) = (-1 : ℂ) ^ d.e p 1 :=
    fun p hp hlarge => hχ p hp (hP₀.trans_lt hlarge)
  have hcard : (Icc 1 (H X)).card ≤ H X := by simp
  have hcardEq : (Icc 1 (H X)).card = H X := by simp
  have hfinite := originalComplexPairKernelFiniteError d 1 (P X) (2 * P X)
    (d.signedMarkedTest T) (d.signedPeriodicMark q (P X) (2 * P X) χ T)
    (d.norm_signedMarkedTest_le_one T hT)
    (d.norm_signedPeriodicMark_le_one q (P X) (2 * P X) χ T hT)
    hup (div_nonneg hCK.le hLp.le)
    (fun n hn hgood => (d.signedPeriodicMark_eq_actual χ T hn hS hprime hgood).symm)
    (Icc 1 (H X))
    (fun b hb => (by exact_mod_cast (mem_Icc.mp hb).2 : (b : ℝ) ≤ H X).trans
      (hH.trans hu.1)) (hK (Doubled.doubleWidth X) hLp)
  have hfirst : ‖Doubled.originalRationalKernelSum d 1 0 X u (Icc 1 (H X))
        (complexPairTest (d.signedMarkedTest T)) -
      Doubled.originalRationalKernelSum d 1 0 X u (Icc 1 (H X))
        (complexPairTest (d.signedPeriodicMark q (P X) (2 * P X) χ T))‖ ≤ ε / 2 := by
    apply hfinite.trans
    calc
      _ = 12 * (CK / Doubled.doubleWidth X) * (H X : ℝ) *
          LambertDigits.Binary.badTypeError (P X) (2 * P X) := by rw [hcardEq]
      _ = (12 * CK) * ((H X : ℝ) * LambertDigits.Binary.badTypeError (P X) (2 * P X) /
          Doubled.doubleWidth X) := by ring
      _ ≤ _ := hRateX
  have hsecond := hModel 1 (by decide) 0 u hu (dynamicSignedPeriod q X)
    (dynamicSignedPeriod_pos hq X)
    (by
      have hh := hQfour u hu.1
      have hnonneg : (0 : ℝ) ≤ dynamicSignedPeriod q X := Nat.cast_nonneg _
      linarith)
    (hQpow u hu.1) (hcop u)
    (Icc 1 (H X)) hcard (fun b hb => mem_Icc.mp hb)
    (complexPairTest (d.signedPeriodicMark q (P X) (2 * P X) χ T))
    (fun b hb n => complexPairTest_norm _
      (d.norm_signedPeriodicMark_le_one q (P X) (2 * P X) χ T hT) b n)
    (fun b hb => complexPairTest_periodic _
      (d.signedPeriodicMark_periodic q (P X) (2 * P X) χ T) b)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hfirst hsecond).trans (by linarith))

end LambertDigits.NumberFields.Binary.Law
