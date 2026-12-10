import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Uniform
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Continuity of entropy for finite laws

The averaging step in Theorem compares two moving laws in total variation.
Uniform continuity of `-x log x` on `[0,1]` makes their entropy difference tend to
zero. Together with finite Pinsker, this also proves the equivalence between
maximal finite-block entropy and uniform cylinder probabilities in Theorem.
-/

open Finset Real Filter Topology

namespace LambertDigits.Averages

/-- Entropy is a continuous function of a finite real vector.
-/
theorem continuous_finiteEntropy {α : Type*} [Fintype α] :
    Continuous (finiteEntropy : (α → ℝ) → ℝ) := by
  unfold finiteEntropy
  fun_prop

/-- A uniform epsilon-delta modulus for finite entropy on probability coordinates. It depends only on the alphabet and the requested tolerance.
-/
theorem exists_delta_finiteEntropy {α : Type*} [Fintype α] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p q : α → ℝ, (∀ a, p a ∈ Set.Icc (0 : ℝ) 1) →
      (∀ a, q a ∈ Set.Icc (0 : ℝ) 1) → (∀ a, |p a - q a| ≤ δ) →
        |finiteEntropy p - finiteEntropy q| ≤ ε := by
  let η := ε * log 2 / ((Fintype.card α : ℝ) + 1)
  have hη : 0 < η := by dsimp [η]; exact div_pos (mul_pos hε Sample.log_two_pos') (by positivity)
  have hu : UniformContinuousOn negMulLog (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous continuous_negMulLog.continuousOn
  obtain ⟨δ, hδ, hδimp⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  refine ⟨δ / 2, by positivity, ?_⟩
  intro p q hp hq hclose
  have hcoord (a : α) : |negMulLog (p a) - negMulLog (q a)| ≤ η := by
    have hdist : dist (p a) (q a) < δ := by rw [Real.dist_eq]; linarith [hclose a]
    exact (hδimp (p a) (hp a) (q a) (hq a) hdist).le
  calc |finiteEntropy p - finiteEntropy q|
      = |∑ a, (negMulLog (p a) - negMulLog (q a))| / log 2 := by
        rw [finiteEntropy, finiteEntropy, ← sub_div, ← sum_sub_distrib,
          abs_div, abs_of_pos Sample.log_two_pos']
    _ ≤ (∑ a, |negMulLog (p a) - negMulLog (q a)|) / log 2 :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) Sample.log_two_pos'.le
    _ ≤ ((Fintype.card α : ℝ) * η) / log 2 := by
      apply div_le_div_of_nonneg_right _ Sample.log_two_pos'.le
      simpa only [sum_const, card_univ, nsmul_eq_mul] using
        sum_le_sum (fun a (_ : a ∈ (univ : Finset α)) => hcoord a)
    _ ≤ ε := by
      rw [div_le_iff₀ Sample.log_two_pos']
      dsimp [η]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hε.le Sample.log_two_pos'.le]

/-- The scalar entropy contributions of two moving probabilities approach one
another when their difference tends to zero.
-/
theorem negMulLog_sub_tendsto_zero {ν : Type*} {l : Filter ν} (p q : ν → ℝ)
    (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ n, q n ∈ Set.Icc (0 : ℝ) 1)
    (hclose : Tendsto (fun n => |p n - q n|) l (𝓝 0)) :
    Tendsto (fun n => negMulLog (p n) - negMulLog (q n)) l (𝓝 0) := by
  have hu : UniformContinuousOn negMulLog (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous continuous_negMulLog.continuousOn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδimp⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  have hevent : ∀ᶠ n in l, |p n - q n| < δ := hclose.eventually (gt_mem_nhds hδ)
  filter_upwards [hevent] with n hn
  have h := hδimp (p n) (hp n) (q n) (hq n) (by simpa only [Real.dist_eq] using hn)
  simpa only [Real.dist_eq, sub_zero] using h

/-- `L¹`-close finite laws have asymptotically equal entropy, even when neither law
has a specified limit.
-/
theorem finiteEntropy_sub_tendsto_zero_of_finiteL1 {ν α : Type*} [Fintype α]
    {l : Filter ν} (p q : ν → α → ℝ)
    (hp : ∀ n a, p n a ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ n a, q n a ∈ Set.Icc (0 : ℝ) 1)
    (hclose : Tendsto (fun n => finiteL1 (p n) (q n)) l (𝓝 0)) :
    Tendsto (fun n => finiteEntropy (p n) - finiteEntropy (q n)) l (𝓝 0) := by
  have hcoord (a : α) : Tendsto (fun n => negMulLog (p n a) - negMulLog (q n a)) l (𝓝 0) := by
    apply negMulLog_sub_tendsto_zero (fun n => p n a) (fun n => q n a)
      (fun n => hp n a) (fun n => hq n a)
    exact squeeze_zero (fun n => abs_nonneg _) (fun n => abs_sub_le_finiteL1 (p n) (q n) a)
      hclose
  have hsum : Tendsto (fun n => ∑ a, (negMulLog (p n a) - negMulLog (q n a))) l (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum univ (fun a _ => hcoord a)
  simpa only [sum_sub_distrib, sub_div, zero_div, finiteEntropy] using hsum.div_const (log 2)

/-- Total variation tending to zero also makes the entropy difference tend to
zero for moving finite laws.
-/
theorem finiteEntropy_sub_tendsto_zero_of_finiteTV {ν α : Type*} [Fintype α]
    {l : Filter ν} (p q : ν → α → ℝ)
    (hp : ∀ n a, p n a ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ n a, q n a ∈ Set.Icc (0 : ℝ) 1)
    (hclose : Tendsto (fun n => finiteTV (p n) (q n)) l (𝓝 0)) :
    Tendsto (fun n => finiteEntropy (p n) - finiteEntropy (q n)) l (𝓝 0) := by
  apply finiteEntropy_sub_tendsto_zero_of_finiteL1 p q hp hq
  have h := hclose.mul_const 2
  simpa only [finiteTV, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), zero_mul] using h

/-- The entropy of the uniform finite law is the logarithm of the alphabet size.
-/
theorem finiteEntropy_uniform {α : Type*} [Fintype α] [Nonempty α] :
    finiteEntropy (fun _ : α => 1 / (Fintype.card α : ℝ)) = logb 2 (Fintype.card α) := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hzero : finiteKL (fun _ : α => 1 / (Fintype.card α : ℝ))
      (fun _ => 1 / (Fintype.card α : ℝ)) = 0 := by
    simp only [finiteKL, div_self (one_div_ne_zero hc), log_one, mul_zero, sum_const_zero]
  have h := finiteKL_uniform_eq_entropy_gap (fun _ : α => 1 / (Fintype.card α : ℝ)) sum_uniform
  rw [hzero] at h
  have hz := (mul_eq_zero.mp h.symm).resolve_left Sample.log_two_pos'.ne'
  linarith

namespace Sample

/-- Uniform entropy continuity for any two finite samples and observables on a
fixed finite alphabet. This form permits samples carrying threshold
proof arguments, without defining them below the threshold.
-/
theorem exists_delta_H_of_law_close {ι κ α : Type*} [Fintype α] [DecidableEq α]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (S : LambertDigits.Averages.Sample ι) (Q : LambertDigits.Averages.Sample κ)
      (X : ι → α) (Y : κ → α), (∀ a, |S.law X a - Q.law Y a| ≤ δ) →
        |S.H X - Q.H Y| ≤ ε := by
  obtain ⟨δ, hδ, hcont⟩ := exists_delta_finiteEntropy (α := α) hε
  refine ⟨δ, hδ, ?_⟩
  intro S Q X Y hclose
  rw [S.H_eq_finiteEntropy X, Q.H_eq_finiteEntropy Y]
  exact hcont _ _ (fun a => ⟨S.law_nonneg X a, S.law_le_one X a⟩)
    (fun a => ⟨Q.law_nonneg Y a, Q.law_le_one Y a⟩) hclose

/-- Total-variation-close empirical laws have asymptotically equal entropy. The two underlying finite samples may be different.
-/
theorem H_sub_tendsto_zero_of_finiteTV {ν ι κ α : Type*} [Fintype α] [DecidableEq α]
    {l : Filter ν} (S : ν → LambertDigits.Averages.Sample ι) (Q : ν → LambertDigits.Averages.Sample κ)
    (X : ν → ι → α) (Y : ν → κ → α)
    (hclose : Tendsto (fun n => finiteTV ((S n).law (X n)) ((Q n).law (Y n))) l (𝓝 0)) :
    Tendsto (fun n => (S n).H (X n) - (Q n).H (Y n)) l (𝓝 0) := by
  simp_rw [H_eq_finiteEntropy]
  exact finiteEntropy_sub_tendsto_zero_of_finiteTV _ _
    (fun n a => ⟨(S n).law_nonneg _ a, (S n).law_le_one _ a⟩)
    (fun n a => ⟨(Q n).law_nonneg _ a, (Q n).law_le_one _ a⟩) hclose

/-- Coordinatewise convergence of a finite law gives convergence of its entropy.
-/
theorem H_tendsto_of_law {ν ι α : Type*} [Fintype α] [DecidableEq α]
    {l : Filter ν} (S : ν → LambertDigits.Averages.Sample ι) (X : ν → ι → α) (p : α → ℝ)
    (h : ∀ a, Tendsto (fun n => (S n).law (X n) a) l (𝓝 (p a))) :
    Tendsto (fun n => (S n).H (X n)) l (𝓝 (finiteEntropy p)) := by
  simp_rw [H_eq_finiteEntropy]
  exact continuous_finiteEntropy.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr h)

end Sample

/-- Maximal limiting entropy and uniform word frequencies are equivalent on any
fixed finite alphabet. This justifies the cylinder formulation.
-/
theorem entropy_tendsto_max_iff_law_tendsto_uniform {ν ι α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] {l : Filter ν} (S : ν → Sample ι) (X : ν → ι → α) :
    Tendsto (fun n => (S n).H (X n)) l (𝓝 (logb 2 (Fintype.card α))) ↔
      ∀ a, Tendsto (fun n => (S n).law (X n) a) l (𝓝 (1 / (Fintype.card α : ℝ))) := by
  constructor
  · exact law_tendsto_uniform_of_entropy S X
  · intro h
    simpa only [finiteEntropy_uniform] using Sample.H_tendsto_of_law S X _ h

end LambertDigits.Averages
