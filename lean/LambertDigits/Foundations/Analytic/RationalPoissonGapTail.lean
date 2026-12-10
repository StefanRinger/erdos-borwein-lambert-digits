import LambertDigits.Foundations.Analytic.PoissonTailTwoBounds
import LambertDigits.Partial.RationalPeriodicKernel

/-!
# The absolute two-sided rational Poisson kernel tail

The actual difference-Poisson expectations are bounded first on every
finite signed gap set. The central deterministic kernel bound and the
global grid bound then give the printed rate. Summability and the full
integer tail follow from these finite bounds.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Partial
open scoped Classical Topology BigOperators

namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:res-kernel-gap-tail (Equation C.13), exact decomposition
of a real absolutely summable integer series into its centre and two tails. -/
theorem realIntegerSymmetricTsum {f : ℤ → ℝ} (hf : Summable f) (K : ℕ) :
    (∑' k : ℤ, f k) =
      (f 0 + ∑ b ∈ Icc 1 K, (f (b : ℤ) + f (-(b : ℤ)))) +
        ∑' n : ℕ, (f ((K + n + 1 : ℕ) : ℤ) + f (-((K + n + 1 : ℕ) : ℤ))) := by
  have hn : Summable (fun n : ℕ => f (n : ℤ)) :=
    hf.comp_injective (fun a b hab => by exact_mod_cast hab)
  have hp : Summable (fun n : ℕ => f ((n : ℤ) + 1)) :=
    hf.comp_injective (fun a b hab => by
      have hh : (a : ℤ) = b := add_right_cancel hab
      exact_mod_cast hh)
  have hm : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    hf.comp_injective (fun a b hab => by
      have hh : (a : ℤ) = b := add_right_cancel (neg_injective hab)
      exact_mod_cast hh)
  let g : ℕ → ℝ := fun n => f ((n : ℤ) + 1) + f (-((n : ℤ) + 1))
  have hg : Summable g := hp.add hm
  have hstart : (∑' k : ℤ, f k) = f 0 + ∑' n : ℕ, g n := by
    rw [tsum_of_nat_of_neg_add_one hn hm, hn.tsum_eq_zero_add]
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    rw [add_assoc, ← hp.tsum_add hm]
  have hfinite : (∑ n ∈ range K, g n) =
      ∑ b ∈ Icc 1 K, (f (b : ℤ) + f (-(b : ℤ))) := by
    rw [LambertDigits.Arithmetic.Model.sum_Icc_one_eq_range_add_one]
    apply sum_congr rfl
    intro n hn
    simp only [g, Nat.cast_add, Nat.cast_one]
  have htail : (∑' n : ℕ, g (n + K)) =
      ∑' n : ℕ, (f ((K + n + 1 : ℕ) : ℤ) + f (-((K + n + 1 : ℕ) : ℤ))) := by
    apply tsum_congr
    intro n
    simp only [g, Nat.cast_add, Nat.cast_one]
    rw [add_comm (n : ℤ) (K : ℤ)]
  calc
    _ = f 0 + ∑' n : ℕ, g n := hstart
    _ = (f 0 + ∑ n ∈ range K, g n) + ∑' n : ℕ, g (n + K) := by
      rw [← hg.sum_add_tsum_nat_add K, add_assoc]
    _ = _ := by rw [hfinite, htail]

/-- Paper: eq:res-kernel-gap-tail (Equation C.13), the whole integer
absolute kernel tail equals the existing explicit positive/negative tail. -/
theorem rationalKernelTailIntegerSum {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {L : ℝ} (hL : 1 ≤ L) (J : ℤ) (H : ℕ) :
    (∑' b : ℤ, if H < b.natAbs then
      ‖kernel L ((J : ℝ) - (r : ℝ) * b / t)‖ else 0) =
      ∑' n : ℕ, rationalKernelTailTerm r t L (J : ℝ) H n := by
  obtain ⟨Cg, _hCg, hgrid⟩ := rationalKernelNormSumBound
  have hfull : Summable (fun b : ℤ =>
      ‖kernel L ((J : ℝ) - (r : ℝ) * b / t)‖) :=
    summable_of_sum_le (fun b => norm_nonneg _)
      (fun S => hgrid r t hr ht L hL S J)
  let f : ℤ → ℝ := fun b => if H < b.natAbs then
      ‖kernel L ((J : ℝ) - (r : ℝ) * b / t)‖ else 0
  have hf : Summable f := by
    apply (hfull.indicator {b : ℤ | H < b.natAbs}).congr
    intro b
    simp only [Set.indicator_apply, Set.mem_setOf_eq, f]
  change (∑' b : ℤ, f b) = _
  rw [realIntegerSymmetricTsum hf H]
  have hzero : f 0 = 0 := by simp [f]
  have hmid : (∑ b ∈ Icc 1 H, (f (b : ℤ) + f (-(b : ℤ)))) = 0 := by
    apply sum_eq_zero
    intro b hb
    have hbH : b ≤ H := (mem_Icc.mp hb).2
    simp [f, not_lt.mpr hbH]
  rw [hzero, hmid, zero_add, zero_add]
  apply tsum_congr
  intro n
  have hn : H < H + n + 1 := by omega
  simp only [f, Int.natAbs_neg, Int.natAbs_natCast, if_pos hn,
    rationalKernelTailTerm, Int.cast_natCast, Int.cast_neg,
    mul_neg, neg_div, sub_neg_eq_add]

/-- Paper: eq:res-kernel-gap-tail (Equation C.13), every finite signed
gap set outside H has the same deterministic central tail bound. -/
theorem rationalKernelTailFiniteBound {r t : ℕ} (hr : 0 < r) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ H : ℕ, 1 ≤ H → ∀ J : ℤ,
      |(J : ℝ)| ≤ ((r : ℝ) / t) * H / 2 → ∀ S : Finset ℤ,
      (∀ b ∈ S, H < b.natAbs) →
        (∑ b ∈ S, ‖kernel L ((J : ℝ) - (r : ℝ) * b / t)‖) ≤
          C * L / (H : ℝ) := by
  obtain ⟨C, hC, htail⟩ := rationalKernelTailBound hr ht
  obtain ⟨Cg, _hCg, hgrid⟩ := rationalKernelNormSumBound
  refine ⟨C, hC, ?_⟩
  intro L hL H hH J hJ S hS
  have hfull : Summable (fun b : ℤ =>
      ‖kernel L ((J : ℝ) - (r : ℝ) * b / t)‖) :=
    summable_of_sum_le (fun b => norm_nonneg _)
      (fun T => hgrid r t hr ht L hL T J)
  let f : ℤ → ℝ := fun b => if H < b.natAbs then
      ‖kernel L ((J : ℝ) - (r : ℝ) * b / t)‖ else 0
  have hf : Summable f := by
    apply (hfull.indicator {b : ℤ | H < b.natAbs}).congr
    intro b
    simp only [Set.indicator_apply, Set.mem_setOf_eq, f]
  calc
    _ = ∑ b ∈ S, f b := by
      apply sum_congr rfl
      intro b hb
      simp only [f, if_pos (hS b hb)]
    _ ≤ ∑' b : ℤ, f b := hf.sum_le_tsum S (fun b _hb => by
      dsimp only [f]
      split_ifs <;> positivity)
    _ = ∑' n : ℕ, rationalKernelTailTerm r t L (J : ℝ) H n :=
      rationalKernelTailIntegerSum hr ht hL J H
    _ ≤ C * L / (H : ℝ) := (htail L (by linarith) H hH J hJ).2

/-- Paper: eq:res-kernel-gap-tail (Equation C.13), the actual Poisson
expectations have a uniform absolute finite tail bound for every nonnegative mean. -/
theorem rationalPoissonGapTailFiniteBound {r t : ℕ} (hr : 0 < r) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : ℝ, 0 ≤ μ → ∀ L : ℝ, 1 ≤ L →
      ∀ H : ℕ, 1 ≤ H → ∀ S : Finset ℤ, (∀ b ∈ S, H < b.natAbs) →
        (∑ b ∈ S, ‖poissonDifferenceMean μ
          (fun J => kernel L ((J : ℝ) - (r : ℝ) * b / t))‖) ≤
            C * (μ / (H : ℝ)^2 + L / H) := by
  obtain ⟨Ct, hCt, hcentral⟩ := rationalKernelTailFiniteBound hr ht
  obtain ⟨Cg, hCg, hgrid⟩ := rationalKernelNormSumBound
  obtain ⟨C₀, _hC₀, hpoint⟩ := kernel_uniform_bound
  let α : ℝ := (r : ℝ) / t
  let B : ℝ := (t : ℝ) * Cg
  let D : ℝ := 8 * B / α^2
  have hα : 0 < α := by dsimp only [α]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨Ct + D, lt_of_lt_of_le hCt (le_add_of_nonneg_right hD), ?_⟩
  intro μ hμ L hL H hH S hS
  have hLp : 0 < L := by linarith
  have hHp : 0 < (H : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hH)
  have hh := poissonFiniteNormSumTwoBounds (h := α * H / 2)
    (a := Ct * L / (H : ℝ)) (B := B) hμ (by positivity) hB S
    (fun b J => kernel L ((J : ℝ) - (r : ℝ) * b / t))
    (fun _ => C₀ / L) (fun _ _ _ => hpoint L hLp _)
    (fun J => hgrid r t hr ht L hL S J)
    (fun J hJ => hcentral L hL H hH J hJ S hS)
  have htail := poisson_difference_tail_half_le hμ (show 0 < α * H by positivity)
  have hp : 0 ≤ μ / (H : ℝ)^2 := by positivity
  have hq : 0 ≤ L / (H : ℝ) := by positivity
  calc
    _ ≤ Ct * L / (H : ℝ) + B * poissonDifferenceTail μ (α * H / 2) := hh
    _ ≤ Ct * L / (H : ℝ) + B * (8 * μ / (α * H)^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left htail hB)
    _ = Ct * (L / (H : ℝ)) + D * (μ / (H : ℝ)^2) := by
      dsimp only [D]
      field_simp [hα.ne', hHp.ne']
    _ ≤ (Ct + D) * (μ / (H : ℝ)^2 + L / H) := by
      nlinarith [mul_nonneg hCt.le hp, mul_nonneg hD hq]

/-- Paper: eq:res-kernel-gap-tail (Equation C.13), the literal absolutely
summable unweighted two-sided expectation tail, with the printed rate. -/
theorem rationalPoissonGapTailBound {r t : ℕ} (hr : 0 < r) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : ℝ, 0 ≤ μ → ∀ L : ℝ, 1 ≤ L →
      ∀ H : ℕ, 1 ≤ H →
      Summable (fun b : ℤ => if H < b.natAbs then
        ‖poissonDifferenceMean μ
          (fun J => kernel L ((J : ℝ) - (r : ℝ) * b / t))‖ else 0) ∧
      (∑' b : ℤ, if H < b.natAbs then
        ‖poissonDifferenceMean μ
          (fun J => kernel L ((J : ℝ) - (r : ℝ) * b / t))‖ else 0) ≤
        C * (μ / (H : ℝ)^2 + L / H) := by
  obtain ⟨C, hC, hfinite⟩ := rationalPoissonGapTailFiniteBound hr ht
  refine ⟨C, hC, ?_⟩
  intro μ hμ L hL H hH
  let f : ℤ → ℝ := fun b => if H < b.natAbs then
      ‖poissonDifferenceMean μ
        (fun J => kernel L ((J : ℝ) - (r : ℝ) * b / t))‖ else 0
  have hnonneg : 0 ≤ f := by intro b; dsimp only [f]; split_ifs <;> positivity
  have hbound (S : Finset ℤ) :
      (∑ b ∈ S, f b) ≤ C * (μ / (H : ℝ)^2 + L / H) := by
    have hh := hfinite μ hμ L hL H hH
      (S.filter (fun b => H < b.natAbs))
      (fun b hb => (mem_filter.mp hb).2)
    simpa only [sum_filter, f] using hh
  exact ⟨summable_of_sum_le hnonneg hbound, Real.tsum_le_of_sum_le hnonneg hbound⟩

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.realIntegerSymmetricTsum
#print axioms LambertDigits.Foundations.Analytic.rationalKernelTailIntegerSum
#print axioms LambertDigits.Foundations.Analytic.rationalKernelTailFiniteBound
#print axioms LambertDigits.Foundations.Analytic.rationalPoissonGapTailFiniteBound
#print axioms LambertDigits.Foundations.Analytic.rationalPoissonGapTailBound
