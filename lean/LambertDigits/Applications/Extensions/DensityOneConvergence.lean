import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A common density-one set for a Cesaro-zero sequence. -/
noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators
namespace LambertDigits.Applications.Extensions

/-- Paper: cor:quadratic-reciprocals (Corollary 9.16), the literal
single density-one set in the positive-sign pair-orbit conclusion.
-/
theorem densityOneSetOfCesaroZero (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hmean : Tendsto (fun N : ℕ => (∑ n ∈ range N, a n) / N) atTop (𝓝 0)) :
    ∃ S : Set ℕ,
      Tendsto (fun N : ℕ => (((range N).filter (fun n => n ∈ S)).card : ℝ) / N)
        atTop (𝓝 1) ∧
      Tendsto a (atTop ⊓ 𝓟 S) (𝓝 0) := by
  have hcut : ∀ k : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      (∑ n ∈ range N, a n) / N ≤ 1 / ((k : ℝ) + 1)^2 := by
    intro k
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (hmean.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)^2)))
    exact ⟨M, fun N hN => (hM N hN).le⟩
  choose cutoff hcutoff using hcut
  let w : ℕ → ℕ := fun N => Nat.findGreatest (fun k => cutoff k ≤ N) N
  have hwmono : Monotone w := by
    intro m n hmn
    exact Nat.findGreatest_mono (fun k hk => hk.trans hmn) hmn
  have hwtop : Tendsto w atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (max k (cutoff k))] with N hN
    exact Nat.le_findGreatest ((le_max_left _ _).trans hN) ((le_max_right _ _).trans hN)
  have hwR : Tendsto (fun N => (w N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hwtop
  have hrate : Tendsto (fun N => 1 / ((w N : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) hwR)
  have hweighted : Tendsto (fun N : ℕ =>
      (w N : ℝ) * ((∑ n ∈ range N, a n) / N)) atTop (𝓝 0) := by
    apply squeeze_zero'
      (Eventually.of_forall fun N => mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (sum_nonneg fun n hn => ha n) (Nat.cast_nonneg _)))
      ?_ hrate
    filter_upwards [eventually_ge_atTop (cutoff 0)] with N hN
    have hs : cutoff (w N) ≤ N :=
      Nat.findGreatest_spec (P := fun k => cutoff k ≤ N) (m := 0) (Nat.zero_le N) hN
    have hb := mul_le_mul_of_nonneg_left (hcutoff (w N) N hs) (Nat.cast_nonneg (w N) : (0 : ℝ) ≤ w N)
    refine hb.trans ?_
    have hp : (0 : ℝ) < (w N : ℝ) + 1 := by positivity
    calc
      (w N : ℝ) * (1 / ((w N : ℝ) + 1)^2) =
          (w N : ℝ) / ((w N : ℝ) + 1)^2 := by ring
      _ ≤ ((w N : ℝ) + 1) / ((w N : ℝ) + 1)^2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = 1 / ((w N : ℝ) + 1) := by field_simp
  let B : Set ℕ := {n | 1 ≤ (w n : ℝ) * a n}
  let bad (N : ℕ) : ℝ := (((range N).filter (fun n => n ∈ B)).card : ℝ) / N
  have hbadle (N : ℕ) : bad N ≤
      (w N : ℝ) * ((∑ n ∈ range N, a n) / N) := by
    dsimp [bad]
    rw [Finset.natCast_card_filter]
    calc
      _ ≤ (∑ n ∈ range N, (w N : ℝ) * a n) / N := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
        apply sum_le_sum
        intro n hn
        split_ifs with hB
        · exact hB.trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast hwmono (mem_range.mp hn).le) (ha n))
        · exact mul_nonneg (Nat.cast_nonneg _) (ha n)
      _ = _ := by rw [← mul_sum]; ring
  have hbad : Tendsto bad atTop (𝓝 0) :=
    squeeze_zero (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hbadle hweighted
  refine ⟨Bᶜ, ?_, ?_⟩
  · have hh : Tendsto (fun N => 1 - bad N) atTop (𝓝 (1 - 0 : ℝ)) :=
      tendsto_const_nhds.sub hbad
    simp only [sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hc := card_filter_add_card_filter_not (s := range N) (fun n => n ∈ B)
    have hcR : (((range N).filter (fun n => n ∈ B)).card : ℝ) +
        (((range N).filter (fun n => n ∉ B)).card : ℝ) = N := by
      exact_mod_cast (by simpa using hc)
    have htarget : 1 - bad N =
        (((range N).filter (fun n => n ∉ B)).card : ℝ) / N := by
      dsimp [bad]
      apply (eq_div_iff hn0).2
      field_simp
      linarith
    convert htarget using 1 <;> congr
  · apply Metric.tendsto_nhds.2
    intro ε hε
    apply eventually_inf_principal.2
    have hi : Tendsto (fun N => (w N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hwR
    filter_upwards [hwR.eventually_ge_atTop 1,
      hi.eventually (gt_mem_nhds hε)] with n hwn hinv hnS
    have hp : (0 : ℝ) < w n := by linarith
    have hsmall : (w n : ℝ) * a n < 1 := lt_of_not_ge hnS
    have haε : a n < ε :=
      ((lt_div_iff₀ hp).2 (by simpa only [mul_comm] using hsmall)).trans
        (by simpa only [one_div] using hinv)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (ha n)] using haε

end LambertDigits.Applications.Extensions
#print axioms LambertDigits.Applications.Extensions.densityOneSetOfCesaroZero
