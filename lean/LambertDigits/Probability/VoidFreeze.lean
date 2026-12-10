import LambertDigits.Probability.VoidProcess
import LambertDigits.Probability.VoidPathAnalysis

/-!
# Both freezing errors

The pointwise inequality holds on positive terminal density. It pays
for a threshold event with log L / log B and for a high-rate event
with its predictable indicator. The later expectation therefore uses L_i.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability
namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

def highRate (s : S) (a : Fin J) (i : Fin k) (x : path J k) : ℝ :=
  if (1 / 2 : ℝ) < F.p s i x a then 1 else 0

theorem high_rate_nonneg (s : S) (a : Fin J) (i : Fin k) (x : path J k) :
    0 ≤ F.highRate s a i x := by unfold highRate; split_ifs <;> norm_num

theorem high_rate_predictable (s : S) (a : Fin J) (i : Fin k) :
    predictable i.val (F.highRate s a i) :=
  (F.p_predictable s i a).comp (fun v => if (1 / 2 : ℝ) < v then (1 : ℝ) else 0)

theorem high_rate_le_square (s : S) (a : Fin J) (i : Fin k) (x : path J k) :
    F.highRate s a i x ≤ 4 * (F.p s i x a) ^ 2 := by
  unfold highRate
  split_ifs with h
  · nlinarith [sq_nonneg (F.p s i x a - 1 / 2)]
  · positivity

theorem l_high_rate_le {B : ℝ} (hB : 1 ≤ B)
    (s : S) (a : Fin J) (i : Fin k) (x : path J k) :
    F.L B s a i.val x * F.highRate s a i x ≤ 8 * B * (F.p s i x a) ^ 2 := by
  calc
    F.L B s a i.val x * F.highRate s a i x ≤ 2 * B * F.highRate s a i x :=
      mul_le_mul_of_nonneg_right (F.L_le hB s a i.val x) (F.high_rate_nonneg s a i x)
    _ ≤ 2 * B * (4 * (F.p s i x a) ^ 2) :=
      mul_le_mul_of_nonneg_left (F.high_rate_le_square s a i x) (by linarith)
    _ = 8 * B * (F.p s i x a) ^ 2 := by ring

theorem sum_hitNat_eq_N (a : Fin J) (x : path J k) :
    ∑ n ∈ Finset.range k, F.hitNat a n x = N x a := by
  rw [Finset.sum_range]
  simp only [hitNat_fin, N]

theorem log_L_nonneg (B : ℝ) (s : S) (a : Fin J) (x : path J k)
    (hL : 0 < F.L B s a k x) : 0 ≤ Real.log (F.L B s a k x) :=
  void_log_density_nonneg B _ _ (fun n => F.pNat_nonneg s a n x)
    (fun n => F.hit_nat_binary a n x) k hL

/-- The pointwise union bound on the support of the new law. -/
theorem void_freeze_pointwise {B : ℝ} (hB : 1 < B)
    (s : S) (a : Fin J) (x : path J k) (hL : 0 < F.L B s a k x) :
    1 ≤ (if N x a = 0 then (1 : ℝ) else 0) +
      Real.log (F.L B s a k x) / Real.log B + ∑ i, F.highRate s a i x := by
  have hlogB : 0 < Real.log B := Real.log_pos hB
  have hlogL : 0 ≤ Real.log (F.L B s a k x) := F.log_L_nonneg B s a x hL
  have hsum : 0 ≤ ∑ i, F.highRate s a i x :=
    Finset.sum_nonneg fun i _ => F.high_rate_nonneg s a i x
  have hdiv : 0 ≤ Real.log (F.L B s a k x) / Real.log B := div_nonneg hlogL hlogB.le
  by_cases hN : N x a = 0
  · simp only [hN, if_true]
    linarith
  · simp only [hN, if_false, zero_add]
    have hNpos : 0 < N x a := lt_of_le_of_ne (N_nonneg x a) (Ne.symm hN)
    have hHit : 0 < ∑ n ∈ Finset.range k, F.hitNat a n x := by
      rw [F.sum_hitNat_eq_N]; exact hNpos
    rcases void_nonempty_implies_freeze B (fun n => F.pNat s a n x)
        (fun n => F.hitNat a n x) (fun n => F.hit_nat_binary a n x) k hL hHit with h | h
    · obtain ⟨n, hn, hthreshold⟩ := h
      have hlog := void_threshold_log B (fun n => F.pNat s a n x)
        (fun n => F.hitNat a n x) (by linarith) hn hthreshold
      have hone : 1 ≤ Real.log (F.L B s a k x) / Real.log B :=
        (le_div_iff₀ hlogB).2 (by simpa only [one_mul, L, densityState] using hlog)
      linarith
    · obtain ⟨n, hn, hp⟩ := h
      let i : Fin k := ⟨n, hn⟩
      have hi : F.highRate s a i x = 1 := by
        have hp' : (1 / 2 : ℝ) < F.p s i x a := by simpa only [pNat, hn, dite_true, i] using hp
        simp only [highRate, if_pos hp']
      have hs := Finset.single_le_sum (fun j _ => F.high_rate_nonneg s a j x)
        (Finset.mem_univ i)
      rw [hi] at hs
      linarith

/-- For testing the high-rate event, the current density is the correct weight. -/
theorem l_terminal_high_rate (B : ℝ) (s : S) (a : Fin J) (i : Fin k) :
    expectation (F.P s) (fun x => F.L B s a k x * F.highRate s a i x) =
      expectation (F.P s) (fun x => F.L B s a i.val x * F.highRate s a i x) := by
  simpa only [mul_comm] using F.L_terminal_test B s a i.val i.isLt.le
    (F.highRate s a i) (F.high_rate_predictable s a i)

/-- The second freezing mechanism costs at most eight B times the conditional square sum. -/
theorem high_rate_cost_at {B : ℝ} (hB : 1 ≤ B) (s : S) :
    (∑ a, ∑ i, expectation (F.P s) (fun x => F.L B s a k x * F.highRate s a i x)) ≤
      8 * B * F.s2At s := by
  calc
    (∑ a, ∑ i, expectation (F.P s) (fun x => F.L B s a k x * F.highRate s a i x)) =
        ∑ a, ∑ i, expectation (F.P s) (fun x => F.L B s a i.val x * F.highRate s a i x) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_congr rfl fun i _ => F.l_terminal_high_rate B s a i
    _ ≤ ∑ a, ∑ i, expectation (F.P s) (fun x => 8 * B * (F.p s i x a) ^ 2) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro i _
      exact expectation_mono (F.P_nonneg s) (F.l_high_rate_le hB s a i)
    _ = 8 * B * F.s2At s := by
      simp only [s2At, expectation_sum, expectation_const_mul, Finset.mul_sum]

end ReadField
end LambertDigits.Probability
