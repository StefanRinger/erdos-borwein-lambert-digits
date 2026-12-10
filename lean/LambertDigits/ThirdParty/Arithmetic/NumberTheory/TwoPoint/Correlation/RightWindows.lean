/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.ShortIntervals.MRTShortSubdivision
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.WeightedShiftRight
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIBasic

namespace LambertDigits.Correlation.Construction

open Finset MeasureTheory
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- Shifting a sum of nonnegative values bounded by B costs at most sB.
No enlargement of the original sum is needed. -/
theorem completion_nonnegative_prefix_shift_le (F : ℕ → ℝ) (N s : ℕ) (B : ℝ)
    (hF0 : ∀ n, 0 ≤ F n) (hF1 : ∀ n, F n ≤ B) :
    (∑ v ∈ range N, F (v + s)) ≤ (∑ v ∈ range N, F v) + (s : ℝ) * B := by
  have hsplit : (∑ v ∈ range N, F v) + (∑ v ∈ range s, F (v + N)) =
      (∑ v ∈ range s, F v) + (∑ v ∈ range N, F (v + s)) := by
    have h₁ := Finset.sum_range_add F N s
    have h₂ := Finset.sum_range_add F s N
    rw [Nat.add_comm N s] at h₁
    simpa only [Nat.add_comm] using h₁.symm.trans h₂
  have htail : (∑ v ∈ range s, F (v + N)) ≤ (s : ℝ) * B := by
    calc
      _ ≤ ∑ _v ∈ range s, B := sum_le_sum (fun v _ => hF1 _)
      _ = _ := by simp
  have hhead : 0 ≤ ∑ v ∈ range s, F v := sum_nonneg (fun v _ => hF0 v)
  linarith

/-- The unit phase between blocks disappears before taking the norm.
Only windows of length D on the unchanged original prefix are needed. -/
theorem completion_shortWindow_sum_mul (g : ℕ → ℂ) (hg : OneBounded g)
    (D r N : ℕ) (α K : ℝ)
    (hshort : (∑ v ∈ range N, ‖shortWindowSum g D α (v + 1)‖) ≤ K) :
    (∑ v ∈ range N, ‖shortWindowSum g (r * D) α (v + 1)‖) ≤
      (r : ℝ) * K + (r : ℝ) ^ 2 * (D : ℝ) ^ 2 := by
  have hshort' : (∑ v ∈ range N, ‖shortExponentialSum g D α (v + 1 : ℕ)‖) ≤ K := by
    simpa only [norm_shortExponentialSum_eq_window] using hshort
  have hblock (j : ℕ) (hj : j ∈ range r) :
      (∑ v ∈ range N, ‖shortExponentialSum g D α (v + 1 + j * D : ℕ)‖) ≤
        K + (r : ℝ) * (D : ℝ) ^ 2 := by
    have hshift := completion_nonnegative_prefix_shift_le
      (fun v => ‖shortExponentialSum g D α (v + 1 : ℕ)‖) N (j * D) D
      (fun _ => norm_nonneg _) (fun v => minor_arc_short_sum_trivial g hg D (v + 1) α)
    have hjr : (j : ℝ) ≤ r := by exact_mod_cast (mem_range.mp hj).le
    have hcost : ((j * D : ℕ) : ℝ) * D ≤ (r : ℝ) * (D : ℝ) ^ 2 := by
      rw [Nat.cast_mul]
      nlinarith [mul_le_mul_of_nonneg_right hjr (sq_nonneg (D : ℝ))]
    have hshift' : (∑ v ∈ range N, ‖shortExponentialSum g D α (v + 1 + j * D : ℕ)‖) ≤
        (∑ v ∈ range N, ‖shortExponentialSum g D α (v + 1 : ℕ)‖) +
          ((j * D : ℕ) : ℝ) * D := by
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hshift
    linarith
  calc
    _ = ∑ v ∈ range N, ‖shortExponentialSum g (r * D) α (v + 1 : ℕ)‖ := by
      simp only [norm_shortExponentialSum_eq_window]
    _ ≤ ∑ v ∈ range N, ∑ j ∈ range r,
        ‖shortExponentialSum g D α (v + 1 + j * D : ℕ)‖ := by
      apply sum_le_sum
      intro v _
      rw [mrt_short_sum_blocks]
      exact norm_sum_le _ _
    _ = ∑ j ∈ range r, ∑ v ∈ range N,
        ‖shortExponentialSum g D α (v + 1 + j * D : ℕ)‖ := sum_comm
    _ ≤ ∑ _j ∈ range r, (K + (r : ℝ) * (D : ℝ) ^ 2) := sum_le_sum hblock
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- Circle frequencies and inverse Fourier phases leave
the same D-block comparison unchanged. -/
theorem completion_backwardWindow_sum_mul (g : ℕ → ℂ) (hg : OneBounded g)
    (D r N : ℕ) (K : ℝ)
    (hshort : ∀ α : ℝ, (∑ v ∈ range N, ‖shortWindowSum g D α (v + 1)‖) ≤ K)
    (θ : AddCircle (1 : ℝ)) :
    (∑ v ∈ range N, ‖backwardWindowPolynomial g (r * D) (v + 1) θ‖) ≤
      (r : ℝ) * K + (r : ℝ) ^ 2 * (D : ℝ) ^ 2 := by
  obtain ⟨α, hα⟩ := QuotientAddGroup.mk_surjective (-θ)
  have he (v : ℕ) : backwardWindowPolynomial g (r * D) (v + 1) θ =
      shortWindowSum g (r * D) α (v + 1) := by
    rw [backwardWindowPolynomial_eq_forward_neg, ← hα, forwardWindowPolynomial_at_real]
  simp_rw [he]
  exact completion_shortWindow_sum_mul g hg D r N α K (hshort α)

/-- The precise short-interval input: neither rD nor Y+rD must lie in
the short-interval window; only D and Y occur in the hypotheses. -/
theorem completion_si_backward_window_sum {g : ℕ → ℂ} (hg : OneBounded g)
    {B₀ L x η : ℝ} (hsi : ShortIntervalCondition B₀ L x η g)
    (D r : ℕ) (Y : ℝ)
    (hDlo : Real.exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (D : ℝ))
    (hDhi : (D : ℝ) ≤ Real.exp (2 * L))
    (hYlo : x * Real.exp (-η) ≤ Y) (hYhi : Y ≤ x * Real.exp (2 * L))
    (θ : AddCircle (1 : ℝ)) :
    (∑ v ∈ range ⌊Y⌋₊, ‖backwardWindowPolynomial g (r * D) (v + 1) θ‖) ≤
      (r : ℝ) * (B₀ * Y * (D : ℝ) * L ^ (-4 / 5 : ℝ)) +
        (r : ℝ) ^ 2 * (D : ℝ) ^ 2 := by
  exact completion_backwardWindow_sum_mul g hg D r ⌊Y⌋₊ _
    (fun α => hsi D hDlo hDhi Y hYlo hYhi α) θ

/-- The right Fourier bound using only a short-interval input
for the short length D. -/
theorem completion_rough_shift_average_bound_right_short (f g : ℕ → ℂ)
    (hf : OneBounded f) (hg : OneBounded g) (Z : Finset ℕ) (c : ℕ → ℂ)
    (D h Y : ℕ) (hD : 0 < D) (hY : 0 < Y) (hZ : ∀ z ∈ Z, z ≤ 2 * D)
    (ε U V K : ℝ) (hε : 0 < ε) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hB : ∀ θ, ‖weightedRoughFourier Z c h θ‖ ≤ U)
    (hV : (∫ θ, ‖weightedRoughFourier Z c h θ‖ ^ 4
      ∂AddCircle.haarAddCircle) ≤ V)
    (hshort : ∀ α : ℝ, (∑ v ∈ range Y, ‖shortWindowSum g D α (v + 1)‖) ≤ K) :
    let r : ℝ := 2 * (h : ℝ) + 1
    ‖weightedRoughShiftAverage f g Z c h Y‖ ≤
      2 * (D : ℝ) / Y * (∑ z ∈ Z, ‖c z / (z : ℂ)‖) +
      (ε * ((Y : ℝ) * (Real.sqrt D * Real.sqrt ((2 * h + 1) * D))) +
        (U * D * (r * K + r ^ 2 * (D : ℝ) ^ 2) / ε ^ 4) * V) /
          ((Y : ℝ) * D) := by
  dsimp only
  apply weighted_rough_shift_average_bound_right f g hf hg Z c D h Y hD hY hZ
    ε U V ((2 * (h : ℝ) + 1) * K + (2 * (h : ℝ) + 1) ^ 2 * (D : ℝ) ^ 2)
    hε hU (by positivity) hB hV
  intro θ
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    completion_backwardWindow_sum_mul g hg D (2 * h + 1) Y K hshort θ

end LambertDigits.Correlation.Construction
