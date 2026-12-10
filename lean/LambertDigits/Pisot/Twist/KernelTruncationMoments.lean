import LambertDigits.Pisot.Twist.KernelTruncationData

/-!
# First moments of the twisted common-cut error

The source law, the set of dilations, and every scale are unchanged. A fixed
bound K for the multiplier changes the coefficient constant C to K*C in
the existing bilateral kernel estimate.
-/

noncomputable section

open Finset Filter MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Twist

theorem zeroExtendedCoefficient_twist_abs_le (χ : ℤ → ℤ) (u : ℕ → ℤ)
    {K : ℝ} (hχbound : ∀ z : ℤ, |(χ z : ℝ)| ≤ K) (z : ℤ) :
    |zeroExtendedCoefficient (fun n => ((χ (n : ℤ) * u n : ℤ) : ℝ)) z| ≤
      K * |zeroExtendedCoefficient (fun n => (u n : ℝ)) z| := by
  by_cases hz : 0 < z
  · simp only [zeroExtendedCoefficient, if_pos hz, Int.cast_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hχbound z.toNat) (abs_nonneg _)
  · simp only [zeroExtendedCoefficient, if_neg hz, abs_zero, mul_zero, le_refl]

theorem eventually_twist_source_shift_moment_le
    (χ : ℤ → ℤ) {f : ℕ → ℤ} {K C : ℝ}
    (hK : 0 ≤ K) (hχbound : ∀ z : ℤ, |(χ z : ℝ)| ≤ K)
    (hC : 0 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ∀ d : ℕ, 0 < d → d ≤ activeD f Y →
      ∀ j : ℤ, |(j : ℝ)| ≤ activeN f Y →
      ∑ n ∈ LambertDigits.Arithmetic.Model.sample (activeN f Y),
        LambertDigits.Arithmetic.Model.pointMass (activeN f Y) (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)) n *
          |zeroExtendedCoefficient
            (fun m => ((χ (m : ℤ) * LambertDigits.Averages.stronglyAdditiveCompanion f m : ℤ) : ℝ))
            ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j)| ≤
        16 * (K * C) * (activeD f Y : ℝ) * activeMass f Y := by
  filter_upwards [eventually_active_source_shift_moment_le hC hbound hdiv] with Y hmoment
  intro d hd hdD j hj
  calc
    _ ≤ ∑ n ∈ LambertDigits.Arithmetic.Model.sample (activeN f Y),
        LambertDigits.Arithmetic.Model.pointMass (activeN f Y) (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)) n *
          (K * |zeroExtendedCoefficient
            (fun m => (LambertDigits.Averages.stronglyAdditiveCompanion f m : ℝ))
            ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j)|) := by
      apply sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_left
        (zeroExtendedCoefficient_twist_abs_le χ _ hχbound _)
        (LambertDigits.Arithmetic.Model.point_mass_nonneg _ _ _)
    _ = K * ∑ n ∈ LambertDigits.Arithmetic.Model.sample (activeN f Y),
        LambertDigits.Arithmetic.Model.pointMass (activeN f Y) (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)) n *
          |zeroExtendedCoefficient
            (fun m => (LambertDigits.Averages.stronglyAdditiveCompanion f m : ℝ))
            ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + j)| := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      ring
    _ ≤ K * (16 * C * (activeD f Y : ℝ) * activeMass f Y) :=
      mul_le_mul_of_nonneg_left (hmoment d hd hdD j hj) hK
    _ = _ := by ring

/-- M2 for all actual dilations and all positions of the same common cut. -/
theorem eventually_twistTruncationDelta_moment_le {β K C B ρ c : ℝ}
    (hβ : IsPisot β) (χ : ℤ → ℤ) {f : ℕ → ℤ}
    (hK : 0 ≤ K) (hχbound : ∀ z : ℤ, |(χ z : ℝ)| ≤ K)
    (hC : 0 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f)
    (hB : 0 ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hc : 0 < c)
    (hdecay : ∀ j, ‖pisotStableSums hβ j‖ ≤ B * ρ ^ j) :
    ∀ᶠ Y : ℝ in atTop, ∀ d ∈ LambertDigits.Foundations.Entropy.dilations (activeD f Y),
      ∀ k : ℕ, k < activeEll f Y →
      (∑ n ∈ (activeArithmeticSourceSample f Y).s,
        (activeArithmeticSourceSample f Y).w n *
        ∑ i : Fin (pisotDegree β), |twistTruncationDelta hβ χ f c Y n d k i|) ≤
          activeTruncationErrorBound f β (K * C) B ρ c Y := by
  filter_upwards [eventually_activeArithmeticSourceSample hdiv,
    eventually_twist_source_shift_moment_le χ hK hχbound hC hbound hdiv,
    eventually_commonCut_source_bounds hc hdiv, eventually_ge_atTop (1 : ℝ)]
    with Y hS hmoment hsize hY
  intro d hd k hk
  let S := activeArithmeticSourceSample f Y
  let u : ℕ → ℤ := fun n => χ (n : ℤ) * LambertDigits.Averages.stronglyAdditiveCompanion f n
  let A := 16 * (K * C) * (activeD f Y : ℝ) * activeMass f Y
  have hA : 0 ≤ A := by
    have hmass : 0 ≤ activeMass f Y := le_trans (by norm_num) (active_mass_ge_two f Y)
    positivity
  have hN0 : 0 ≤ activeN f Y := (active_n_pos f (by linarith)).le
  have hlinear : ∀ n : ℕ, 1 ≤ n → |(u n : ℝ)| ≤ (K * C) * n :=
    twistStronglyAdditive_linear_bound χ hK hχbound hC hbound
  have hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) (betaSeries β u) :=
    hasSum_betaSeries_of_linear_bound hβ.1 hlinear
  have hm : ∀ n ∈ S.s, LambertDigits.Arithmetic.Model.coverIndex d n ≤ ⌊activeN f Y⌋₊ := by
    intro n hn
    exact hsize.2 d hd n (hS.1 ▸ hn)
  have hplus (j : ℕ) (hj : j < ⌊activeN f Y⌋₊) :
      (∑ n ∈ S.s, S.w n * |(u (LambertDigits.Arithmetic.Model.coverIndex d n + j + 1) : ℝ)|) ≤ A := by
    have hjR : ((j + 1 : ℕ) : ℝ) ≤ activeN f Y :=
      (show ((j + 1 : ℕ) : ℝ) ≤ ⌊activeN f Y⌋₊ from by exact_mod_cast hj).trans
        (Nat.floor_le hN0)
    have h := hmoment d (LambertDigits.Foundations.Entropy.dilatation_pos hd) (LambertDigits.Foundations.Entropy.dilatation_le hd)
      ((j + 1 : ℕ) : ℤ) (by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (j + 1))]
        exact hjR)
    change _ ≤ A at h
    rw [show S.s = LambertDigits.Arithmetic.Model.sample (activeN f Y) from hS.1,
      show S.w = LambertDigits.Arithmetic.Model.pointMass (activeN f Y)
        (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)) from hS.2]
    convert h using 1
    apply sum_congr rfl
    intro n _
    congr 2
    have heq : (LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) + ((j + 1 : ℕ) : ℤ) =
        ((LambertDigits.Arithmetic.Model.coverIndex d n + j + 1 : ℕ) : ℤ) := by omega
    rw [heq, zeroExtendedCoefficient_nat _ (by omega)]
  have hminus (j : ℕ) (hj : j < ⌊activeN f Y⌋₊) :
      (∑ n ∈ S.s, S.w n *
        |zeroExtendedCoefficient (fun m => (u m : ℝ)) ((LambertDigits.Arithmetic.Model.coverIndex d n : ℤ) - j)|) ≤ A := by
    have hjR : (j : ℝ) ≤ activeN f Y :=
      (show (j : ℝ) ≤ ⌊activeN f Y⌋₊ from by exact_mod_cast hj.le).trans (Nat.floor_le hN0)
    have h := hmoment d (LambertDigits.Foundations.Entropy.dilatation_pos hd) (LambertDigits.Foundations.Entropy.dilatation_le hd)
      (-(j : ℤ)) (by simpa using hjR)
    simpa only [S, hS.1, hS.2, u, sub_eq_add_neg] using h
  have hnorm := pisot_commonTruncation_moment_le S hβ (mul_nonneg hK hC)
    hA hB hρ0 hρ1 u hs hlinear (LambertDigits.Arithmetic.Model.coverIndex d) hm
    hplus hminus hdecay hk.le hsize.1 (activeH f c Y)
  calc
    _ ≤ (pisotDegree β : ℝ) * ∑ n ∈ S.s, S.w n *
        ‖twistTruncationDelta hβ χ f c Y n d k‖ := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      calc
        _ ≤ S.w n * ((pisotDegree β : ℝ) * ‖twistTruncationDelta hβ χ f c Y n d k‖) :=
          mul_le_mul_of_nonneg_left (coordinateL1_le_dim_norm _) (S.w_nonneg n hn)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.eventually_twist_source_shift_moment_le
#print axioms LambertDigits.Pisot.Twist.eventually_twistTruncationDelta_moment_le
