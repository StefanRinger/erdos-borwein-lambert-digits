import LambertDigits.Divisors.FullUnitLift
import LambertDigits.Divisors.RemainderMoment
import LambertDigits.Divisors.UnitIsolationMoment
import LambertDigits.Divisors.UnitCenterGap

/-! # The finite-unit second comparison

At each fixed residual support index, the upper cutoff first tends to
infinity. Both genuine filter means then disappear, leaving a uniform
positive central gap bounded by a decaying off-centre moment.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `thm:pisot-large-divisors`: the second finite-unit comparison
forces a fixed positive circle gap below the residual tail error.
The upper cutoff limit is taken before the residual index is varied. -/
theorem unit_comparison_gap_bound {β α : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α)
    (hS : LambertDigits.Thin.HasSparseSupport (Function.support c))
    (hinf : (Function.support c).Infinite)
    (χ : ℤ → ℤ) (d : ℕ) (hd : 0 < d) (hχ : Function.Periodic χ (d : ℤ))
    (hχunit : ∀ z : ZMod d, IsUnit z → χ (z.val : ℤ) ≠ 0)
    (hcunit : ∀ a : ℕ, 0 < a → c a ≠ 0 → Nat.Coprime a d)
    {J : ℝ} (hJ : 1 ≤ J) (hχbound : ∀ n : ℤ, |(χ n : ℝ)| ≤ J)
    {Cf : ℝ} (hCf : 0 < Cf)
    (hfilter : ∀ (T b Q : ℕ) [NeZero Q] (j : ℤ), 1 ≤ T → 0 < b → d*T.factorial ∣ Q →
      LambertDigits.Thin.finiteMean univ (fun u : (ZMod Q)ˣ =>
        ‖(periodicTraceFilter hβ (fun n => χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T n)
          ((((b : ZMod Q)*(u : ZMod Q)).val : ℤ)-j) : UnitAddCircle)‖) ≤
        Cf * ((b : ℝ)+1+(j.natAbs : ℝ)) * (T : ℝ)^(-(1 : ℝ)/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H →
      1 / (4*β*J) ≤ C * ((LambertDigits.Thin.residualMinimum c H-1 : ℕ) : ℝ)^(-(1 : ℝ)/2) *
        (1 + (geometricShift β (J*|(c (LambertDigits.Thin.residualMinimum c H) : ℝ)|) : ℝ)) := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hη : 0 < α/4 := by positivity
  have hη1 : α/4 ≤ 1 := by linarith
  obtain ⟨Ct, hCt, htail⟩ := coupled_units_offcenter_moment_bound
    hα hα1 hc hS hinf χ hχ hJ0 hχbound
  refine ⟨Ct * traceKernelMoment (η := α/4) hβ,
    mul_pos hCt (traceKernelMoment_pos hβ), ?_⟩
  intro H hH
  let b := LambertDigits.Thin.residualMinimum c H
  let M := Nat.lcm d (LambertDigits.Thin.supportLcm c H)
  let l := Nat.gcd b M
  let j := geometricShift β (J*|(c b : ℝ)|)
  let t : ℝ := ((b-1 : ℕ) : ℝ)^(-(1 : ℝ)/2)
  let B : ℝ := Ct*t*traceKernelMoment (η := α/4) hβ * (1+(j : ℝ))
  have hb : 0 < b := LambertDigits.Thin.residualMinimum_pos hinf H
  have hcb : c b ≠ 0 := (LambertDigits.Thin.residualMinimum_mem hinf H).2.1
  have hl : 0 < l := Nat.gcd_pos_of_pos_left M hb
  have hM : 0 < M := Nat.lcm_pos hd (LambertDigits.Thin.supportLcm_pos c H)
  have hbd : Nat.Coprime b d := hcunit b hb hcb
  have hcentre : LambertDigits.Pisot.Geometry.fullDivisorSum c b - LambertDigits.Pisot.Geometry.fullDivisorSum c l = c b :=
    residual_twist_center_difference hinf H d hcunit
  have hmain : ∀ᶠ T : ℕ in atTop,
      1/(4*β*J) ≤
        (Cf*((b : ℝ)+1+(j : ℝ)) + Cf*((l : ℝ)+1+(j : ℝ))) *
          (T : ℝ)^(-(1 : ℝ)/2) + B := by
    filter_upwards [eventually_ge_atTop b] with T hbT
    have hT : 1 ≤ T := (show 1 ≤ b by omega).trans hbT
    let P := d*T.factorial
    let Q := P*M
    have hP : 0 < P := Nat.mul_pos hd (Nat.factorial_pos T)
    letI : NeZero Q := ⟨(Nat.mul_pos hP hM).ne'⟩
    letI : NeZero d := ⟨hd.ne'⟩
    have hPQ : d*T.factorial ∣ Q := dvd_mul_right P M
    have hMQ : M ∣ Q := dvd_mul_left M P
    have hdQ : d ∣ Q := (Nat.dvd_lcm_left d _).trans hMQ
    have hperiod : ∀ a : ℕ, 0 < a → a ≤ T → a ∣ Q := by
      intro a ha haT
      exact (Nat.dvd_factorial ha haT).trans ((dvd_mul_left T.factorial d).trans hPQ)
    obtain ⟨v, hcouple⟩ := exists_finite_unit_coupling hb hM hMQ
    let r : (ZMod Q)ˣ → ℤ := fun w => (((b : ZMod Q)*(w : ZMod Q)).val : ℤ)
    let r' : (ZMod Q)ˣ → ℤ := fun w => (((l : ZMod Q)*((v*w : (ZMod Q)ˣ) : ZMod Q)).val : ℤ)
    let u : ℤ → ℤ := fun n => χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T n
    let D : ℝ := J * ∑ a ∈ Icc 1 T, |(c a : ℝ)|
    have hD : 0 ≤ D := mul_nonneg hJ0.le (sum_nonneg (fun _ _ => abs_nonneg _))
    have hu (n : ℤ) : |(u n : ℝ)| ≤ D := by
      dsimp [u, D]
      rw [Int.cast_mul, abs_mul]
      exact mul_le_mul (hχbound n) (LambertDigits.Pisot.Geometry.abs_periodicDivisorCutoff_real_le c T n) (abs_nonneg _) hJ0.le
    let δ : ℤ → (ZMod Q)ˣ → ℝ := fun h w => ((u (r w+h)-u (r' w+h) : ℤ) : ℝ)
    have hδ (h : ℤ) (w : (ZMod Q)ˣ) : |δ h w| ≤ 2*D := by
      dsimp only [δ]
      rw [Int.cast_sub]
      exact (abs_sub _ _).trans ((add_le_add (hu _) (hu _)).trans_eq (by ring))
    have hmean (h : ℤ) (hh : h ≠ 0) :
        LambertDigits.Thin.finiteMean univ (fun w : (ZMod Q)ˣ => |δ h w|^(α/4)) ≤ (Ct*t)*(h.natAbs : ℝ) := by
      have he := htail H Q T hH hbT hMQ hperiod v hcouple h hh
      change LambertDigits.Thin.finiteMean univ (fun w : (ZMod Q)ˣ => |δ h w|^(α/4)) ≤
        Ct*(h.natAbs : ℝ)*t at he
      exact he.trans_eq (by ring)
    let F : (ZMod Q)ˣ → ℝ := fun w => periodicTraceFilter hβ u (r w-(j : ℤ))
    let G : (ZMod Q)ˣ → ℝ := fun w => periodicTraceFilter hβ u (r' w-(j : ℤ))
    let C0 : (ZMod Q)ˣ → ℝ := fun w => traceKernel hβ (j : ℤ) * ((χ (r w)*c b : ℤ) : ℝ)
    let R0 : (ZMod Q)ˣ → ℝ := fun w => ∑' h : ℤ,
      if h = 0 then 0 else traceKernel hβ (h+(j : ℤ))*δ h w
    have hrem : LambertDigits.Thin.finiteMean univ (fun w : (ZMod Q)ˣ => |R0 w|^(α/4)) ≤ B := by
      simpa only [Int.natAbs_natCast] using finiteMean_traceKernel_remainder_le
        univ hβ hη hη1 (show 0 ≤ Ct*t by positivity) (show 0 ≤ 2*D by positivity)
        δ hδ hmean (j : ℤ)
    have hsplit (w : (ZMod Q)ˣ) : F w-G w = C0 w+R0 w := by
      have he := periodicTraceFilter_difference_split hβ u hD hu (r w) (r' w) (j : ℤ)
      have hc0 : u (r w)-u (r' w) = χ (r w)*c b :=
        coupled_unit_center_difference c χ hb hbT (Nat.dvd_lcm_left d _) hMQ hχ hperiod
          v hcouple hcentre w
      rw [hc0] at he
      exact he
    have hcenter (w : (ZMod Q)ˣ) : 1/(4*β*J) ≤ ‖(C0 w : UnitAddCircle)‖ := by
      have hk : χ (r w) ≠ 0 := unit_center_phase_ne_zero χ hdQ hbd hχ hχunit w
      have he := (unit_center_circle_gap (q := 1) hβ (by omega) hJ hcb hk (hχbound (r w))).2.1
      simpa only [Nat.cast_one, one_mul] using he.le
    have hh := finiteMean_center_circle_le univ (Finset.univ_nonempty) F G C0 R0 hη hη1
      (fun w hw => hsplit w) (fun w hw => hcenter w)
    have hF : LambertDigits.Thin.finiteMean univ (fun w : (ZMod Q)ˣ => ‖(F w : UnitAddCircle)‖) ≤
        Cf*((b : ℝ)+1+(j : ℝ))*(T : ℝ)^(-(1 : ℝ)/2) := by
      simpa only [Int.natAbs_natCast] using hfilter T b Q (j : ℤ) hT hb hPQ
    have hG : LambertDigits.Thin.finiteMean univ (fun w : (ZMod Q)ˣ => ‖(G w : UnitAddCircle)‖) ≤
        Cf*((l : ℝ)+1+(j : ℝ))*(T : ℝ)^(-(1 : ℝ)/2) := by
      have he := finiteMean_units_mul v (fun w : (ZMod Q)ˣ =>
        ‖(periodicTraceFilter hβ u
          ((((l : ZMod Q)*(w : ZMod Q)).val : ℤ)-(j : ℤ)) : UnitAddCircle)‖)
      change LambertDigits.Thin.finiteMean univ (fun w : (ZMod Q)ˣ => ‖(G w : UnitAddCircle)‖) = _ at he
      rw [he]
      simpa only [Int.natAbs_natCast] using hfilter T l Q (j : ℤ) hT hl hPQ
    exact hh.trans ((add_le_add (add_le_add hF hG) hrem).trans_eq (by ring))
  have htend : Tendsto (fun T : ℕ => (T : ℝ)^(-(1 : ℝ)/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
  have hh := ge_of_tendsto
    (show Tendsto (fun T : ℕ =>
        (Cf*((b : ℝ)+1+(j : ℝ))+Cf*((l : ℝ)+1+(j : ℝ)))*(T : ℝ)^(-(1 : ℝ)/2)+B)
        atTop (𝓝 B) from by simpa only [mul_zero, zero_add] using
      (htend.const_mul (Cf*((b : ℝ)+1+(j : ℝ))+Cf*((l : ℝ)+1+(j : ℝ)))).add_const B)
    hmain
  exact hh.trans_eq (by dsimp [B, t, j, b]; ring)

#print axioms unit_comparison_gap_bound

end LambertDigits.Divisors
