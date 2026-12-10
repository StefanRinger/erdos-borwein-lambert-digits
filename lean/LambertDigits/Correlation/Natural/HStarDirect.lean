import LambertDigits.Correlation.Natural.ASCorrelation
import LambertDigits.Correlation.Natural.FrequencyMoments
import LambertDigits.Correlation.Natural.FrequencyRates
import LambertDigits.Correlation.Natural.RootScales
import LambertDigits.Correlation.Natural.LogarithmicTransfer

/-! # The complete logarithmic connection from Correlation alone

The frequency margin missing on smaller root scales is recovered through
32 finite phase differences. Functions stay fixed at each scale during
integration. The already established uniform omega moment controls the
remainder. No change or extra assumption at the Correlation interface is needed.
-/

noncomputable section
open Finset Filter MeasureTheory LambertDigits.Correlation.Logarithmic
open scoped BigOperators Topology Classical

namespace LambertDigits.Correlation.Natural

/-- Correlation implies H* with exactly its original half-threshold.
The frequency boundary is closed by established finite extrapolation.
-/
theorem h_star_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) : LambertDigits.Correlation.Logarithmic.hStar := by
  obtain ⟨a, C, ha, hC, hAS⟩ := half_correlation_from_theorem_as hAS
  intro A hA ε hε
  obtain ⟨X_P, hHalfA⟩ := hAS (A + 1) (by linarith)
  let D₀ : ℝ := 3 * (Nat.factorial 32 : ℝ) * Real.exp 7
  let D : ℝ := (2 * Real.pi) ^ (32 : ℕ) * D₀
  let err : ℝ → ℝ := fun Z =>
    (2 : ℝ) ^ (32 : ℕ) * C *
      Real.exp (-(a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z))) +
        D * (LambertDigits.Collision.lambda Z) ^ (-4 : ℝ)
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hErr : Tendsto (fun Z : ℝ => (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) * err Z)
      atTop (𝓝 0) := by
    have he := (tendsto_lambda_sq_mul_exp_neg_sqrt_half ha).const_mul
      ((2 : ℝ) ^ (32 : ℕ) * C)
    have hp := tendsto_lambda_sq_mul_phase_rest D
    have hs := he.add hp
    simp only [mul_zero, add_zero] at hs
    exact hs.congr (fun Z => by dsimp [err]; ring)
  have hSqrt : Tendsto (fun Z : ℝ => Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z))
      atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (LambertDigits.PrimeInputs.lambda_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have hExp : Tendsto (fun Z : ℝ =>
      Real.exp (-(a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp (hSqrt.const_mul_atTop ha))
  have hShift : Tendsto (fun Z : ℝ =>
      (2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1) *
        Real.exp (-(a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z)))) atTop (𝓝 0) := by
    have hs := ((tendsto_lambda_sq_mul_exp_neg_sqrt_half ha).const_mul (2 : ℝ)).add hExp
    simp only [mul_zero, add_zero] at hs
    exact hs.congr (fun Z => by ring)
  have hev : ∀ᶠ Z : ℝ in atTop,
      ∀ (g₁ g₂ : ℕ → ℂ) (ϑ : ℝ),
        LambertDigits.Correlation.Logarithmic.purePrimeValuePair A Z g₁ g₂ ϑ →
        LambertDigits.Collision.distanceOfIntegers
          ((1 / 2 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ)) ϑ →
        ∀ h : ℕ, 1 ≤ h → h ≤ ⌈2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ)⌉₊ →
          ‖LambertDigits.Correlation.Logarithmic.logCorrelation g₁ g₂ h Z‖ ≤ ε / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) := by
    filter_upwards [eventually_nat_shift_bounds ha,
      LambertDigits.Correlation.Logarithmic.eventually_root_scale_lambda_bounds,
      LambertDigits.PrimeInputs.lambda_tendsto.eventually eventually_fine_phases_bounds,
      eventually_root_scale_ge X_P,
      eventually_shift_le_root_scale,
      eventually_omega_shift_moment_le,
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (2 * (2 : ℝ) ^ A),
      hShift.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hErr.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 6)),
      tendsto_lambda_sq_div_log.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 18)),
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (3 / ε)]
      with Z hNat hWs hFine hMin hShiftU hMoment h2A hsh herror hlogdec hlε
    obtain ⟨hZ1, _hl2, hpowK, hlamK⟩ := hWs
    obtain ⟨hl4, hlogpow, hphasesmall⟩ := hFine
    have hlpos : 0 < LambertDigits.Collision.lambda Z := by linarith
    have hlZ1 : 1 ≤ LambertDigits.Collision.lambda Z := by linarith
    have hlogZ : 0 < Real.log Z := Real.log_pos hZ1
    have hpolyZ : 2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1 ≤ Z := hNat.2.2.1
    have hsh' : 2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1 ≤
        Real.exp (a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z)) := by
      have hexp := Real.exp_pos (a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z))
      rw [Real.exp_neg] at hsh
      have hm := mul_le_mul_of_nonneg_right hsh hexp.le
      rw [mul_assoc, inv_mul_cancel₀ hexp.ne', mul_one, one_mul] at hm
      exact hm
    intro g₁ g₂ ϑ hpair hgap h hh1 hh2
    let K := Nat.clog 2 ⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊
    let g₁' := LambertDigits.Correlation.Logarithmic.extendMultiplicative g₁ (2 * Z) ϑ
    let g₂' := LambertDigits.Correlation.Logarithmic.extendMultiplicative g₂ (2 * Z) (-ϑ)
    have hg₁' : LambertDigits.Collision.OneBoundedMultiplicative g₁' :=
      LambertDigits.Correlation.Logarithmic.extend_multiplicative_one_bounded_multiplicative hpair.1 (2 * Z) ϑ
    have hg₂' : LambertDigits.Collision.OneBoundedMultiplicative g₂' :=
      LambertDigits.Correlation.Logarithmic.extend_multiplicative_one_bounded_multiplicative hpair.2.1 (2 * Z) (-ϑ)
    have hh_real : (h : ℝ) ≤ 2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1 := by
      have hc : (h : ℝ) ≤ (⌈2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ)⌉₊ : ℝ) := by exact_mod_cast hh2
      have hceil := Nat.ceil_lt_add_one
        (by positivity : (0 : ℝ) ≤ 2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ))
      linarith
    have hZh : (⌊Z⌋₊ : ℝ) + (h : ℝ) ≤ 2 * Z := by
      have hfl := Nat.floor_le (by linarith : 0 ≤ Z)
      linarith
    rw [← LambertDigits.Correlation.Logarithmic.log_correlation_extend_eq (ϑ := ϑ) hpair.1 hpair.2.1 (by linarith) hZh]
    have hgap' : LambertDigits.Correlation.Interface.DistanceAtLeast
        ((1 / 2 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ)) ϑ := hgap
    have herr0 : 0 ≤ err Z := by dsimp [err]; positivity
    have hscale : ∀ k < K,
        LambertDigits.Collision.logarithmicMean
          (fun u => ‖LambertDigits.Collision.normalizedCorrelation g₁' g₂' 1 0 (h : ℤ) 0 u‖)
          (LambertDigits.Correlation.Logarithmic.rootScale Z k) ≤ err Z := by
      intro k hk
      let X := LambertDigits.Correlation.Logarithmic.rootScale Z k
      obtain ⟨hlam_lo, hlam_hi⟩ := hlamK k hk
      have hX1 : 1 < X := LambertDigits.Correlation.Logarithmic.one_lt_root_scale hZ1 k
      have hlXpos : 0 < LambertDigits.Collision.lambda X := by linarith
      have hHalf : halfCorrelation (A + 1) X a C := hHalfA X (hMin k hk)
      have hprimeX : LambertDigits.Correlation.Interface.FullyActive (A + 1) X g₁' ϑ := by
        intro p hp hplo _
        have hcut : (LambertDigits.Collision.lambda Z) ^ A ≤ (LambertDigits.Collision.lambda X) ^ (A + 1) := by
          calc
            (LambertDigits.Collision.lambda Z) ^ A ≤ (2 * LambertDigits.Collision.lambda X) ^ A :=
              Real.rpow_le_rpow hlpos.le (by linarith) (by linarith)
            _ = (2 : ℝ) ^ A * (LambertDigits.Collision.lambda X) ^ A :=
              Real.mul_rpow (by norm_num) hlXpos.le
            _ ≤ LambertDigits.Collision.lambda X * (LambertDigits.Collision.lambda X) ^ A :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hlXpos.le A)
            _ = (LambertDigits.Collision.lambda X) ^ (A + 1) := by
              rw [Real.rpow_add hlXpos, Real.rpow_one, mul_comm]
        by_cases hp2Z : (p : ℝ) ≤ 2 * Z
        · dsimp only [g₁']
          rw [LambertDigits.Correlation.Logarithmic.extend_multiplicative_eq_of_le hpair.1 ϑ hp2Z]
          exact (hpair.2.2 p hp (hcut.trans_lt hplo) hp2Z).1
        · exact LambertDigits.Correlation.Logarithmic.extend_multiplicative_prime_gt g₁ hp (lt_of_not_ge hp2Z)
      have hdiff : LambertDigits.Collision.lambda Z - LambertDigits.Collision.lambda X ≤
          (LambertDigits.Collision.lambda Z) ^ (1 / 8 : ℝ) := by
        have hf := lambda_root_scale_ge_fine hZ1 hlZ1 hk
        linarith
      have hbuffer : (1 / 2 : ℝ) * LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ)) ≤
          (1 / 2 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ) +
            (LambertDigits.Collision.lambda Z) ^ (-9 / 8 : ℝ) := by
        simpa only [LambertDigits.Correlation.Interface.lam, LambertDigits.Collision.lambda, neg_div] using
          half_threshold_buffer hlpos hlXpos (by linarith) hlam_hi hdiff
      have hsmall : 2 * ((1 / 2 : ℝ) * LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) +
          32 * (LambertDigits.Collision.lambda Z) ^ (-9 / 8 : ℝ) ≤ 1 := by
        have hr : (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ) ≤
            (LambertDigits.Collision.lambda Z / 2) ^ (-1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        change 2 * ((1 / 2 : ℝ) * (LambertDigits.Collision.lambda X) ^ (-(1 / 4 : ℝ))) +
          32 * (LambertDigits.Collision.lambda Z) ^ (-9 / 8 : ℝ) ≤ 1
        rw [← neg_div]
        linarith
      have hh_exp : (h : ℝ) ≤ Real.exp (a * Real.sqrt (LambertDigits.Correlation.Interface.lam X)) :=
        hh_real.trans (hsh'.trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlam_lo) ha.le)))
      apply logarithmic_mean_le_of_pointwise g₁' g₂' hg₁'.1 hg₂'.1 h hX1 herr0
      intro u hu
      have hu0 : 0 < u := (Real.sqrt_pos.mpr (by linarith : 0 < X)).trans_le hu.1
      have huZ : u ≤ Z := hu.2.trans (LambertDigits.Correlation.Logarithmic.root_scale_le_self hZ1.le k)
      have hhu : (h : ℝ) ≤ u := hh_real.trans ((hShiftU k hk).trans hu.1)
      have hmom : (∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
          (LambertDigits.Arithmetic.Model.omega (n + h) : ℝ) ^ (32 : ℕ)) ≤
            (D₀ * (LambertDigits.Collision.lambda Z) ^ (32 : ℕ)) * u := by
        have hm := hMoment 32 u hu0.le huZ h hhu
        dsimp only [D₀]
        nlinarith only [hm]
      have hc := correlation_narrower_boundary hHalf hC.le hg₁' hg₂' hprimeX hgap'
        (Real.rpow_nonneg hlpos.le (-9 / 8 : ℝ)) hbuffer hsmall hh1 hh_exp
        hu0 hu.1 hu.2 (by positivity : 0 ≤ D₀ * (LambertDigits.Collision.lambda Z) ^ (32 : ℕ)) hmom
      change ‖LambertDigits.Collision.normalizedCorrelation g₁' g₂' 1 0 (h : ℤ) 0 u‖ ≤
        (2 : ℝ) ^ (32 : ℕ) * C * Real.exp (-(a * Real.sqrt (LambertDigits.Collision.lambda X))) +
          (2 * Real.pi * (LambertDigits.Collision.lambda Z) ^ (-9 / 8 : ℝ)) ^ (32 : ℕ) *
            (D₀ * (LambertDigits.Collision.lambda Z) ^ (32 : ℕ)) at hc
      rw [phase_rest_rate hlpos D₀] at hc
      have hmono : Real.exp (-(a * Real.sqrt (LambertDigits.Collision.lambda X))) ≤
          Real.exp (-(a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z))) :=
        Real.exp_le_exp.mpr (neg_le_neg
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlam_lo) ha.le))
      exact hc.trans (add_le_add
        (mul_le_mul_of_nonneg_left hmono (by positivity)) le_rfl)
    have hmain := LambertDigits.Correlation.Logarithmic.norm_log_correlation_le_of_root_scale_bound
      g₁' g₂' hg₁'.1 hg₂'.1 hZ1 herr0 hscale
    have hsqpos : 0 < (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) := pow_pos hlpos 2
    have hdec : 2 * err Z ≤ (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) := by
      rw [le_div_iff₀ hsqpos]
      nlinarith only [herror]
    have hld : 6 / Real.log Z ≤ (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) := by
      rw [div_le_div_iff₀ hlogZ hsqpos]
      have hm := (div_le_iff₀ hlogZ).mp hlogdec
      nlinarith only [hm]
    have htail : (1 / 2 : ℝ) ^ K ≤ (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) := by
      apply hpowK.trans
      rw [div_le_div_iff₀ (by positivity : 0 < (LambertDigits.Collision.lambda Z) ^ (3 : ℕ)) hsqpos]
      have he : 3 ≤ LambertDigits.Collision.lambda Z * ε := (div_le_iff₀ hε).mp hlε
      nlinarith [sq_nonneg (LambertDigits.Collision.lambda Z)]
    change ‖LambertDigits.Correlation.Logarithmic.logCorrelation g₁' g₂' h Z‖ ≤
      ε / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ)
    calc
      ‖LambertDigits.Correlation.Logarithmic.logCorrelation g₁' g₂' h Z‖ ≤
          2 * err Z + 6 / Real.log Z + (1 / 2 : ℝ) ^ K := hmain
      _ ≤ (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) +
          (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) +
          (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) :=
        add_le_add (add_le_add hdec hld) htail
      _ = ε / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) := by ring
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp hev
  refine ⟨max (Real.exp (Real.exp 1)) Z₀, le_max_left _ _, ?_⟩
  intro Z hZ
  exact hZ₀ Z ((le_max_right _ _).trans hZ)

#check @h_star_from_theorem_as
#print axioms h_star_from_theorem_as

end LambertDigits.Correlation.Natural
