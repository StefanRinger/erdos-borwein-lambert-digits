import LambertDigits.Divisors.DivisorFieldFilter
import LambertDigits.Divisors.FilterShiftMean
import LambertDigits.Divisors.CutoffFilterBridge
import LambertDigits.Divisors.TracePatternDomination

/-! # The trace relation at every polynomially dominated residue pattern

The field denominator is chosen before the residue pattern. The proof
conditions finite uniform means, removes the upper cutoff at each fixed
modulus, and only then lets the lower cutoff tend to infinity.
-/

noncomputable section
open Finset Filter LambertDigits.Pisot.Geometry
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-trace-filter`: one positive field denominator
makes every actual polynomially dominated compatible pattern filter an
integer, for every integer observation shift. No conditional limit or
integrality statement is assumed.
-/
theorem fixed_pattern_integrality_of_field
    {β α : ℝ} (hβ : IsPisot β) {c : ℕ → ℤ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α)
    (χ : ℤ → ℤ) (d : ℕ) (hd : 0 < d)
    (hχ : Function.Periodic χ (d : ℤ))
    (hx : betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n) ∈
      IntermediateField.adjoin ℚ ({β} : Set ℝ)) :
    ∃ q : ℕ, 0 < q ∧
      ∀ (r : PositiveResidues), CompatiblePositiveResidues r →
      ∀ (D : ℤ → ℕ), (∀ h, 0 < D h) →
        (∀ h a, patternDivides r a h → a ∣ D h) →
      ∀ (A : ℝ), 0 ≤ A → ∀ e : ℕ,
        (∀ h : ℤ, (D h : ℝ) ≤ A * (1 + (h.natAbs : ℝ)) ^ e) →
      ∀ j : ℤ, ∃ z : ℤ, (q : ℝ) * patternTraceFilter hβ c r D χ d j = z := by
  obtain ⟨t, ht, htail⟩ := hc
  have hc' : HasLargeDivisorMoment c α := ⟨t, ht, htail⟩
  obtain ⟨q, hq, C, hC, hmeans⟩ :=
    twisted_divisor_field_filter_means hβ hα hα1 hc' t htail χ d hd hχ hx
  obtain ⟨J, hJ, hχbound⟩ :=
    LambertDigits.Normality.Divergence.Converse.periodic_integer_bounded χ hd hχ
  refine ⟨q, hq, ?_⟩
  intro r hr D hD hdiv A hA e hgrowth j
  let K : ℤ → ℝ := fun h => traceKernel hβ (h+j)
  have hKD : Summable (fun h => |K h| ^ α * (D h : ℝ)) :=
    traceKernel_pattern_weight_summable hβ hα D hA e hgrowth j
  have hK : Summable (fun h => |K h| ^ α) :=
    summable_kernel_of_summable_positive_weight K D hD α hKD
  let B : ℝ := ((q : ℝ) ^ α * J ^ α) * (∑' h : ℤ, |K h| ^ α * (D h : ℝ))
  let P : ℕ → ℕ := fun R => d * (R+1).factorial
  have hP (R : ℕ) : 0 < P R := Nat.mul_pos hd (Nat.factorial_pos _)
  have hdP (R : ℕ) : d ∣ P R := dvd_mul_right d _
  have haP (R a : ℕ) (ha : 0 < a) (haR : a ≤ R+1) : a ∣ P R :=
    (Nat.dvd_factorial ha haR).trans (dvd_mul_left _ d)
  have hPdiv {R T : ℕ} (hRT : R ≤ T) : P R ∣ P T :=
    Nat.mul_dvd_mul_left d (Nat.factorial_dvd_factorial (Nat.add_le_add_right hRT 1))
  have ht0 : 0 ≤ t 0 := moment_control_nonneg htail 0
  have hflim : Tendsto
      (fun R : ℕ => (q : ℝ) * patternTruncatedTraceFilter hβ c r χ d (R+1) j)
      atTop (𝓝 ((q : ℝ) * patternTraceFilter hβ c r D χ d j)) := by
    have hh := (patternTruncatedTraceFilter_tendsto hβ hα hα1
      c r D hD hdiv χ hJ.le hχbound d j ht0 (htail 0) hKD).comp
        (tendsto_add_atTop_nat 1)
    exact hh.const_mul (q : ℝ)
  apply integer_of_two_cutoff_limits (B := B)
    (ht.comp (tendsto_add_atTop_nat 1)) hflim
    (fun R => (P R : ℝ) * C)
  intro R
  filter_upwards [eventually_ge_atTop R] with T hRT
  letI : NeZero (P R) := ⟨(hP R).ne'⟩
  letI : NeZero (P T) := ⟨(hP T).ne'⟩
  let hMQ : P R ∣ P T := hPdiv hRT
  let s : Finset (ZMod (P T)) :=
    univ.filter fun z => ZMod.castHom hMQ (ZMod (P R)) z = r (P R)
  let F : ZMod (P T) → ℝ := fun z => (q : ℝ) * cutoffKernelFilter K c χ (T+1) z.val
  have hs : s.Nonempty := residueClass_nonempty hMQ (r (P R))
  have hglobal : LambertDigits.Thin.finiteMean univ (fun z : ZMod (P T) =>
      ‖(F z : UnitAddCircle)‖) ≤ C * t (T+1) := by
    simp only [F, K]
    simp_rw [cutoffKernelFilter_trace_eq hβ c χ hJ.le hχbound]
    rw [periodicTraceFilter_norm_shift_mean hβ
      (fun n => χ n * periodicDivisorCutoff c (T+1) n)
      (twistedDivisorCutoff_periodic c χ hχ T)]
    exact hmeans T
  have hclass : LambertDigits.Thin.finiteMean s (fun z => ‖(F z : UnitAddCircle)‖) ≤
      (P R : ℝ) * (C * t (T+1)) :=
    (residueClass_mean_le_index_mul hMQ (r (P R))
      (fun z => ‖(F z : UnitAddCircle)‖) (fun z => norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hglobal (Nat.cast_nonneg _))
  have hconst (z : ZMod (P T)) (hz : z ∈ s) :
      cutoffKernelFilter K c χ (R+1) z.val =
        patternTruncatedTraceFilter hβ c r χ d (R+1) j := by
    have hz' := (Finset.mem_filter.mp hz).2
    calc
      _ = periodicTraceFilter hβ
          (fun n => χ n * periodicDivisorCutoff c (R+1) n) ((z.val : ℤ)-j) :=
        cutoffKernelFilter_trace_eq hβ c χ hJ.le hχbound _ _ _
      _ = periodicTraceFilter hβ
          (fun n => χ n * periodicDivisorCutoff c (R+1) n) (((r (P R)).val : ℤ)-j) := by
        simpa only [sub_eq_add_neg] using
          periodic_value_on_residueClass hMQ (r (P R))
            (periodicTraceFilter hβ (fun n => χ n * periodicDivisorCutoff c (R+1) n))
            (periodicTraceFilter_periodic hβ _ (twistedDivisorCutoff_periodic c χ hχ R))
            z hz' (-j)
      _ = _ := (patternTruncatedTraceFilter_eq_periodic hβ c r hr χ hd hχ
        (R+1) (P R) (hdP R) (haP R) j).symm
  have herror : LambertDigits.Thin.finiteMean s
      (fun z => |(q : ℝ) * patternTruncatedTraceFilter hβ c r χ d (R+1) j - F z| ^ α) ≤
        B * t (R+1) := by
    have he (z : ZMod (P T)) (hz : z ∈ s) :
        |(q : ℝ) * patternTruncatedTraceFilter hβ c r χ d (R+1) j - F z| ^ α =
        |(q : ℝ) * (cutoffKernelFilter K c χ (T+1) z.val -
          cutoffKernelFilter K c χ (R+1) z.val)| ^ α := by
      rw [← hconst z hz]
      dsimp only [F]
      rw [← mul_sub, abs_mul, abs_mul, abs_sub_comm]
    rw [LambertDigits.Thin.finiteMean_congr s he]
    have hh := conditional_cutoffKernelFilter_error hMQ (r (P R))
      (Nat.add_le_add_right hRT 1) c χ hJ.le hχbound K D hD
      (fun h => gcd_val_dvd_of_pattern_divisors r hr h (D h) (hdiv h) (P R))
      hα hα1 (moment_control_nonneg htail (R+1)) hK hKD
      (haP T) (htail (R+1)) (q : ℝ)
    simpa only [B, s, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)] using hh
  calc
    ‖((q : ℝ) * patternTruncatedTraceFilter hβ c r χ d (R+1) j : UnitAddCircle)‖ ≤
        LambertDigits.Thin.finiteMean s (fun z => ‖(F z : UnitAddCircle)‖) +
        LambertDigits.Thin.finiteMean s
          (fun z => |(q : ℝ) * patternTruncatedTraceFilter hβ c r χ d (R+1) j - F z| ^ α) :=
      circle_norm_le_mean_add_error s hs _ F hα hα1
    _ ≤ (P R : ℝ) * (C * t (T+1)) + B * t (R+1) := add_le_add hclass herror
    _ = _ := by dsimp only [Function.comp_def]; ring

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.fixed_pattern_integrality_of_field
