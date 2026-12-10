import LambertDigits.Divisors.UnitFilterError
import LambertDigits.Divisors.PeriodicUnitMean
import LambertDigits.Divisors.DivisorFieldFilter

/-! # The finite two-cutoff passage to full-unit filter means

At each fixed lower cutoff, the conditioning period is fixed before the
upper cutoff tends to infinity. The resulting bound is uniform over all
full-unit samples of the lower periodic filter.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- The raw positive cutoff has its stated period, with no index shift. -/
theorem twistedDivisorCutoff_periodic_raw (c : ℕ → ℤ) (χ : ℤ → ℤ)
    {d R : ℕ} (hχ : Function.Periodic χ (d : ℤ)) (hR : 1 ≤ R) :
    Function.Periodic (fun n => χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R n)
      ((d * R.factorial : ℕ) : ℤ) := by
  simpa only [Nat.sub_add_cancel hR] using twistedDivisorCutoff_periodic c χ hχ (R-1)

/-- `thm:pisot-large-divisors`: vanishing unconditioned filter means
imply a uniform full-unit mean bound. The factor of the upper-cutoff error
is fixed before that cutoff tends to infinity. -/
theorem full_unit_filter_mean_bound {β α : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α)
    (hS : LambertDigits.Thin.HasSparseSupport (Function.support c))
    (χ : ℤ → ℤ) (d : ℕ) (hd : 0 < d) (hχ : Function.Periodic χ (d : ℤ))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hglobal : ∀ R : ℕ, 1 ≤ R →
      letI : NeZero (d * R.factorial) := ⟨(Nat.mul_pos hd (Nat.factorial_pos R)).ne'⟩
      LambertDigits.Thin.finiteMean univ (fun z : ZMod (d * R.factorial) =>
        ‖(periodicTraceFilter hβ (fun n => χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R n)
          (z.val : ℤ) : UnitAddCircle)‖) ≤ ε R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R b : ℕ) (j : ℤ), 1 ≤ R → 0 < b →
      letI : NeZero (d * R.factorial) := ⟨(Nat.mul_pos hd (Nat.factorial_pos R)).ne'⟩
      LambertDigits.Thin.finiteMean univ (fun u : (ZMod (d * R.factorial))ˣ =>
        ‖(periodicTraceFilter hβ (fun n => χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R n)
          ((((b : ZMod (d * R.factorial)) * (u : ZMod (d * R.factorial))).val : ℤ) - j)
          : UnitAddCircle)‖) ≤
        C * ((b : ℝ) + 1 + (j.natAbs : ℝ)) * (R : ℝ) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨J, hJ, hχbound⟩ := LambertDigits.Normality.Divergence.Converse.periodic_integer_bounded χ hd hχ
  obtain ⟨C, hC, herror⟩ := partial_units_filter_difference_bound hβ hα hα1 hc hS χ hJ hχbound
  refine ⟨C, hC, ?_⟩
  intro R b j hR hb
  let P := d * R.factorial
  let : NeZero P := ⟨(Nat.mul_pos hd (Nat.factorial_pos R)).ne'⟩
  let : NeZero b := ⟨hb.ne'⟩
  let F : ℕ → ℤ → ℝ := fun T m =>
    periodicTraceFilter hβ (fun n => χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T n) m
  have hp (T : ℕ) (hT : 1 ≤ T) : Function.Periodic (F T) ((d*T.factorial : ℕ) : ℤ) :=
    periodicTraceFilter_periodic hβ _ (twistedDivisorCutoff_periodic_raw c χ hχ hT)
  have hpNorm (T : ℕ) (hT : 1 ≤ T) :
      Function.Periodic (fun m => ‖(F T m : UnitAddCircle)‖) ((d*T.factorial : ℕ) : ℤ) := by
    intro m
    dsimp only
    rw [hp T hT]
  let a : ℝ := LambertDigits.Thin.finiteMean univ (fun u : (ZMod P)ˣ =>
    ‖(F R ((((b : ZMod P)*(u : ZMod P)).val : ℤ)-j) : UnitAddCircle)‖)
  let B : ℝ := C * ((b : ℝ)+1+(j.natAbs : ℝ)) * (R : ℝ)^(-(1 : ℝ)/2)
  have hη : 0 < α/4 := by positivity
  have hη1 : α/4 ≤ 1 := by linarith
  have hbnd : ∀ᶠ T : ℕ in atTop, a ≤ ((P : ℝ)*(b : ℝ)) * ε T + B := by
    filter_upwards [eventually_ge_atTop R] with T hRT
    have hT : 1 ≤ T := hR.trans hRT
    let P_T := d*T.factorial
    let Q := P*(b*P_T)
    have hPT : 0 < P_T := Nat.mul_pos hd (Nat.factorial_pos T)
    have hQ : 0 < Q := Nat.mul_pos (NeZero.pos P) (Nat.mul_pos hb hPT)
    let : NeZero P_T := ⟨hPT.ne'⟩
    let : NeZero Q := ⟨hQ.ne'⟩
    have hPQ : P ∣ Q := dvd_mul_right _ _
    have hbQ : b ∣ Q := (dvd_mul_right b P_T).trans (dvd_mul_left (b*P_T) P)
    have hPTQ : P_T ∣ Q := (dvd_mul_left P_T b).trans (dvd_mul_left (b*P_T) P)
    have hperiod : ∀ e : ℕ, 0 < e → e ≤ T → e ∣ Q := by
      intro e he heT
      exact (Nat.dvd_factorial he heT).trans ((dvd_mul_left T.factorial d).trans hPTQ)
    have hrepr : a = LambertDigits.Thin.finiteMean (partialUnitSample hPQ)
        (fun z : ZMod Q => ‖(F R ((((b : ZMod Q)*z).val : ℤ)-j) : UnitAddCircle)‖) := by
      exact (partial_unit_periodic_mean hPQ
        (fun m => ‖(F R m : UnitAddCircle)‖) (hpNorm R hR) b j).symm
    have htriangle (z : ZMod Q) :
        ‖(F R ((((b : ZMod Q)*z).val : ℤ)-j) : UnitAddCircle)‖ ≤
          ‖(F T ((((b : ZMod Q)*z).val : ℤ)-j) : UnitAddCircle)‖ +
            |F T ((((b : ZMod Q)*z).val : ℤ)-j) -
              F R ((((b : ZMod Q)*z).val : ℤ)-j)|^(α/4) := by
      let x := F R ((((b : ZMod Q)*z).val : ℤ)-j)
      let y := F T ((((b : ZMod Q)*z).val : ℤ)-j)
      have he : (x : UnitAddCircle) = (y : UnitAddCircle) + ((x-y : ℝ) : UnitAddCircle) := by
        rw [← AddCircle.coe_add]
        congr 1
        ring
      calc
        _ = ‖(y : UnitAddCircle) + ((x-y : ℝ) : UnitAddCircle)‖ := by rw [he]
        _ ≤ ‖(y : UnitAddCircle)‖ + ‖((x-y : ℝ) : UnitAddCircle)‖ := norm_add_le _ _
        _ ≤ _ := by
          have hh := circle_norm_le_abs_rpow (x-y) hη hη1
          rw [abs_sub_comm] at hh
          exact add_le_add le_rfl hh
    have hupper : LambertDigits.Thin.finiteMean (partialUnitSample hPQ)
        (fun z : ZMod Q => ‖(F T ((((b : ZMod Q)*z).val : ℤ)-j) : UnitAddCircle)‖) ≤
        ((P : ℝ)*(b : ℝ)) * ε T := by
      have hh := partial_unit_mul_mean_le_index hPQ hbQ
        (fun z : ZMod Q => ‖(F T ((z.val : ℤ)-j) : UnitAddCircle)‖) (fun z => norm_nonneg _)
      have hshift : Function.Periodic (fun m : ℤ => ‖(F T (m-j) : UnitAddCircle)‖) (P_T : ℤ) := by
        intro m
        dsimp only
        rw [show m+(P_T:ℤ)-j = (m-j)+(P_T:ℤ) by ring]
        exact hpNorm T hT (m-j)
      have he := finiteMean_periodic_reduce hPTQ
        (fun m : ℤ => ‖(F T (m-j) : UnitAddCircle)‖) hshift
      rw [he, finiteMean_periodic_shift (fun m => ‖(F T m : UnitAddCircle)‖) (hpNorm T hT) j] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (hglobal T hT) (by positivity))
    have hrem : LambertDigits.Thin.finiteMean (partialUnitSample hPQ) (fun z : ZMod Q =>
        |F T ((((b : ZMod Q)*z).val : ℤ)-j) - F R ((((b : ZMod Q)*z).val : ℤ)-j)|^(α/4)) ≤ B :=
      herror P Q hPQ R T b j hR hRT hb hperiod
    rw [hrepr]
    exact (LambertDigits.Thin.finiteMean_mono (partialUnitSample hPQ) (fun z hz => htriangle z)).trans
      (by rw [LambertDigits.Thin.finiteMean_add]; exact add_le_add hupper hrem)
  have hlimit : Tendsto (fun T => ((P : ℝ)*(b : ℝ))*ε T+B) atTop (𝓝 B) := by
    simpa only [mul_zero, zero_add] using (hε.const_mul ((P : ℝ)*(b : ℝ))).add_const B
  exact ge_of_tendsto hlimit hbnd

#print axioms twistedDivisorCutoff_periodic_raw
#print axioms full_unit_filter_mean_bound

end LambertDigits.Divisors
