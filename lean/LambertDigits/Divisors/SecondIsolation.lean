import LambertDigits.Divisors.UnitComparison
import LambertDigits.Divisors.SecondShiftLimit
import LambertDigits.Divisors.FieldSlices

/-! # The finite-support conclusion of the second comparison

All finite means come from the actual scalar Pisot filter. No separate
integrality or conditional-law hypothesis remains in the field theorem.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `thm:pisot-large-divisors`: uniformly vanishing actual full-unit
filter means exclude infinite support under the printed moment condition. -/
theorem finite_support_of_unit_filter_means {β α : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α)
    (hS : LambertDigits.Thin.HasSparseSupport (Function.support c))
    (χ : ℤ → ℤ) (d : ℕ) (hd : 0 < d) (hχ : Function.Periodic χ (d : ℤ))
    (hχunit : ∀ z : ZMod d, IsUnit z → χ (z.val : ℤ) ≠ 0)
    (hcunit : ∀ a : ℕ, 0 < a → c a ≠ 0 → Nat.Coprime a d)
    {Cf : ℝ} (hCf : 0 < Cf)
    (hfilter : ∀ (T b Q : ℕ) [NeZero Q] (j : ℤ), 1 ≤ T → 0 < b → d*T.factorial ∣ Q →
      LambertDigits.Thin.finiteMean univ (fun u : (ZMod Q)ˣ =>
        ‖(periodicTraceFilter hβ (fun n => χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T n)
          ((((b : ZMod Q)*(u : ZMod Q)).val : ℤ)-j) : UnitAddCircle)‖) ≤
        Cf * ((b : ℝ)+1+(j.natAbs : ℝ)) * (T : ℝ)^(-(1 : ℝ)/2)) :
    (Function.support c).Finite := by
  by_contra hfin
  have hinf : (Function.support c).Infinite := hfin
  obtain ⟨J₀, hJ₀, hχ₀⟩ := LambertDigits.Normality.Divergence.Converse.periodic_integer_bounded χ hd hχ
  let J := J₀+1
  have hJ : 1 ≤ J := by dsimp [J]; linarith
  have hJpos : 0 < J := zero_lt_one.trans_le hJ
  have hχbound (n : ℤ) : |(χ n : ℝ)| ≤ J := (hχ₀ n).trans (by dsimp [J]; linarith)
  obtain ⟨C, hC, hgap⟩ := unit_comparison_gap_bound hβ hα hα1 hc hS hinf χ d hd hχ
    hχunit hcunit hJ hχbound hCf hfilter
  obtain ⟨B, hB, e, hpoly⟩ := coefficient_polynomial_bound hα hc
  have hlim := residual_geometricShift_decay (q := (1 : ℝ)) hβ.1 (by norm_num)
    hJpos hB e hpoly hinf
  simp only [one_mul] at hlim
  have hlim' := hlim.const_mul C
  have hupper : 1/(4*β*J) ≤ (0 : ℝ) := by
    apply ge_of_tendsto (by simpa only [mul_zero] using hlim')
    filter_upwards [eventually_ge_atTop 1] with H hH
    exact (hgap H hH).trans_eq (by ring)
  have hpos : (0 : ℝ) < 1/(4*β*J) := by
    have hb : 0 < β := zero_lt_one.trans hβ.1
    positivity
  exact (not_le_of_gt hpos) hupper

/-- `thm:pisot-large-divisors`: membership of the actual twisted
series in the Pisot field forces finite coefficient support. The integer
denominator and both finite-unit limits are proved from that membership. -/
theorem finite_support_of_twisted_field {β α : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α)
    (χ : ℤ → ℤ) (d : ℕ) (hd : 0 < d) (hχ : Function.Periodic χ (d : ℤ))
    (hχunit : ∀ z : ZMod d, IsUnit z → χ (z.val : ℤ) ≠ 0)
    (hcunit : ∀ a : ℕ, 0 < a → c a ≠ 0 → Nat.Coprime a d)
    (hx : LambertDigits.Pisot.Geometry.betaSeries β (fun n => χ (n : ℤ) * LambertDigits.Pisot.Geometry.fullDivisorSum c n) ∈
      IntermediateField.adjoin ℚ ({β} : Set ℝ)) :
    (Function.support c).Finite := by
  have hS := sparse_support_of_field hβ hα hα1 hc χ d hd hχ hχunit hcunit hx
  obtain ⟨q, hq, C, hC, hbound⟩ :=
    field_full_unit_filter_mean_bound_lift hβ hα hα1 hc hS χ d hd hχ hx
  let ψ : ℤ → ℤ := fun n => (q : ℤ)*χ n
  have hψ : Function.Periodic ψ (d : ℤ) := by
    intro n
    dsimp [ψ]
    rw [hχ n]
  have hψunit (z : ZMod d) (hz : IsUnit z) : ψ (z.val : ℤ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hq.ne') (hχunit z hz)
  apply finite_support_of_unit_filter_means hβ hα hα1 hc hS ψ d hd hψ hψunit hcunit hC
  intro T b Q _ j hT hb hPQ
  have he (m : ℤ) :
      periodicTraceFilter hβ (fun n => ψ n*LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T n) m =
        (q : ℝ)*periodicTraceFilter hβ (fun n => χ n*LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T n) m := by
    simp only [ψ, mul_assoc, periodicTraceFilter_int_mul, Int.cast_natCast]
  simp_rw [he]
  exact hbound T b Q j hT hb hPQ

#print axioms finite_support_of_unit_filter_means
#print axioms finite_support_of_twisted_field

end LambertDigits.Divisors
