import LambertDigits.Divisors.TraceKernel

/-! # Every polynomial moment of the fractional trace kernel -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-trace-filter`: a positive geometric sequence remains
summable after multiplication by any shifted natural polynomial weight.
-/
theorem shifted_polynomial_geometric_summable {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (e s : ℕ) :
    Summable (fun n : ℕ => (((n+s : ℕ) : ℝ) ^ e) * ρ ^ n) := by
  have hnorm : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hρ0]
  have hs0 : Summable (fun n : ℕ => (n : ℝ) ^ e * ρ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one e hnorm
  have hs1 : Summable (fun n : ℕ => (((n+s : ℕ) : ℝ) ^ e) * ρ ^ (n+s)) :=
    (summable_nat_add_iff s).mpr hs0
  refine (hs1.mul_right (ρ ^ s)⁻¹).congr ?_
  intro n
  rw [pow_add]
  simp only [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hρ0.ne'), mul_one]

/-- `eq:pisot-trace-filter`: an exponentially bounded scalar
kernel has every polynomial fractional moment for any positive exponent.
-/
theorem polynomial_fractional_kernel_summable (b : ℕ → ℝ)
    {C ρ α : ℝ} (hC : 0 ≤ C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hα : 0 < α) (hb : ∀ n : ℕ, |b n| ≤ C * ρ ^ n) (e s : ℕ) :
    Summable (fun n : ℕ => (((n+s : ℕ) : ℝ) ^ e) * |b n| ^ α) := by
  have hr0 : 0 < ρ ^ α := Real.rpow_pos_of_pos hρ0 _
  have hr1 : ρ ^ α < 1 := Real.rpow_lt_one hρ0.le hρ1 hα
  have hs := (shifted_polynomial_geometric_summable hr0 hr1 e s).mul_left (C ^ α)
  apply hs.of_nonneg_of_le (fun n => by positivity)
  intro n
  have hh := Real.rpow_le_rpow (abs_nonneg _) (hb n) hα.le
  rw [Real.mul_rpow hC (pow_nonneg hρ0.le _),
    ← Real.rpow_natCast_mul hρ0.le n α, mul_comm (n : ℝ) α,
    Real.rpow_mul_natCast hρ0.le α n] at hh
  calc
    _ ≤ (((n+s : ℕ) : ℝ) ^ e) * (C ^ α * (ρ ^ α) ^ n) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- `eq:pisot-trace-filter`: all polynomially weighted fractional
moments of the exact bilateral kernel converge, including in integer bases.
-/
theorem traceKernel_polynomial_summable {β α : ℝ} (hβ : IsPisot β)
    (hα : 0 < α) (e : ℕ) :
    Summable (fun i : ℤ => (1 + (i.natAbs : ℝ)) ^ e * |traceKernel hβ i| ^ α) := by
  have hβ0 : 0 < β := by linarith [hβ.1]
  have hf : Summable (fun n : ℕ => (((n+2 : ℕ) : ℝ) ^ e) *
      |traceKernel hβ ((n+1 : ℕ) : ℤ)| ^ α) := by
    apply polynomial_fractional_kernel_summable _
      (inv_nonneg.mpr hβ0.le) (inv_pos.mpr hβ0)
      (inv_lt_one_of_one_lt₀ hβ.1) hα
    intro n
    rw [traceKernel_pos hβ (by omega), abs_of_pos (by positivity), inv_pow, pow_succ]
    exact le_of_eq (by ring)
  obtain ⟨C, hC, ρ, hρ0, hρ1, hb⟩ := traceKernel_backward_decay hβ
  have hn := polynomial_fractional_kernel_summable
    (fun n : ℕ => traceKernel hβ (-(n : ℤ))) hC.le hρ0 hρ1 hα hb e 1
  apply Summable.of_nat_of_neg_add_one
  · apply (summable_nat_add_iff 1).mp
    convert hf using 1
    funext n
    change (1 + (((n+1 : ℕ) : ℤ).natAbs : ℝ)) ^ e *
      |traceKernel hβ ((n+1 : ℕ) : ℤ)| ^ α = _
    rw [Int.natAbs_natCast]
    congr 2
    push_cast
    ring
  · convert (summable_nat_add_iff 1).mpr hn using 1
    funext n
    change (1 + ((-((n+1 : ℕ) : ℤ)).natAbs : ℝ)) ^ e *
      |traceKernel hβ (-((n+1 : ℕ) : ℤ))| ^ α = _
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    congr 2
    push_cast
    ring

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.shifted_polynomial_geometric_summable
#print axioms LambertDigits.Divisors.polynomial_fractional_kernel_summable
#print axioms LambertDigits.Divisors.traceKernel_polynomial_summable
