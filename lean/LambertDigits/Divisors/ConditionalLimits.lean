import LambertDigits.Divisors.FiniteMean
import LambertDigits.Normality.Divergence.Converse.PeriodicMetric

/-! # Finite conditioning followed by two successive limits

For `thm:pisot-large-divisors`, the upper cutoff is removed at a fixed
conditioning modulus before the lower cutoff tends to infinity.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-residue-moment`: every compatible finite residue
class is nonempty.
-/
theorem residueClass_nonempty {M Q : ℕ} [NeZero M] [NeZero Q]
    (hMQ : M ∣ Q) (r : ZMod M) :
    (univ.filter fun z : ZMod Q => ZMod.castHom hMQ (ZMod M) z = r).Nonempty := by
  obtain ⟨z, hz⟩ := ZMod.castHom_surjective hMQ r
  exact ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩

/-- `eq:pisot-trace-filter`: conditioning a nonnegative finite
mean on one class modulo M costs at most its exact index M.
-/
theorem residueClass_mean_le_index_mul {M Q : ℕ} [NeZero M] [NeZero Q]
    (hMQ : M ∣ Q) (r : ZMod M) (F : ZMod Q → ℝ)
    (hF : ∀ z, 0 ≤ F z) :
    LambertDigits.Thin.finiteMean
      (univ.filter fun z : ZMod Q => ZMod.castHom hMQ (ZMod M) z = r) F ≤
        (M : ℝ) * LambertDigits.Thin.finiteMean univ F := by
  obtain ⟨k, hk, hfib⟩ := LambertDigits.Thin.zmod_castHom_constant_fibers hMQ
  have htotal := LambertDigits.Thin.card_filter_preimage_of_constant_fibers
    (ZMod.castHom hMQ (ZMod M)) k hfib (fun _ => True)
  simp only [filter_true, card_univ, ZMod.card] at htotal
  have hsum : (∑ z ∈ univ.filter
      (fun z : ZMod Q => ZMod.castHom hMQ (ZMod M) z = r), F z) ≤ ∑ z, F z :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z hz hnot => hF z)
  rw [LambertDigits.Thin.finiteMean, LambertDigits.Thin.finiteMean, hfib, card_univ, ZMod.card]
  calc
    _ ≤ (∑ z, F z) / (k : ℝ) :=
      div_le_div_of_nonneg_right hsum (Nat.cast_nonneg k)
    _ = (M : ℝ) * ((∑ z, F z) / (Q : ℝ)) := by
      have htotalR : (Q : ℝ) = (k : ℝ) * (M : ℝ) := by exact_mod_cast htotal
      rw [htotalR]
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
      field_simp

/-- `eq:pisot-trace-filter`: distance modulo one is bounded
by every positive fractional absolute power up to exponent one.
-/
theorem circle_norm_le_abs_rpow (x : ℝ) {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) :
    ‖(x : UnitAddCircle)‖ ≤ |x| ^ α := by
  have hx : ‖(x : UnitAddCircle)‖ ≤ |x| :=
    QuotientAddGroup.norm_mk_le_norm
  by_cases hsmall : |x| ≤ 1
  · exact hx.trans (Real.self_le_rpow_of_le_one (abs_nonneg x) hsmall hα1)
  · have hdiam : ‖(x : UnitAddCircle)‖ ≤ 1 :=
      (AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero).trans (by norm_num)
    exact hdiam.trans (Real.one_le_rpow (le_of_not_ge hsmall) hα.le)

/-- `eq:pisot-trace-filter`: the distance of a fixed real value
is bounded by the average distance of approximants and their fractional error.
-/
theorem circle_norm_le_mean_add_error {A : Type*}
    (s : Finset A) (hs : s.Nonempty) (a : ℝ) (F : A → ℝ)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ‖(a : UnitAddCircle)‖ ≤
      LambertDigits.Thin.finiteMean s (fun z => ‖(F z : UnitAddCircle)‖) +
        LambertDigits.Thin.finiteMean s (fun z => |a - F z| ^ α) := by
  rw [← LambertDigits.Thin.finiteMean_add]
  rw [← LambertDigits.Thin.finiteMean_const s hs ‖(a : UnitAddCircle)‖]
  apply LambertDigits.Thin.finiteMean_mono
  intro z hz
  have he : (a : UnitAddCircle) = (F z : UnitAddCircle) + ((a - F z : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_add]
    congr 1
    ring
  calc
    ‖(a : UnitAddCircle)‖ = ‖(F z : UnitAddCircle) + ((a - F z : ℝ) : UnitAddCircle)‖ := by rw [he]
    _ ≤ ‖(F z : UnitAddCircle)‖ + ‖((a - F z : ℝ) : UnitAddCircle)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl (circle_norm_le_abs_rpow (a - F z) hα hα1)

/-- `eq:pisot-trace-filter`: at a fixed conditioning modulus,
the upper cutoff can be removed before the lower cutoff changes.
-/
theorem le_of_vanishing_upper_cutoff {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) {a A B : ℝ} {R : ℕ}
    (hbound : ∀ᶠ T : ℕ in atTop, a ≤ A * t T + B * t R) :
    a ≤ B * t R := by
  have hl : Tendsto (fun T => A * t T + B * t R) atTop (𝓝 (B * t R)) := by
    simpa using (ht.const_mul A).add_const (B * t R)
  exact ge_of_tendsto hl hbound

/-- `eq:pisot-trace-filter`: two successive cutoff limits
force the limiting filtered value to be an integer. The coefficient
of the upper-cutoff error may depend arbitrarily on the lower cutoff.
-/
theorem integer_of_two_cutoff_limits {t F : ℕ → ℝ} {x B : ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hF : Tendsto F atTop (𝓝 x))
    (A : ℕ → ℝ)
    (hbound : ∀ R, ∀ᶠ T : ℕ in atTop,
      ‖(F R : UnitAddCircle)‖ ≤ A R * t T + B * t R) :
    ∃ z : ℤ, x = (z : ℝ) := by
  have hb (R : ℕ) : ‖(F R : UnitAddCircle)‖ ≤ B * t R :=
    le_of_vanishing_upper_cutoff ht (hbound R)
  have hf : Tendsto (fun R => ‖(F R : UnitAddCircle)‖) atTop
      (𝓝 ‖(x : UnitAddCircle)‖) :=
    (continuous_norm.tendsto _).comp ((AddCircle.continuous_mk' (1 : ℝ)).tendsto x |>.comp hF)
  have hb0 : Tendsto (fun R => B * t R) atTop (𝓝 0) := by
    simpa using ht.const_mul B
  have hz : ‖(x : UnitAddCircle)‖ = 0 := le_antisymm
    (le_of_tendsto_of_tendsto hf hb0 (Eventually.of_forall hb)) (norm_nonneg _)
  obtain ⟨z, hzx⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp (norm_eq_zero.mp hz)
  refine ⟨z, ?_⟩
  simpa only [zsmul_eq_mul, mul_one] using hzx.symm

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.residueClass_nonempty
#print axioms LambertDigits.Divisors.residueClass_mean_le_index_mul
#print axioms LambertDigits.Divisors.circle_norm_le_abs_rpow
#print axioms LambertDigits.Divisors.circle_norm_le_mean_add_error
#print axioms LambertDigits.Divisors.le_of_vanishing_upper_cutoff
#print axioms LambertDigits.Divisors.integer_of_two_cutoff_limits
