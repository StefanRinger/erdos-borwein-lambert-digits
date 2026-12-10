import LambertDigits.Divisors.PatternCoefficients
import LambertDigits.Divisors.ConditionalLimits

/-! # Shifted finite conditional errors

The exact finite conditional whole-tail estimate is transported under
integer shifts before the bilateral filter is summed.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-residue-moment`: translation transports the
uniform law of a finite residue class to its translated class.
-/
theorem finiteMean_residueClass_add {M Q : ℕ} [NeZero M] [NeZero Q]
    (hMQ : M ∣ Q) (r : ZMod M) (h : ℤ) (F : ZMod Q → ℝ) :
    LambertDigits.Thin.finiteMean
      (univ.filter fun z : ZMod Q => ZMod.castHom hMQ (ZMod M) z = r)
      (fun z => F (z + (h : ZMod Q))) =
    LambertDigits.Thin.finiteMean
      (univ.filter fun z : ZMod Q => ZMod.castHom hMQ (ZMod M) z = r + (h : ZMod M)) F := by
  apply finiteMean_comp_of_constant_fibers _ _ (fun z : ZMod Q => z + h)
    (show 0 < (1 : ℕ) by decide)
  · intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [map_add, map_intCast, (mem_filter.mp hz).2]
  · intro y hy
    have he :
        ((univ.filter fun z : ZMod Q => ZMod.castHom hMQ (ZMod M) z = r).filter
          fun z => z + (h : ZMod Q) = y) = {y - (h : ZMod Q)} := by
      apply Finset.ext
      intro z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, hzy⟩
        exact eq_sub_iff_add_eq.mpr hzy
      · intro hz
        subst z
        constructor
        · rw [map_sub, map_intCast, (mem_filter.mp hy).2, add_sub_cancel_right]
        · exact sub_add_cancel _ _
    rw [he, card_singleton]

/-- `eq:pisot-residue-moment`: the exact D factor applies to
every integer shift of a conditioned residue class.
-/
theorem residueClass_shifted_tail_moment_le
    {M Q D : ℕ} [NeZero M] [NeZero Q]
    (hMQ : M ∣ Q) (hD : 0 < D) (r : ZMod M) (h : ℤ)
    (hgD : Nat.gcd (r + (h : ZMod M)).val M ∣ D)
    (c : ℕ → ℤ) (R T : ℕ) (α t : ℝ) (hα : 0 ≤ α)
    (hperiod : ∀ a : ℕ, 0 < a → a ≤ T → a ∣ Q)
    (hprefix : ∀ N : ℕ,
      (∑ n ∈ Icc 1 N, (positiveDivisorTail c R n) ^ α) ≤ t * N) :
    LambertDigits.Thin.finiteMean
      (univ.filter fun z : ZMod Q => ZMod.castHom hMQ (ZMod M) z = r)
      (fun z => (residueTail c R T Q (z + (h : ZMod Q))) ^ α) ≤ (D : ℝ) * t := by
  rw [finiteMean_residueClass_add hMQ r h
    (fun z : ZMod Q => (residueTail c R T Q z) ^ α)]
  exact residueClass_tail_moment_le hMQ hD (r + h) hgD c R T α t hα hperiod hprefix

/-- `eq:pisot-trace-filter`: two periodic divisor cutoffs have
the required conditional fractional difference bound, uniformly in the
upper cutoff and the ambient period.
-/
theorem residueClass_cutoff_difference_moment_le
    {M Q D R T : ℕ} [NeZero M] [NeZero Q]
    (hMQ : M ∣ Q) (hD : 0 < D) (r : ZMod M) (h : ℤ)
    (hgD : Nat.gcd (r + (h : ZMod M)).val M ∣ D)
    (c : ℕ → ℤ) (hRT : R ≤ T) (α t : ℝ) (hα : 0 ≤ α)
    (hperiod : ∀ a : ℕ, 0 < a → a ≤ T → a ∣ Q)
    (hprefix : ∀ N : ℕ,
      (∑ n ∈ Icc 1 N, (positiveDivisorTail c R n) ^ α) ≤ t * N) :
    LambertDigits.Thin.finiteMean
      (univ.filter fun z : ZMod Q => ZMod.castHom hMQ (ZMod M) z = r)
      (fun z => |((LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T (z.val + h) -
        LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R (z.val + h) : ℤ) : ℝ)| ^ α) ≤ (D : ℝ) * t := by
  apply (LambertDigits.Thin.finiteMean_mono _ (fun z hz =>
    Real.rpow_le_rpow (abs_nonneg _)
      (abs_periodicCutoff_sub_le_residueTail c hRT hperiod z h) hα)).trans
  exact residueClass_shifted_tail_moment_le hMQ hD r h hgD c R T α t hα hperiod hprefix

/-- `eq:pisot-trace-filter`: the same exact conditional bound
survives a bounded integer multiplier outside the divisor sum.
-/
theorem residueClass_twisted_difference_moment_le
    {M Q D R T : ℕ} [NeZero M] [NeZero Q]
    (hMQ : M ∣ Q) (hD : 0 < D) (r : ZMod M) (h : ℤ)
    (hgD : Nat.gcd (r + (h : ZMod M)).val M ∣ D)
    (c : ℕ → ℤ) (χ : ℤ → ℤ) {J : ℝ} (hJ : 0 ≤ J)
    (hχ : ∀ z, |(χ z : ℝ)| ≤ J)
    (hRT : R ≤ T) (α t : ℝ) (hα : 0 ≤ α)
    (hprefix : ∀ N : ℕ,
      (∑ n ∈ Icc 1 N, (positiveDivisorTail c R n) ^ α) ≤ t * N)
    (hperiod : ∀ a : ℕ, 0 < a → a ≤ T → a ∣ Q) :
    LambertDigits.Thin.finiteMean
      (univ.filter fun z : ZMod Q => ZMod.castHom hMQ (ZMod M) z = r)
      (fun z => |((χ (z.val + h) *
        (LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T (z.val + h) -
          LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R (z.val + h)) : ℤ) : ℝ)| ^ α) ≤
      J ^ α * ((D : ℝ) * t) := by
  let s := univ.filter fun z : ZMod Q => ZMod.castHom hMQ (ZMod M) z = r
  let E : ZMod Q → ℝ := fun z =>
    |((LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T (z.val + h) -
      LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R (z.val + h) : ℤ) : ℝ)| ^ α
  calc
    _ ≤ LambertDigits.Thin.finiteMean s (fun z => E z * J ^ α) := by
      apply LambertDigits.Thin.finiteMean_mono
      intro z hz
      rw [Int.cast_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) (hχ _) hα)
        (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (mul_comm _ _)
    _ = LambertDigits.Thin.finiteMean s E * J ^ α := LambertDigits.Thin.finiteMean_mul_const s E _
    _ ≤ ((D : ℝ) * t) * J ^ α :=
      mul_le_mul_of_nonneg_right
        (residueClass_cutoff_difference_moment_le hMQ hD r h hgD c hRT
          α t hα hperiod hprefix) (Real.rpow_nonneg hJ α)
    _ = _ := mul_comm _ _

/-- `eq:pisot-trace-filter`: a periodic function is constant
on the full finite residue class, including negative integer shifts.
-/
theorem periodic_value_on_residueClass {A : Type*}
    {M Q : ℕ} [NeZero M] [NeZero Q] (hMQ : M ∣ Q)
    (r : ZMod M) (f : ℤ → A) (hf : Function.Periodic f (M : ℤ))
    (z : ZMod Q) (hz : ZMod.castHom hMQ (ZMod M) z = r) (h : ℤ) :
    f (z.val + h) = f (r.val + h) := by
  apply periodic_eq_of_zmod_eq (d := M) f hf
  have hv : (z.val : ZMod M) = r := by
    have hh := congrArg (ZMod.castHom hMQ (ZMod M)) (ZMod.natCast_zmod_val z)
    simpa only [map_natCast, hz] using hh
  simp only [Int.cast_add, Int.cast_natCast, hv, ZMod.natCast_zmod_val]

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.finiteMean_residueClass_add
#print axioms LambertDigits.Divisors.residueClass_shifted_tail_moment_le
#print axioms LambertDigits.Divisors.residueClass_cutoff_difference_moment_le
#print axioms LambertDigits.Divisors.residueClass_twisted_difference_moment_le
#print axioms LambertDigits.Divisors.periodic_value_on_residueClass
