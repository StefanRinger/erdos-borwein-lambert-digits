import LambertDigits.Divisors.UnitCoupling
import LambertDigits.Divisors.PatternCoefficients
import LambertDigits.Divisors.GeometricShift
import LambertDigits.Divisors.TraceKernel
import LambertDigits.Thin.ProgressionMean

/-! # Exact coefficients in the finite-unit isolation

The paired finite unit laws have one common phase and one isolated
central coefficient in  `thm:pisot-large-divisors`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- Equal residues modulo M remain equal after every integer shift and
every reduction to a divisor of M. -/
theorem coupled_shift_cast_eq {a M Q : ℕ} [NeZero Q]
    (haM : a ∣ M) (hMQ : M ∣ Q) (z z' : ZMod Q)
    (hz : ZMod.castHom hMQ (ZMod M) z = ZMod.castHom hMQ (ZMod M) z') (h : ℤ) :
    (((z.val : ℤ) + h : ℤ) : ZMod a) = (((z'.val : ℤ) + h : ℤ) : ZMod a) := by
  have hv : (z.val : ZMod M) = (z'.val : ZMod M) := by
    simpa only [ZMod.natCast_val, ZMod.castHom_apply] using hz
  have hh := congrArg (ZMod.castHom haM (ZMod a)) hv
  simp only [map_natCast] at hh
  simpa only [Int.cast_add, Int.cast_natCast] using congrArg (fun w : ZMod a => w + h) hh

/-- The two finite coupled residues have exactly the same periodic multiplier. -/
theorem coupled_periodic_values_eq {d M Q : ℕ} [NeZero Q]
    (hdM : d ∣ M) (hMQ : M ∣ Q) (z z' : ZMod Q)
    (hz : ZMod.castHom hMQ (ZMod M) z = ZMod.castHom hMQ (ZMod M) z')
    (χ : ℤ → ℤ) (hχ : Function.Periodic χ (d : ℤ)) (h : ℤ) :
    χ ((z.val : ℤ) + h) = χ ((z'.val : ℤ) + h) :=
  periodic_eq_of_zmod_eq χ hχ (coupled_shift_cast_eq hdM hMQ z z' hz h)

/-- Every positive supported index below the residual minimum divides the original lcm. -/
theorem residual_lower_support_divides {c : ℕ → ℤ}
    (hinf : (Function.support c).Infinite) (H : ℕ) {a : ℕ}
    (ha : 0 < a) (hab : a < LambertDigits.Thin.residualMinimum c H) (hca : c a ≠ 0) :
    a ∣ LambertDigits.Thin.supportLcm c H := by
  by_contra haM
  have hmin := LambertDigits.Thin.residualMinimum_le (c := c) (K := H) ⟨ha, hca, haM⟩
  omega

/-- Equal M-residues give identical lower divisor cutoffs whenever every
supported index below the cutoff divides M. -/
theorem lower_cutoffs_agree_of_coupling
    (c : ℕ → ℤ) {M Q R : ℕ} [NeZero Q] (hMQ : M ∣ Q)
    (z z' : ZMod Q)
    (hz : ZMod.castHom hMQ (ZMod M) z = ZMod.castHom hMQ (ZMod M) z')
    (hsupport : ∀ a : ℕ, 0 < a → a ≤ R → c a ≠ 0 → a ∣ M) (h : ℤ) :
    LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R ((z.val : ℤ) + h) =
      LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R ((z'.val : ℤ) + h) := by
  apply sum_congr rfl
  intro a ha
  by_cases hca : c a = 0
  · simp [hca]
  · have hh := coupled_shift_cast_eq
      (hsupport a (mem_Icc.mp ha).1 (mem_Icc.mp ha).2 hca) hMQ z z' hz h
    have he : (a : ℤ) ∣ (z.val : ℤ) + h ↔ (a : ℤ) ∣ (z'.val : ℤ) + h := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hh]
    simp only [he]

/-- The true center cutoff at b times a unit is the ordinary divisor sum at b. -/
theorem periodicCutoff_unit_center
    (c : ℕ → ℤ) {b T Q : ℕ} [NeZero Q]
    (hb : 0 < b) (hbT : b ≤ T)
    (hperiod : ∀ a : ℕ, 0 < a → a ≤ T → a ∣ Q) (u : (ZMod Q)ˣ) :
    LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T
      ((((b : ZMod Q) * (u : ZMod Q)).val : ℕ) : ℤ) = LambertDigits.Pisot.Geometry.fullDivisorSum c b := by
  rw [LambertDigits.Thin.fullDivisorSum_eq_prefix_indicator c hb hbT]
  apply sum_congr rfl
  intro a ha
  have he := unit_center_divisibility (hperiod a (mem_Icc.mp ha).1 (mem_Icc.mp ha).2) b u
  simp only [Int.natCast_dvd_natCast, he]

/-- Adding a modulus coprime to b does not change the gcd of b with the original lcm. -/
theorem gcd_lcm_eq_of_coprime {b d L : ℕ} (hbd : Nat.Coprime b d) :
    Nat.gcd b (Nat.lcm d L) = Nat.gcd b L := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    exact (supported_dvd_lcm_iff (hbd.of_dvd_left (Nat.gcd_dvd_left _ _))).mp
      (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (Nat.dvd_lcm_right d L))

/-- The twist modulus preserves the exact single-coefficient center difference. -/
theorem residual_twist_center_difference {c : ℕ → ℤ}
    (hinf : (Function.support c).Infinite) (H d : ℕ)
    (hunit : ∀ a : ℕ, 0 < a → c a ≠ 0 → Nat.Coprime a d) :
    LambertDigits.Pisot.Geometry.fullDivisorSum c (LambertDigits.Thin.residualMinimum c H) -
      LambertDigits.Pisot.Geometry.fullDivisorSum c
        (Nat.gcd (LambertDigits.Thin.residualMinimum c H) (Nat.lcm d (LambertDigits.Thin.supportLcm c H))) =
      c (LambertDigits.Thin.residualMinimum c H) := by
  obtain ⟨hb, hcb, hbL⟩ := LambertDigits.Thin.residualMinimum_mem hinf H
  rw [gcd_lcm_eq_of_coprime (hunit _ hb hcb)]
  exact residual_gcd_center_difference hinf H

/-- A periodic integer multiplier nonzero on unit classes remains nonzero
at b times every finite unit whenever b is coprime to the twist modulus. -/
theorem unit_center_phase_ne_zero
    (χ : ℤ → ℤ) {d b Q : ℕ} [NeZero d] [NeZero Q]
    (hdQ : d ∣ Q) (hbd : Nat.Coprime b d)
    (hχ : Function.Periodic χ (d : ℤ))
    (hχunit : ∀ z : ZMod d, IsUnit z → χ (z.val : ℤ) ≠ 0)
    (u : (ZMod Q)ˣ) :
    χ (((b : ZMod Q) * (u : ZMod Q)).val : ℤ) ≠ 0 := by
  let z : ZMod Q := (b : ZMod Q) * (u : ZMod Q)
  let r : ZMod d := ZMod.castHom hdQ (ZMod d) z
  have hr : IsUnit r := by
    change IsUnit (ZMod.castHom hdQ (ZMod d) ((b : ZMod Q) * (u : ZMod Q)))
    rw [map_mul, map_natCast]
    exact ((ZMod.isUnit_iff_coprime b d).mpr hbd).mul
      (u.isUnit.map (ZMod.castHom hdQ (ZMod d)))
  have hphase : χ (z.val : ℤ) = χ (r.val : ℤ) := by
    have hv : (z.val : ZMod d) = (r.val : ZMod d) := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_val]
      rfl
    apply periodic_eq_of_zmod_eq (d := d) χ hχ
    exact_mod_cast hv
  rw [show χ (((b : ZMod Q) * (u : ZMod Q)).val : ℤ) = χ (z.val : ℤ) by rfl, hphase]
  exact hχunit r hr

/-- The finite unit coupling has the exact twisted single-coefficient
difference at its center, once the cutoff contains b. -/
theorem coupled_unit_center_difference
    (c : ℕ → ℤ) (χ : ℤ → ℤ) {d b M T Q : ℕ} [NeZero Q]
    (hb : 0 < b) (hbT : b ≤ T) (hdM : d ∣ M) (hMQ : M ∣ Q)
    (hχ : Function.Periodic χ (d : ℤ))
    (hperiod : ∀ a : ℕ, 0 < a → a ≤ T → a ∣ Q)
    (v : (ZMod Q)ˣ)
    (hcouple : ∀ u : (ZMod Q)ˣ,
      ZMod.castHom hMQ (ZMod M) ((b : ZMod Q) * (u : ZMod Q)) =
        ZMod.castHom hMQ (ZMod M)
          ((Nat.gcd b M : ZMod Q) * ((v * u : (ZMod Q)ˣ) : ZMod Q)))
    (hcenter : LambertDigits.Pisot.Geometry.fullDivisorSum c b - LambertDigits.Pisot.Geometry.fullDivisorSum c (Nat.gcd b M) = c b)
    (u : (ZMod Q)ˣ) :
    χ (((b : ZMod Q) * (u : ZMod Q)).val : ℤ) *
        LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T (((b : ZMod Q) * (u : ZMod Q)).val : ℤ) -
      χ (((Nat.gcd b M : ZMod Q) * ((v * u : (ZMod Q)ˣ) : ZMod Q)).val : ℤ) *
        LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T
          (((Nat.gcd b M : ZMod Q) * ((v * u : (ZMod Q)ˣ) : ZMod Q)).val : ℤ) =
      χ (((b : ZMod Q) * (u : ZMod Q)).val : ℤ) * c b := by
  have hl : 0 < Nat.gcd b M := Nat.gcd_pos_of_pos_left M hb
  have hlT : Nat.gcd b M ≤ T := (Nat.gcd_le_left M hb).trans hbT
  have hphase := coupled_periodic_values_eq hdM hMQ _ _ (hcouple u) χ hχ 0
  simp only [add_zero] at hphase
  rw [← hphase, ← mul_sub, periodicCutoff_unit_center c hb hbT hperiod u,
    periodicCutoff_unit_center c hl hlT hperiod (v*u), hcenter]

/-- Every cutoff strictly below the residual minimum agrees at all shifted
positions of the coupled finite residues, including the periodic factor. -/
theorem residual_lower_twisted_cutoffs_agree
    {c : ℕ → ℤ} (hinf : (Function.support c).Infinite) (H : ℕ)
    (χ : ℤ → ℤ) {d Q : ℕ} [NeZero Q]
    (hχ : Function.Periodic χ (d : ℤ))
    (hMQ : Nat.lcm d (LambertDigits.Thin.supportLcm c H) ∣ Q)
    (z z' : ZMod Q)
    (hz : ZMod.castHom hMQ (ZMod (Nat.lcm d (LambertDigits.Thin.supportLcm c H))) z =
      ZMod.castHom hMQ (ZMod (Nat.lcm d (LambertDigits.Thin.supportLcm c H))) z') (h : ℤ) :
    χ ((z.val : ℤ)+h) * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c
        (LambertDigits.Thin.residualMinimum c H-1) ((z.val : ℤ)+h) =
      χ ((z'.val : ℤ)+h) * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c
        (LambertDigits.Thin.residualMinimum c H-1) ((z'.val : ℤ)+h) := by
  have hb := LambertDigits.Thin.residualMinimum_pos hinf H
  have hcut := lower_cutoffs_agree_of_coupling c hMQ z z' hz
    (R := LambertDigits.Thin.residualMinimum c H-1) (fun a ha hab hca =>
      (residual_lower_support_divides hinf H ha (by omega) hca).trans (Nat.dvd_lcm_right d _)) h
  rw [coupled_periodic_values_eq (Nat.dvd_lcm_left d _) hMQ z z' hz χ hχ h, hcut]

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.coupled_shift_cast_eq
#print axioms LambertDigits.Divisors.coupled_periodic_values_eq
#print axioms LambertDigits.Divisors.residual_lower_support_divides
#print axioms LambertDigits.Divisors.lower_cutoffs_agree_of_coupling
#print axioms LambertDigits.Divisors.periodicCutoff_unit_center
#print axioms LambertDigits.Divisors.gcd_lcm_eq_of_coprime
#print axioms LambertDigits.Divisors.residual_twist_center_difference
#print axioms LambertDigits.Divisors.unit_center_phase_ne_zero
#print axioms LambertDigits.Divisors.coupled_unit_center_difference
#print axioms LambertDigits.Divisors.residual_lower_twisted_cutoffs_agree
