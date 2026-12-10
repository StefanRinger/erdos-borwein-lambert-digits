import LambertDigits.Pairs.FixedGap.PeriodicCoefficient

/-! # Exact real-endpoint rounding of a periodic recorded mark -/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

set_option backward.isDefEq.respectTransparency false

/-- Paper: app:proof-single-gap (Appendix C.2), a predicate of
period Q has its true residue density with the total rounding cost Q/u. -/
theorem dyadicPeriodicRounding (P : ℕ → Prop) {Q : ℕ} (hQ : 0 < Q)
    (hp : Function.Periodic P Q) {u : ℝ} (hu : 0 < u) :
    |dyadicEventMass P u - (((range Q).filter P).card : ℝ)/Q| ≤ (Q : ℝ)/u := by
  let F : ℕ → ℂ := fun n => if P n then 1 else 0
  have hF : Function.Periodic F Q := by
    intro n
    exact congrArg (fun p : Prop => if p then (1 : ℂ) else 0) (hp n)
  have hbound : ∀ n, ‖F n‖ ≤ 1 := by
    intro n
    dsimp only [F]
    split_ifs <;> norm_num
  have hsum (A : Finset ℕ) : (∑ n ∈ A, F n) = ((A.filter P).card : ℂ) := by
    simp only [F, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hsource : initialClass u 1 0 = Ioc ⌊u⌋₊ ⌊2*u⌋₊ := by
    ext n
    simp [initialClass, sample, Nat.ModEq, Nat.mod_one]
  have hclasses : progressionSubclasses Q 1 0 = univ := by
    ext a
    simp [progressionSubclasses, Nat.ModEq, Nat.mod_one]
  have hfinite : (∑ a : Fin Q, F a.val) = (((range Q).filter P).card : ℂ) := by
    rw [Fin.sum_univ_eq_sum_range, hsum]
  have h := progressionPeriodicRounding hu hQ (by decide : 0 < 1)
    (one_dvd Q) 0 F hbound hF
  rw [hsource, hclasses, hsum, hfinite, Nat.cast_one, one_div] at h
  have he :
      (((((Ioc ⌊u⌋₊ ⌊2*u⌋₊).filter P).card : ℝ)/u -
          (((range Q).filter P).card : ℝ)/Q : ℝ) : ℂ) =
        ((u⁻¹ : ℝ) : ℂ) *
          (((((Ioc ⌊u⌋₊ ⌊2*u⌋₊).filter P).card : ℕ) : ℂ) -
            (((u/(Q : ℝ) : ℝ) : ℂ)) * (((range Q).filter P).card : ℂ)) := by
    have hQr : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    push_cast
    field_simp [huC, hQr]
    <;> ring
  have hn := congrArg norm he
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hu.le)] at hn
  unfold dyadicEventMass
  rw [hn]
  simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using h

/-- Paper: app:proof-single-gap (Appendix C.2), the common fixed
mark period may be promoted to the genuine model period. -/
theorem periodicRecordedPhase {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) {R : ℕ} (g : ℕ → Prop) (hg : Function.Periodic g R)
    (u : ℝ) (hRQ : R ∣ modelPeriod u) :
    Function.Periodic (fun n => g n ∧ recordedPhase d u b m n) (modelPeriod u) := by
  have hgQ : Function.Periodic g (modelPeriod u) := by
    obtain ⟨k, hk⟩ := hRQ
    rw [hk, Nat.mul_comm]
    exact hg.nat_mul k
  intro n
  dsimp only
  rw [hgQ n]
  apply congrArg (fun p : Prop => g n ∧ p)
  exact propext (recordedPhaseModEq d b m (show Nat.ModEq (modelPeriod u) (n+modelPeriod u) n by
    simp [Nat.ModEq]))

/-- Paper: app:proof-single-gap (Appendix C.2), the actual common
coefficient differs from its literal dyadic phase mass by at most Q/u. -/
theorem periodicPhaseRounding {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) {R : ℕ} (g : ℕ → Prop) (hg : Function.Periodic g R)
    {u : ℝ} (hu : 0 < u) (hRQ : R ∣ modelPeriod u) :
    |dyadicEventMass (fun n => g n ∧ recordedPhase d u b m n) u -
      periodicPhaseCoefficient d b m g u| ≤ (modelPeriod u : ℝ)/u := by
  unfold periodicPhaseCoefficient
  convert! dyadicPeriodicRounding _ (modelPeriod_pos u) (periodicRecordedPhase d b m g hg u hRQ) hu using 1
    <;> congr 6 <;> ext n <;> simp

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.periodicPhaseRounding
