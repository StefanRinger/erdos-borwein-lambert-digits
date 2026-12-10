import LambertDigits.Partial.OriginalPeriodicWeights

/-! # Exact original periodic pair averages on the real dyadic source -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology BigOperators
namespace LambertDigits.Partial
set_option backward.isDefEq.respectTransparency false
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: prop:res-collision-upper (Proposition 3.4), the phase-summed
weight is the period average of the actual accepted two-label indicator. -/
private theorem originalPeriodicWeightIndicatorMean (r R γ P k : ℕ) (b : ℤ) :
    originalPeriodicWeightReal d r R γ P k b =
      (d.markPeriod r P k : ℝ)⁻¹ *
        ∑ a : ZMod (d.markPeriod r P k),
          if acceptedOriginalLabels c t r R γ
            (d.periodicMarkLabel r P k a.val)
            (d.periodicMarkLabel r P k (a + (b : ZMod (d.markPeriod r P k))).val)
          then (1 : ℝ) else 0 := by
  unfold originalPeriodicWeightReal
  rw [← mul_sum, sum_comm]
  apply congrArg (fun x : ℝ => (d.markPeriod r P k : ℝ)⁻¹ * x)
  apply sum_congr rfl
  intro a ha
  simpa only [recordedPhaseTest] using recordedPhasePairIndicator d r R γ P k a.val
    (a + (b : ZMod (d.markPeriod r P k))).val

/-- Paper: prop:res-collision-upper (Proposition 3.4), the actual
periodic weight has norm at most one for every signed integer gap.
Both original support tests are retained, so a common zero mark is rejected. -/
theorem originalPeriodicWeightNorm (r R γ P k : ℕ) (b : ℤ) :
    ‖originalPeriodicWeight d r R γ P k b‖ ≤ 1 := by
  let q := d.markPeriod r P k
  letI : NeZero q := ⟨(d.markPeriod_pos r P k).ne'⟩
  let A : ZMod q → ℝ := fun a =>
    if acceptedOriginalLabels c t r R γ
      (d.periodicMarkLabel r P k a.val)
      (d.periodicMarkLabel r P k (a + (b : ZMod q)).val) then 1 else 0
  have hA0 (a : ZMod q) : 0 ≤ A a := by dsimp [A]; split_ifs <;> norm_num
  have hA1 (a : ZMod q) : A a ≤ 1 := by dsimp [A]; split_ifs <;> norm_num
  have hreal : originalPeriodicWeightReal d r R γ P k b =
      (q : ℝ)⁻¹ * ∑ a : ZMod q, A a :=
    originalPeriodicWeightIndicatorMean d r R γ P k b
  have hq : (0 : ℝ) < q := by exact_mod_cast d.markPeriod_pos r P k
  have hzero : 0 ≤ originalPeriodicWeightReal d r R γ P k b := by
    rw [hreal]
    exact mul_nonneg (inv_nonneg.mpr hq.le) (sum_nonneg (fun a _ => hA0 a))
  have hsum : (∑ a : ZMod q, A a) ≤ (q : ℝ) := by
    calc
      _ ≤ ∑ _a : ZMod q, (1 : ℝ) := sum_le_sum (fun a _ => hA1 a)
      _ = _ := by simp
  have hone : originalPeriodicWeightReal d r R γ P k b ≤ 1 := by
    rw [hreal]
    calc
      _ ≤ (q : ℝ)⁻¹ * q := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hq.le)
      _ = 1 := inv_mul_cancel₀ hq.ne'
  rw [originalPeriodicWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hzero]
  exact hone

/-- Paper: prop:res-collision-upper (Proposition 3.4), the finite
positive-representative count of an abstract residue indicator. -/
private theorem positiveIndicatorCountMean {q : ℕ} [NeZero q]
    (A : ZMod q → ℝ) (test : ℕ → Prop)
    (hA : ∀ n : ℕ, A (n : ZMod q) = if test n then 1 else 0) :
    (@Nat.count (fun n => test (n + 1))
      (fun _ => Classical.propDecidable _) q : ℝ) / q =
      (q : ℝ)⁻¹ * ∑ a : ZMod q, A a := by
  have hAshift (n : ℕ) : A ((n : ZMod q) + 1) =
      if test (n + 1) then 1 else 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using hA (n + 1)
  have hshift : (∑ a : ZMod q, A (a + 1)) = ∑ a : ZMod q, A a :=
    Fintype.sum_bijective _ (AddGroup.addRight_bijective (1 : ZMod q)) _ _ (fun _ => rfl)
  have hcount : (@Nat.count (fun n => test (n + 1))
      (fun _ => Classical.propDecidable _) q : ℝ) =
      ∑ a : ZMod q, A (a + 1) := by
    rw [sum_zmod_eq_sum_fin]
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => A ((n : ZMod q) + 1))]
    rw [Nat.count_eq_card_filter_range]
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    simp_rw [hAshift]
  rw [hcount, hshift]
  ring

/-- Paper: prop:res-collision-upper (Proposition 3.4), positive
representatives 1,...,q give exactly the same actual pair weight. -/
private theorem originalPeriodicPositivePairMean (r R γ P k b : ℕ) :
    (@Nat.count (fun n => acceptedOriginalLabels c t r R γ
      (d.periodicMarkLabel r P k (n + 1))
      (d.periodicMarkLabel r P k (n + 1 + b)))
      (fun _ => Classical.propDecidable _) (d.markPeriod r P k) : ℝ) /
      (d.markPeriod r P k : ℝ) =
      originalPeriodicWeightReal d r R γ P k (b : ℤ) := by
  let q := d.markPeriod r P k
  letI : NeZero q := ⟨(d.markPeriod_pos r P k).ne'⟩
  let test : ℕ → Prop := fun n => acceptedOriginalLabels c t r R γ
    (d.periodicMarkLabel r P k n) (d.periodicMarkLabel r P k (n + b))
  let A : ZMod q → ℝ := fun a =>
    if acceptedOriginalLabels c t r R γ
      (d.periodicMarkLabel r P k a.val)
      (d.periodicMarkLabel r P k (a + (b : ZMod q)).val) then 1 else 0
  have hper : Function.Periodic (d.periodicMarkLabel r P k) q :=
    d.periodicMarkLabel_periodic r P k
  have hA (n : ℕ) : A (n : ZMod q) = if test n then 1 else 0 := by
    dsimp only [A, test]
    rw [← Nat.cast_add]
    simp only [ZMod.val_natCast]
    rw [show d.periodicMarkLabel r P k (n % q) = d.periodicMarkLabel r P k n from
      hper.map_mod_nat n,
      show d.periodicMarkLabel r P k ((n + b) % q) = d.periodicMarkLabel r P k (n + b) from
      hper.map_mod_nat (n + b)]
  have hmean : originalPeriodicWeightReal d r R γ P k (b : ℤ) =
      (q : ℝ)⁻¹ * ∑ a : ZMod q, A a := by
    simpa only [Int.cast_natCast] using originalPeriodicWeightIndicatorMean d r R γ P k (b : ℤ)
  rw [hmean]
  exact positiveIndicatorCountMean A test hA

/-- Paper: prop:res-collision-upper (Proposition 3.4), the original
periodic joint-label test on the literal real dyadic source differs
from its full period pair weight by at most `(2q+1)/u`, uniformly in b. -/
theorem originalPeriodicPairAverageError (r R γ P k b : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    ‖sourcesMean u
        (labelPairIndicator (d.periodicMarkLabel r P k) (acceptedOriginalLabels c t r R γ) b) -
      originalPeriodicWeight d r R γ P k (b : ℤ)‖ ≤
      (2 * (d.markPeriod r P k : ℝ) + 1) / u := by
  let test : ℕ → Prop := fun n => acceptedOriginalLabels c t r R γ
    (d.periodicMarkLabel r P k n) (d.periodicMarkLabel r P k (n + b))
  have hper : Function.Periodic test (d.markPeriod r P k) := by
    intro n
    dsimp only [test]
    rw [d.periodicMarkLabel_periodic r P k n,
      show n + d.markPeriod r P k + b = n + b + d.markPeriod r P k by omega,
      d.periodicMarkLabel_periodic r P k (n + b)]
  have h := dyadic_periodic_mean_error test (d.markPeriod_pos r P k) hper hu
  have hm := originalPeriodicPositivePairMean d r R γ P k b
  change (@Nat.count (fun n => test (n + 1))
      (fun _ => Classical.propDecidable _) (d.markPeriod r P k) : ℝ) /
      (d.markPeriod r P k : ℝ) =
      originalPeriodicWeightReal d r R γ P k (b : ℤ) at hm
  rw [hm] at h
  have htest :
      labelPairIndicator (d.periodicMarkLabel r P k) (acceptedOriginalLabels c t r R γ) b =
      fun n => Complex.ofReal (if test n then (1 : ℝ) else 0) := by
    funext n
    dsimp only [labelPairIndicator, test]
    split_ifs <;> simp
  rw [htest]
  change ‖sourcesMean u (fun n => Complex.ofReal (if test n then (1 : ℝ) else 0)) -
    Complex.ofReal (originalPeriodicWeightReal d r R γ P k (b : ℤ))‖ ≤ _
  have hrealMean : sourcesMean u
      (fun n => Complex.ofReal (if test n then (1 : ℝ) else 0)) =
      Complex.ofReal ((∑ n ∈ sample u, if test n then (1 : ℝ) else 0) / u) := by
    unfold sourcesMean
    push_cast
    rfl
  rw [hrealMean, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h

end LambertDigits.Partial
#print axioms LambertDigits.Partial.originalPeriodicWeightNorm
#print axioms LambertDigits.Partial.originalPeriodicPairAverageError
