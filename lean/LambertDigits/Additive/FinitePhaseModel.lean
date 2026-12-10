import LambertDigits.Additive.FinitePhaseAutocorrelation
import LambertDigits.Additive.FixedPeriodCoupling
import LambertDigits.Collision.PeriodicMean

/-! # The real periodic phase test under the genuine two-offset model -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical
namespace LambertDigits.Additive
set_option backward.isDefEq.respectTransparency false
variable {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual phase-equality test on an original natural source. -/
def finiteColorPairTest (σ : ZMod q → ι) (b n : ℕ) : ℂ :=
  Complex.ofReal (if σ (n : ZMod q) = σ ((n + b : ℕ) : ZMod q) then (1 : ℝ) else 0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal phase test is periodic on the full fixed source modulus. -/
theorem finiteColorPairTestPeriodic (σ : ZMod q → ι) (b : ℕ) :
    Function.Periodic (finiteColorPairTest σ b) q := by
  intro n
  simp only [finiteColorPairTest, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every actual original-source phase test has norm at most one. -/
theorem finiteColorPairTestNorm (σ : ZMod q → ι) (b n : ℕ) :
    ‖finiteColorPairTest σ b n‖ ≤ 1 := by
  unfold finiteColorPairTest
  split_ifs <;> norm_num

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Counting positive representatives gives the same exact pair weight as
counting the original residue alphabet including zero. -/
theorem finiteColorPairPositiveCount (σ : ZMod q → ι) (b : ℕ) :
    (@Nat.count (fun n => σ ((n + 1 : ℕ) : ZMod q) =
      σ ((n + 1 + b : ℕ) : ZMod q)) (fun _ => Classical.propDecidable _) q : ℝ) / q =
      finiteColorPairWeightReal σ b := by
  let F : ZMod q → ℝ := fun a => if σ a = σ (a + (b : ZMod q)) then 1 else 0
  have hshift : (∑ a : ZMod q, F (a + 1)) = ∑ a : ZMod q, F a :=
    Fintype.sum_bijective _ (AddGroup.addRight_bijective (1 : ZMod q)) _ _ (fun _ => rfl)
  have hcount : (@Nat.count (fun n => σ ((n + 1 : ℕ) : ZMod q) =
      σ ((n + 1 + b : ℕ) : ZMod q)) (fun _ => Classical.propDecidable _) q : ℝ) =
      ∑ a : ZMod q, F (a + 1) := by
    rw [sum_zmod_eq_sum_fin]
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => F ((n : ZMod q) + 1))]
    rw [Nat.count_eq_card_filter_range]
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      F, Nat.cast_add, Nat.cast_one]
  rw [hcount, hshift, finiteColorPairWeightRealEq]
  simp only [F, Int.cast_natCast]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The real dyadic source average differs from its fixed-period pair mean
by at most `(2q+1)/u`, uniformly in the source gap. -/
theorem finiteColorPairAverageError (σ : ZMod q → ι) (b : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    ‖sourcesMean u (finiteColorPairTest σ b) - finiteColorPairWeight σ b‖ ≤
      (2 * (q : ℝ) + 1) / u := by
  let P : ℕ → Prop := fun n => σ (n : ZMod q) = σ ((n + b : ℕ) : ZMod q)
  have hper : Function.Periodic P q := by
    intro n
    simp only [P, Nat.cast_add, ZMod.natCast_self, add_zero]
  have h := dyadic_periodic_mean_error P
    (Nat.pos_of_ne_zero (NeZero.ne q)) hper hu
  have hm := finiteColorPairPositiveCount σ b
  change (@Nat.count (fun n => P (n + 1)) (fun _ => Classical.propDecidable _) q : ℝ) / q =
    finiteColorPairWeightReal σ b at hm
  rw [hm] at h
  change ‖sourcesMean u (fun n => Complex.ofReal (if P n then (1 : ℝ) else 0)) -
    Complex.ofReal (finiteColorPairWeightReal σ b)‖ ≤ _
  rw [sources_mean_of_real u (fun n => if P n then (1 : ℝ) else 0),
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsum : (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, if P n then (1 : ℝ) else 0) =
      ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
        @ite ℝ (P n) (Classical.propDecidable (P n)) 1 0 := by
    change (∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, _) = _
    apply sum_congr rfl
    intro n hn
    split_ifs <;> rfl
  rw [hsum]
  exact h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual periodic phase test is transferred with its exact period
weight. The error contains no factor equal to the number of source classes. -/
theorem finiteColorWeightedModelUniform (σ : ZMod q → ι) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X → ∀ F : ℤ → ℂ, ∀ M : ℝ,
      (∀ j, ‖F j‖ ≤ M) →
        ‖sourcesMean u (fun n => finiteColorPairTest σ b n *
            F (middlePrimeDifference X u n b)) -
          finiteColorPairWeight σ b * poissonDifferenceMean
            (ModelImport.mean (twoShiftPrimeWindow X u)) F‖ ≤
          M * (16 / lambda X ^ 4 + (2 * (q : ℝ) + 1) / u) := by
  filter_upwards [fixedPeriodWeightedModelUniform (Nat.pos_of_ne_zero (NeZero.ne q)),
    tendsto_sqrt_atTop.eventually_ge_atTop 1] with X hmodel hsqrt
  intro u hu b hb hbH F M hF
  have hM : 0 ≤ M := (norm_nonneg (F 0)).trans (hF 0)
  have hup : 0 < u := lt_of_lt_of_le zero_lt_one (hsqrt.trans hu.1)
  have ht := hmodel u hu b hb hbH (finiteColorPairTest σ b)
    (finiteColorPairTestNorm σ b) (finiteColorPairTestPeriodic σ b) F M hF
  have hmean := finiteColorPairAverageError σ b (hsqrt.trans hu.1)
  have hpoi := norm_poisson_difference_mean_le (ModelImport.mean_nonneg (twoShiftPrimeWindow X u)) F hF
  have hprod : ‖sourcesMean u (finiteColorPairTest σ b) *
      poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u)) F -
      finiteColorPairWeight σ b *
        poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u)) F‖ ≤
        ((2 * (q : ℝ) + 1) / u) * M := by
    rw [← sub_mul, norm_mul]
    exact mul_le_mul hmean hpoi (norm_nonneg _) (by positivity)
  calc
    _ ≤ ‖sourcesMean u (fun n => finiteColorPairTest σ b n *
        F (middlePrimeDifference X u n b)) -
      sourcesMean u (finiteColorPairTest σ b) *
        poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u)) F‖ +
      ‖sourcesMean u (finiteColorPairTest σ b) *
        poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u)) F -
      finiteColorPairWeight σ b *
        poissonDifferenceMean (ModelImport.mean (twoShiftPrimeWindow X u)) F‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 16 * M / lambda X ^ 4 + ((2 * (q : ℝ) + 1) / u) * M := add_le_add ht hprod
    _ = _ := by ring

end LambertDigits.Additive
