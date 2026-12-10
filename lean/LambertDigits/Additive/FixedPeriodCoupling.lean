import LambertDigits.Collision.MarksClassesMean
import LambertDigits.Sieve.Endpoints

/-! # The proved sieve coupling on any fixed original residue modulus -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Arithmetic.Model.ModelImport
open scoped BigOperators Topology Classical
namespace LambertDigits.Additive
set_option backward.isDefEq.respectTransparency false

/-- The actual signed middle-prime count difference, with no truncation
of subtraction in the natural numbers. -/
def middlePrimeDifference (X u : ℝ) (n b : ℕ) : ℤ :=
  (meanCount X u (n + b) : ℤ) - (meanCount X u n : ℤ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every fixed positive residue modulus satisfies the actual sieve-model
conditions on every inner real scale, before any source test is chosen. -/
theorem fixedPeriodCouplingEventually {q : ℕ} (hq : 0 < q) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X → ∀ a : Fin q,
        Nonempty (CountCoupling u (lambda X) q
          (twoShiftSet b) (twoShiftPrimeWindow X u) a) := by
  obtain ⟨N₀, ξ₀, _hN₀, _hξ₀, hUniform⟩ := LambertDigits.Sieve.model_lemma26_uniform
  have hqp : Tendsto (fun X : ℝ => (sqrt X) ^ (1 / 8 : ℝ)) atTop atTop :=
    (_root_.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_sqrt_atTop
  have hcut : Tendsto (fun X => lambda X ^ (12 : ℕ)) atTop atTop :=
    (tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp lambda_tendsto
  filter_upwards [tendsto_sqrt_atTop.eventually_ge_atTop (max N₀ 2),
    lambda_tendsto.eventually_ge_atTop (max ξ₀ 2),
    eventually_lambda_le_two_loglog_u, hqp.eventually_ge_atTop (q : ℝ),
    hcut.eventually_ge_atTop (q : ℝ)] with X hsqrt hlam hlog hqpow hqcut
  intro u hu b hb hbH a
  have huN : N₀ ≤ u := (le_max_left N₀ 2).trans (hsqrt.trans hu.1)
  have hu2 : 2 ≤ u := (le_max_right N₀ 2).trans (hsqrt.trans hu.1)
  have hξ : ξ₀ ≤ lambda X := (le_max_left ξ₀ 2).trans hlam
  have hlam2 : 2 ≤ lambda X := (le_max_right ξ₀ 2).trans hlam
  obtain ⟨hT, hdiam⟩ := two_shift_parameter hlam2 hb hbH
  refine hUniform u (lambda X) huN hξ (hlog u hu.1) q hq
    (hqpow.trans (Real.rpow_le_rpow (sqrt_nonneg X) hu.1 (by norm_num)))
    (twoShiftSet b) (twoShiftPrimeWindow X u) hT hdiam ?_ a
  intro p hp
  obtain ⟨hpprime, hlow, hhigh, _⟩ := two_shift_prime_window_mem (by linarith) hp
  have hqpN : q < p := by exact_mod_cast hqcut.trans_lt hlow
  refine ⟨hpprime, hlow, hhigh, ?_⟩
  apply hpprime.coprime_iff_not_dvd.mpr
  intro hd
  exact (not_le_of_gt hqpN) (Nat.le_of_dvd hq hd)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal periodic source test is transferred with its original class
masses. No uniformity of a phase within each cell is asserted. -/
theorem fixedPeriodWeightedModel {q : ℕ} (hq : 0 < q) {X u : ℝ} {b : ℕ}
    (hu : 1 ≤ u) (hb : b ≠ 0)
    (C : ∀ a : Fin q, CountCoupling u (lambda X) q
      (twoShiftSet b) (twoShiftPrimeWindow X u) a)
    (hS : ∀ a : Fin q, (probe u q a).Nonempty)
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (hperiod : Function.Periodic g q)
    (F : ℤ → ℂ) {M : ℝ} (hF : ∀ j, ‖F j‖ ≤ M) :
    ‖sourcesMean u (fun n => g n * F (middlePrimeDifference X u n b)) -
      sourcesMean u g * poissonDifferenceMean
        (mean (twoShiftPrimeWindow X u)) F‖ ≤ 16 * M / lambda X ^ 4 := by
  have h := model_test_periodic_weight hu hq C hS g hg hperiod
    (fun z => F (twoDifference b z)) (fun z => hF _)
  rw [poisson_vector_mean_two hb] at h
  have he : sourcesMean u (fun n => g n * F (twoDifference b
      (count (twoShiftSet b) (twoShiftPrimeWindow X u) n))) =
      sourcesMean u (fun n => g n * F (middlePrimeDifference X u n b)) := by
    unfold sourcesMean
    congr 1
    apply sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by have hi := (mem_Ioc.mp hn).1; omega
    dsimp only
    rw [two_difference_count (by linarith : 0 ≤ u) hn0]
    rfl
  rwa [he] at h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The genuine fixed-period weighted two-Poisson test holds simultaneously
for all bounded tests and all positive gaps at every inner real scale. -/
theorem fixedPeriodWeightedModelUniform {q : ℕ} (hq : 0 < q) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X →
      ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → Function.Periodic g q →
      ∀ F : ℤ → ℂ, ∀ M : ℝ, (∀ j, ‖F j‖ ≤ M) →
        ‖sourcesMean u (fun n => g n * F (middlePrimeDifference X u n b)) -
          sourcesMean u g * poissonDifferenceMean
            (mean (twoShiftPrimeWindow X u)) F‖ ≤ 16 * M / lambda X ^ 4 := by
  filter_upwards [fixedPeriodCouplingEventually hq,
    tendsto_sqrt_atTop.eventually_ge_atTop (4 * (q : ℝ)),
    tendsto_sqrt_atTop.eventually_ge_atTop 1] with X hC hQ hsqrt
  intro u hu b hb hbH g hg hperiod F M hF
  let C := fun a : Fin q => (hC u hu b hb hbH a).some
  have hS (a : Fin q) : (probe u q a).Nonempty := by
    apply initial_class_nonempty hq
    have hh := hQ.trans hu.1
    linarith [Nat.cast_nonneg (α := ℝ) q]
  exact fixedPeriodWeightedModel hq (hsqrt.trans hu.1) (by omega) C hS g hg hperiod F hF

end LambertDigits.Additive
