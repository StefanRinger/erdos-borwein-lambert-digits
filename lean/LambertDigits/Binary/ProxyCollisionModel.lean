import LambertDigits.Binary.FiniteSources
import LambertDigits.Collision.MarksClassesMean

/-!
# Existing two-source Poisson coupling at a separate quotient target

The source gap and the prescribed omega difference are independent
parameters. This is the precise model interface needed after congruence
division of scaled proxy collisions. Fixed finite valuation labels enter
as genuinely periodic source weights; every original residue class keeps
its actual empirical mass. This proves the middle-prime model comparison,
not the remaining replacement of full omega or its summed collision law.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Binary.ProxyCollisionModel
open LambertDigits.Collision LambertDigits.Binary.FiniteEncoding

theorem fixedModulus_twoSourceCoupling (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform)
    {Q : ℕ} (hQ : 0 < Q) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X → ∀ s : Fin Q,
        Nonempty (LambertDigits.Arithmetic.Model.ModelImport.CountCoupling u (lambda X) Q
          (twoShiftSet b) (twoShiftPrimeWindow X u) s) := by
  obtain ⟨N₀, ξ₀, _, _, hUniform⟩ := hModell
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop (max N₀ 2),
    lambda_tendsto.eventually_ge_atTop (max ξ₀ 2),
    eventually_lambda_le_two_loglog_u,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      Real.tendsto_sqrt_atTop).eventually_ge_atTop (Q : ℝ),
    ((tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp
      lambda_tendsto).eventually_ge_atTop (Q : ℝ)] with X hsqrt hlam hlog hQpow hQlam
  intro u hu b hb hbH s
  change (Q : ℝ) ≤ lambda X ^ 12 at hQlam
  have huN : N₀ ≤ u := (le_max_left N₀ 2).trans (hsqrt.trans hu.1)
  have hu2 : 2 ≤ u := (le_max_right N₀ 2).trans (hsqrt.trans hu.1)
  have hξ : ξ₀ ≤ lambda X := (le_max_left ξ₀ 2).trans hlam
  have hlam2 : 2 ≤ lambda X := (le_max_right ξ₀ 2).trans hlam
  obtain ⟨hT, hdiam⟩ := two_shift_parameter hlam2 hb hbH
  have hQu : (Q : ℝ) ≤ u ^ (1 / 8 : ℝ) := hQpow.trans
    (Real.rpow_le_rpow (Real.sqrt_nonneg X) hu.1 (by norm_num))
  apply hUniform u (lambda X) huN hξ (hlog u hu.1) Q hQ hQu
    (twoShiftSet b) (twoShiftPrimeWindow X u) hT hdiam
  · intro p hp
    obtain ⟨hprime, hlow, hhigh, _⟩ := two_shift_prime_window_mem (by linarith) hp
    refine ⟨hprime, hlow, hhigh, (hprime.coprime_iff_not_dvd).mpr ?_⟩
    intro hdiv
    have hpQ : (p : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.le_of_dvd hQ hdiv
    linarith

/-- The same fixed modulus works for every bounded test and every
admissible source gap. The target difference is an arbitrary integer. -/
theorem periodic_quotient_test_uniform (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform)
    {Q : ℕ} (hQ : 0 < Q) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X →
      ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → Function.Periodic g Q →
      ∀ (target : ℤ) (F : ℝ → ℂ) (M : ℝ), (∀ x, ‖F x‖ ≤ M) →
        ‖sourcesMean u (fun n => g n * F
          ((meanCount X u (n + b) : ℝ) - (meanCount X u n : ℝ) - target)) -
          sourcesMean u g *
            poissonDifferenceMean (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u))
              (fun j => F ((j : ℝ) - target))‖ ≤ 16 * M / lambda X ^ 4 := by
  filter_upwards [fixedModulus_twoSourceCoupling hModell hQ,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (2 * (Q : ℝ))]
    with X hCoupling hsize
  intro u hu b hb hbH g hg hperiod target F M hF
  have hQu : 2 * (Q : ℝ) ≤ u := hsize.trans hu.1
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hu1 : 1 ≤ u := by linarith
  let C := fun s : Fin Q => (hCoupling u hu b hb hbH s).some
  have hS (s : Fin Q) : (LambertDigits.Arithmetic.Model.ModelImport.probe u Q s).Nonempty :=
    LambertDigits.Arithmetic.Model.initial_class_nonempty hQ hQu
  have hh := model_test_periodic_weight hu1 hQ C hS g hg hperiod
    (fun z => F ((twoDifference b z : ℝ) - target)) (fun z => hF _)
  rw [poisson_vector_mean_two (by omega : b ≠ 0) (twoShiftPrimeWindow X u)
    (fun j : ℤ => F ((j : ℝ) - target))] at hh
  have he : sourcesMean u (fun n => g n * F
      ((twoDifference b (LambertDigits.Arithmetic.Model.ModelImport.count
        (twoShiftSet b) (twoShiftPrimeWindow X u) n) : ℝ) - target)) =
      sourcesMean u (fun n => g n * F
        ((meanCount X u (n + b) : ℝ) - (meanCount X u n : ℝ) - target)) := by
    unfold sourcesMean
    congr 1
    apply sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by
      have hpos := (mem_Ioc.mp hn).1
      omega
    dsimp only
    rw [two_difference_count (by linarith : 0 ≤ u) hn0]
    simp only [Int.cast_sub, Int.cast_natCast]
  rwa [he] at hh

def pairIndicator {A : Type*} (f : ℕ → A) (P : A → A → Prop) (b n : ℕ) : ℂ :=
  if P (f n) (f (n + b)) then 1 else 0

theorem pairIndicator_norm_le_one {A : Type*} (f : ℕ → A)
    (P : A → A → Prop) (b n : ℕ) : ‖pairIndicator f P b n‖ ≤ 1 := by
  unfold pairIndicator
  split_ifs <;> norm_num

theorem pairIndicator_periodic {A : Type*} (f : ℕ → A) {Q : ℕ}
    (hper : Function.Periodic f Q) (P : A → A → Prop) (b : ℕ) :
    Function.Periodic (pairIndicator f P b) Q := by
  intro n
  unfold pairIndicator
  rw [show n + Q + b = (n + b) + Q by omega, hper n, hper (n + b)]

theorem finiteLabel_pairIndicator_eq_source {sites S₀ : Finset ℕ} {k q b n : ℕ}
    (hq : 0 < q) (hprime : ∀ p ∈ sites, p.Prime) (hn : 0 < n)
    (P : (FiniteValuationConfig sites S₀ k × ℕ) →
      (FiniteValuationConfig sites S₀ k × ℕ) → Prop) :
    pairIndicator (periodicFiniteLabel sites S₀ k q) P b n =
      pairIndicator (finiteValuationLabel sites S₀ k q) P b n := by
  unfold pairIndicator
  rw [periodicFiniteLabel_eq_source hq hprime hn,
    periodicFiniteLabel_eq_source hq hprime (show 0 < n + b by omega)]

/-- The actual finite local dataset, including the source phase, is a
valid periodic weight in the ordinary-frequency quotient model. -/
theorem finiteLabel_quotient_test_uniform (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform)
    {sites S₀ : Finset ℕ} {k q : ℕ}
    (hq : 0 < q) (hprime : ∀ p ∈ sites, p.Prime) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X →
      ∀ P : (FiniteValuationConfig sites S₀ k × ℕ) →
        (FiniteValuationConfig sites S₀ k × ℕ) → Prop,
      ∀ (target : ℤ) (F : ℝ → ℂ) (M : ℝ), (∀ x, ‖F x‖ ≤ M) →
        ‖sourcesMean u (fun n =>
          pairIndicator (finiteValuationLabel sites S₀ k q) P b n * F
            ((meanCount X u (n + b) : ℝ) - (meanCount X u n : ℝ) - target)) -
          sourcesMean u (pairIndicator (finiteValuationLabel sites S₀ k q) P b) *
            poissonDifferenceMean (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u))
              (fun j => F ((j : ℝ) - target))‖ ≤ 16 * M / lambda X ^ 4 := by
  have hL : 0 < finiteLabelPeriod sites k q := Nat.mul_pos hq (valuationPeriod_pos k hprime)
  filter_upwards [periodic_quotient_test_uniform hModell hL] with X hX
  intro u hu b hb hbH P target F M hF
  have hh := hX u hu b hb hbH
    (pairIndicator (periodicFiniteLabel sites S₀ k q) P b)
    (pairIndicator_norm_le_one _ P b)
    (pairIndicator_periodic _ (periodicFiniteLabel_periodic sites S₀ k q) P b)
    target F M hF
  have he (G : ℕ → ℂ) : sourcesMean u (fun n =>
      pairIndicator (periodicFiniteLabel sites S₀ k q) P b n * G n) =
      sourcesMean u (fun n => pairIndicator (finiteValuationLabel sites S₀ k q) P b n * G n) := by
    unfold sourcesMean
    congr 1
    apply sum_congr rfl
    intro n hn
    have hn0 : 0 < n := by
      have hpos := (mem_Ioc.mp hn).1
      omega
    dsimp only
    rw [finiteLabel_pairIndicator_eq_source hq hprime hn0 P]
  have he₀ : sourcesMean u (pairIndicator (periodicFiniteLabel sites S₀ k q) P b) =
      sourcesMean u (pairIndicator (finiteValuationLabel sites S₀ k q) P b) := by
    simpa only [mul_one] using he (fun _ => 1)
  rw [he, he₀] at hh
  exact hh

#print axioms fixedModulus_twoSourceCoupling
#print axioms periodic_quotient_test_uniform
#print axioms finiteLabel_quotient_test_uniform

end LambertDigits.Binary.ProxyCollisionModel
