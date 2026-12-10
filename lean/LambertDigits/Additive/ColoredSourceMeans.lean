import LambertDigits.Additive.ColoredPoissonBudget
import LambertDigits.Arithmetic.Model.CollisionTransfer

/-! # Exact source means of the genuine coloured coupling

These adapters retain the original arithmetic marginal, the common residue
class, and the actual dependent remainder. They use only the general bounded
expectation lemmas from `LambertDigits.Arithmetic.Model.CollisionTransfer`.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The coloured coupling has exactly its specified arithmetic source marginal. -/
theorem coloredSourceMarginal {B : Type} [Fintype B]
    {N ξ : ℝ} {Q : ℕ} {T primes : Finset ℕ} {color : ↥primes → B}
    {a : Fin Q} (K : ColorModelCoupling N ξ Q T primes color a) (n : ℕ) :
    (K.law.image Prod.fst).mass n =
      if n ∈ probe N Q a then (1 : ℝ) / (probe N Q a).card else 0 := by
  rw [DiscreteDistribution.image_fst_mass]
  exact K.arith_marginal n

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every positive-mass coupled point has the actual arithmetic residue class. -/
theorem coloredSourceSupport {B : Type} [Fintype B]
    {N ξ : ℝ} {Q : ℕ} {T primes : Finset ℕ} {color : ↥primes → B}
    {a : Fin Q} (K : ColorModelCoupling N ξ Q T primes color a)
    (nz : ℕ × (Offset T × B → ℕ)) (hnz : K.law.mass nz ≠ 0) :
    nz.1 ∈ probe N Q a := by
  have hm : (K.law.image Prod.fst).mass nz.1 ≠ 0 :=
    (DiscreteDistribution.image_mass_ne_zero_iff K.law Prod.fst nz.1).mpr
      ⟨nz, rfl, hnz⟩
  rw [coloredSourceMarginal K] at hm
  by_contra hn
  exact hm (if_neg hn)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Bounded source observations under the real coloured coupling have their
literal finite AP mean, with no change of source distribution. -/
theorem coloredSourceMean {B : Type} [Fintype B]
    {N ξ : ℝ} {Q : ℕ} {T primes : Finset ℕ} {color : ↥primes → B}
    {a : Fin Q} (K : ColorModelCoupling N ξ Q T primes color a)
    (f : ℕ → ℝ) (R : ℝ) (hf0 : ∀ n, 0 ≤ f n) (hfR : ∀ n, f n ≤ R) :
    K.law.mean (fun nz => f nz.1) = classesMean N Q a.val f := by
  rw [K.law.mean_fst_bounded f R hf0 hfR]
  simp_rw [coloredSourceMarginal K]
  rw [tsum_eq_sum (s := probe N Q a)
    (fun n hn => by simp only [if_neg hn, zero_mul])]
  unfold classesMean
  rw [sum_div]
  apply sum_congr rfl
  intro n hn
  have hn' : n ∈ probe N Q a := hn
  rw [if_pos hn']
  unfold probe
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Uniform class averaging of the genuine coloured source is exactly the
original two-stage arithmetic sample mean. -/
theorem coloredSourceMixtureMean {B : Type} [Fintype B]
    {N ξ : ℝ} {Q : ℕ} {T primes : Finset ℕ} {color : ↥primes → B}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes color a)
    (f : ℕ → ℝ) (R : ℝ) (hf0 : ∀ n, 0 ≤ f n) (hfR : ∀ n, f n ≤ R) :
    (1 / (Q : ℝ)) * ∑ a : Fin Q, (K a).law.mean (fun nz => f nz.1) =
      samplesMean N Q f := by
  simp_rw [coloredSourceMean _ f R hf0 hfR]
  rw [Fin.sum_univ_eq_sum_range (fun a => classesMean N Q a f)]
  rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
A bounded actual coupled observation can be dominated by a bounded source
observation only on the true support; zero-mass points cost nothing. -/
theorem coloredMeanLeSourceMean {B : Type} [Fintype B]
    {N ξ : ℝ} {Q : ℕ} {T primes : Finset ℕ} {color : ↥primes → B}
    {a : Fin Q} (K : ColorModelCoupling N ξ Q T primes color a)
    (f : ℕ × (Offset T × B → ℕ) → ℝ) (F : ℕ → ℝ) (R : ℝ)
    (hf0 : ∀ nz, 0 ≤ f nz) (hfR : ∀ nz, f nz ≤ R)
    (hF0 : ∀ n, 0 ≤ F n) (hFR : ∀ n, F n ≤ R)
    (hle : ∀ nz, K.law.mass nz ≠ 0 → f nz ≤ F nz.1) :
    K.law.mean f ≤ classesMean N Q a.val F := by
  rw [← coloredSourceMean K F R hF0 hFR]
  apply Summable.tsum_le_tsum _ (K.law.mean_summable_bounded f R hf0 hfR)
    (K.law.mean_summable_bounded (fun nz => F nz.1) R
      (fun nz => hF0 nz.1) (fun nz => hFR nz.1))
  intro nz
  by_cases hm : K.law.mass nz = 0
  · simp only [hm, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (hle nz hm) (K.law.nonneg nz)

end LambertDigits.Additive
