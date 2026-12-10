import LambertDigits.Collision.Foundations
import LambertDigits.Arithmetic.Model.Foundations
import LambertDigits.Digits.Laws.MarksMoment
import LambertDigits.Digits.Laws.Phases
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Multiplicative tests for the correlation theorem

The binary case has `r=t=1`.
The tests use literally the existing distinct prime factor count,
2-adic divisor-count valuation and odd divisor-count mark. All properties
in this module are elementary theorems; the correlation theorem itself
is not assumed here.

Multiplicativity is on coprime arguments. At higher prime powers,
no identity with a power of the prime value is asserted or assumed.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

theorem ePhase_eq_phaseChar (x : ℝ) : ePhase x = LambertDigits.Digits.Laws.phaseChar x := by
  unfold ePhase LambertDigits.Digits.Laws.phaseChar
  rw [mul_comm]

@[simp] theorem norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := by
  rw [ePhase_eq_phaseChar, LambertDigits.Digits.Laws.norm_phaseChar]

@[simp] theorem ePhase_zero : ePhase 0 = 1 := by
  rw [ePhase_eq_phaseChar, LambertDigits.Digits.Laws.phaseChar_zero]

theorem ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  simp only [ePhase_eq_phaseChar, LambertDigits.Digits.Laws.phaseChar_add]

theorem continuous_ePhase : Continuous ePhase := by
  have he : ePhase = LambertDigits.Digits.Laws.phaseChar := funext ePhase_eq_phaseChar
  rw [he]
  exact LambertDigits.Digits.Laws.continuous_phaseChar

/-- A general elementary step: an additive exponent gives a multiplicative
test bounded by one. -/
theorem additive_exponential_oneBoundedMultiplicative (E : ℕ → ℕ)
    (hE1 : E 1 = 0)
    (hE : ∀ m n : ℕ, m.Coprime n → E (m * n) = E m + E n)
    (θ : ℝ) :
    OneBoundedMultiplicative (fun n => ePhase (θ * (E n : ℝ))) := by
  refine ⟨fun n => (norm_ePhase _).le, ?_, ?_⟩
  · simp [hE1]
  · intro m n hmn
    change ePhase (θ * (E (m * n) : ℝ)) =
      ePhase (θ * (E m : ℝ)) * ePhase (θ * (E n : ℝ))
    rw [hE m n hmn, Nat.cast_add, mul_add, ePhase_add]

/-- The unmarked test from Proposition. The outer parameter `X`
occurs only in the choice of `θ`, not in the variable `n`.
-/
def omegaTest (θ : ℝ) (n : ℕ) : ℂ := ePhase (θ * (LambertDigits.Arithmetic.Model.omega n : ℝ))

@[simp] theorem norm_omegaTest (θ : ℝ) (n : ℕ) : ‖omegaTest θ n‖ = 1 :=
  norm_ePhase _

theorem omegaTest_oneBoundedMultiplicative (θ : ℝ) :
    OneBoundedMultiplicative (omegaTest θ) := by
  apply additive_exponential_oneBoundedMultiplicative LambertDigits.Arithmetic.Model.omega
  · simp [LambertDigits.Arithmetic.Model.omega]
  · intro m n hmn
    exact ArithmeticFunction.cardDistinctFactors_mul hmn

@[simp] theorem omegaTest_prime (θ : ℝ) {p : ℕ} (hp : p.Prime) :
    omegaTest θ p = ePhase θ := by
  simp only [omegaTest, LambertDigits.Arithmetic.Model.omega,
    ArithmeticFunction.cardDistinctFactors_apply_prime hp, Nat.cast_one, mul_one]

theorem continuous_omegaTest_frequency (n : ℕ) :
    Continuous (fun θ : ℝ => omegaTest θ n) :=
  continuous_ePhase.comp (continuous_id.mul continuous_const)

/-- The existing divisor count is multiplicative on coprime arguments. -/
theorem tau_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) :
    LambertDigits.Digits.Foundation.BinaryObstruction.tau (m * n) =
      LambertDigits.Digits.Foundation.BinaryObstruction.tau m * LambertDigits.Digits.Foundation.BinaryObstruction.tau n :=
  hmn.card_divisors_mul

@[simp] theorem tau_one : LambertDigits.Digits.Foundation.BinaryObstruction.tau 1 = 1 := by
  simp [LambertDigits.Digits.Foundation.BinaryObstruction.tau]

@[simp] theorem tau_prime {p : ℕ} (hp : p.Prime) : LambertDigits.Digits.Foundation.BinaryObstruction.tau p = 2 := by
  simp [LambertDigits.Digits.Foundation.BinaryObstruction.tau, hp.divisors, Ne.symm hp.ne_one]

@[simp] theorem vTau_one : LambertDigits.Digits.Laws.vTau 1 = 0 := by
  simp [LambertDigits.Digits.Laws.vTau]

@[simp] theorem vTau_prime {p : ℕ} (hp : p.Prime) : LambertDigits.Digits.Laws.vTau p = 1 := by
  simp [LambertDigits.Digits.Laws.vTau, tau_prime hp]

@[simp] theorem markU_one : LambertDigits.Digits.Laws.markU 1 = 1 := by
  simp [LambertDigits.Digits.Laws.markU]

@[simp] theorem markU_prime {p : ℕ} (hp : p.Prime) : LambertDigits.Digits.Laws.markU p = 1 := by
  simp [LambertDigits.Digits.Laws.markU, tau_prime hp, vTau_prime hp]

private theorem padicValNat_two_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 2 (a * b) = padicValNat 2 a + padicValNat 2 b := by
  simpa only [Nat.factorization_def _ Nat.prime_two, Finsupp.add_apply] using
    congrArg (fun f : ℕ →₀ ℕ => f 2) (Nat.factorization_mul ha hb)

theorem vTau_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) :
    LambertDigits.Digits.Laws.vTau (m * n) = LambertDigits.Digits.Laws.vTau m + LambertDigits.Digits.Laws.vTau n := by
  by_cases hm : m = 0
  · subst m
    have hn : n = 1 := by simpa using hmn
    subst n
    simp
  by_cases hn : n = 0
  · subst n
    have hm : m = 1 := by simpa using hmn
    subst m
    simp
  unfold LambertDigits.Digits.Laws.vTau
  rw [tau_mul_of_coprime hmn]
  exact padicValNat_two_mul (LambertDigits.Digits.Laws.tau_pos hm).ne' (LambertDigits.Digits.Laws.tau_pos hn).ne'

theorem markU_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) :
    LambertDigits.Digits.Laws.markU (m * n) = LambertDigits.Digits.Laws.markU m * LambertDigits.Digits.Laws.markU n := by
  simp only [LambertDigits.Digits.Laws.markU_eq_ordCompl, tau_mul_of_coprime hmn, Nat.ordCompl_mul]

private theorem padicValNat_two_prod {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ S, f i ≠ 0) :
    padicValNat 2 (∏ i ∈ S, f i) = ∑ i ∈ S, padicValNat 2 (f i) := by
  classical
  revert hf
  induction S using Finset.induction_on with
  | empty => intro hf; simp
  | @insert i S hi ih =>
    intro hf
    have hi0 := hf i (mem_insert_self i S)
    have hS : ∀ j ∈ S, f j ≠ 0 := fun j hj => hf j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi,
      padicValNat_two_mul hi0 (Finset.prod_ne_zero_iff.mpr hS), ih hS]

theorem padicValNat_two_succ_le (v : ℕ) : padicValNat 2 (v + 1) ≤ v := by
  have hpow : 2 ^ padicValNat 2 (v + 1) ≤ v + 1 :=
    Nat.le_of_dvd (Nat.succ_pos v) pow_padicValNat_dvd
  have hlt := Nat.lt_two_pow_self (n := padicValNat 2 (v + 1))
  omega

/-- The marked exponents are bounded by exactly the Ω from moment (3.32);
no additional bound is needed at any prime power. -/
theorem vTau_le_cardFactors (n : ℕ) :
    LambertDigits.Digits.Laws.vTau n ≤ ArithmeticFunction.cardFactors n := by
  by_cases hn : n = 0
  · subst n
    simp [LambertDigits.Digits.Laws.vTau, LambertDigits.Digits.Foundation.BinaryObstruction.tau]
  unfold LambertDigits.Digits.Laws.vTau LambertDigits.Digits.Foundation.BinaryObstruction.tau
  rw [Nat.card_divisors hn, padicValNat_two_prod _ _ (fun p hp => Nat.succ_ne_zero _)]
  simp only [ArithmeticFunction.cardFactors_eq_sum_factorization,
    Finsupp.sum, Nat.support_factorization]
  exact sum_le_sum (fun p hp => padicValNat_two_succ_le _)

/-- The actual marked test, paper 2452. For τ, `U(1)=1` and `E(1)=0`,
so the additional normalization of 2457–2459 is the identity. -/
def tauCharacterTest {q : ℕ} (χ : DirichletCharacter ℂ q) (θ : ℝ) (n : ℕ) : ℂ :=
  χ (LambertDigits.Digits.Laws.markU n : ZMod q) * ePhase (θ * (LambertDigits.Digits.Laws.vTau n : ℝ))

theorem norm_tauCharacterTest_le_one {q : ℕ} (χ : DirichletCharacter ℂ q)
    (θ : ℝ) (n : ℕ) : ‖tauCharacterTest χ θ n‖ ≤ 1 := by
  rw [tauCharacterTest, norm_mul, norm_ePhase, mul_one]
  exact χ.norm_le_one _

@[simp] theorem tauCharacterTest_one {q : ℕ} (χ : DirichletCharacter ℂ q) (θ : ℝ) :
    tauCharacterTest χ θ 1 = 1 := by
  simp [tauCharacterTest]

theorem tauCharacterTest_oneBoundedMultiplicative {q : ℕ}
    (χ : DirichletCharacter ℂ q) (θ : ℝ) :
    OneBoundedMultiplicative (tauCharacterTest χ θ) := by
  refine ⟨norm_tauCharacterTest_le_one χ θ, tauCharacterTest_one χ θ, ?_⟩
  intro m n hmn
  simp only [tauCharacterTest, markU_mul_of_coprime hmn, vTau_mul_of_coprime hmn,
    Nat.cast_mul, map_mul, Nat.cast_add, mul_add, ePhase_add]
  ring

@[simp] theorem tauCharacterTest_prime {q : ℕ} (χ : DirichletCharacter ℂ q)
    (θ : ℝ) {p : ℕ} (hp : p.Prime) : tauCharacterTest χ θ p = ePhase θ := by
  simp [tauCharacterTest, markU_prime hp, vTau_prime hp]

theorem continuous_tauCharacterTest_frequency {q : ℕ}
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    Continuous (fun θ : ℝ => tauCharacterTest χ θ n) :=
  continuous_const.mul (continuous_ePhase.comp (continuous_id.mul continuous_const))

#print axioms omegaTest_oneBoundedMultiplicative
#print axioms omegaTest_prime
#print axioms tauCharacterTest_oneBoundedMultiplicative
#print axioms tauCharacterTest_prime
#print axioms vTau_le_cardFactors

end LambertDigits.Collision
