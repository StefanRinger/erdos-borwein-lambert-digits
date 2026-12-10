import LambertDigits.Primes.ShortSums.PowerSumsJacobi
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Int.ModEq

/-!
# Nonsingular unique lifting of power-sum congruences

The Taylor calculation uses the existing polynomial Taylor remainder.
The separate number-theoretic step cancels the common power `p^a`
and uses nonsingularity of the moment matrix modulo `p`.

This is only the nonsingular lifting step. Singular residue classes
and the global mean-value iteration remain separate open tasks.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- Taylor expansion of a monomial modulo the next prime power.
For this individual congruence, `p` need not yet be prime. -/
theorem power_add_primePower_modEq (p a j : ℕ) (ha : 1 ≤ a) (x h : ℤ) :
    x ^ (j + 1) + (p : ℤ) ^ a * (((j + 1 : ℕ) : ℤ) * x ^ j * h) ≡
      (x + (p : ℤ) ^ a * h) ^ (j + 1) [ZMOD (p : ℤ) ^ (a + 1)] := by
  obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add
    (Polynomial.X ^ (j + 1) : Polynomial ℤ) x ((p : ℤ) ^ a * h)
  simp only [Polynomial.derivative_X_pow_succ, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hc
  have hsq : (p : ℤ) ^ (a + 1) ∣ ((p : ℤ) ^ a * h) ^ 2 := by
    rw [mul_pow, ← pow_mul]
    exact (pow_dvd_pow (p : ℤ) (by omega : a + 1 ≤ a * 2)).trans
      (dvd_mul_right _ _)
  apply Int.modEq_iff_dvd.mpr
  have heq : (x + (p : ℤ) ^ a * h) ^ (j + 1) -
      (x ^ (j + 1) + (p : ℤ) ^ a * (((j + 1 : ℕ) : ℤ) * x ^ j * h)) =
      c * ((p : ℤ) ^ a * h) ^ 2 := by
    rw [← hc]
    push_cast
    ring
  rw [heq]
  exact dvd_mul_of_dvd_right hsq c

/-- Taylor expansion of the entire power sum. -/
theorem powerSum_add_primePower_modEq {s : ℕ} (p a j : ℕ) (ha : 1 ≤ a)
    (x h : Fin s → ℤ) :
    powerSum x j + (p : ℤ) ^ a *
      (((j + 1 : ℕ) : ℤ) * (∑ i, x i ^ j * h i)) ≡
      powerSum (fun i => x i + (p : ℤ) ^ a * h i) j
      [ZMOD (p : ℤ) ^ (a + 1)] := by
  have hs : (∑ i, (x i ^ (j + 1) +
      (p : ℤ) ^ a * (((j + 1 : ℕ) : ℤ) * x i ^ j * h i))) ≡
      ∑ i, (x i + (p : ℤ) ^ a * h i) ^ (j + 1)
      [ZMOD (p : ℤ) ^ (a + 1)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => (power_add_primePower_modEq p a j ha (x i) (h i)).dvd
  simpa [powerSum, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc] using hs

/-- Two congruent tuples with equal first `k` moments modulo
`p^(a+1)` are already equal modulo `p^(a+1)` if their initial residues
are distinct. -/
theorem powerSums_modEq_uniqueLift {p k a : ℕ} (hp : p.Prime) (hk : k < p)
    (ha : 1 ≤ a) (x y : Fin k → ℤ)
    (hx : Function.Injective (fun i => (x i : ZMod p)))
    (hxy : ∀ i, x i ≡ y i [ZMOD (p : ℤ) ^ a])
    (hmom : ∀ j : Fin k,
      powerSum x j.val ≡ powerSum y j.val [ZMOD (p : ℤ) ^ (a + 1)]) :
    ∀ i, x i ≡ y i [ZMOD (p : ℤ) ^ (a + 1)] := by
  classical
  choose h hh using fun i => Int.modEq_iff_add_fac.mp (hxy i)
  have hy : y = fun i => x i + (p : ℤ) ^ a * h i := funext hh
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hlinear : ∀ j : Fin k,
      ((j.val + 1 : ℕ) : ZMod p) *
        (∑ i, (x i : ZMod p) ^ j.val * (h i : ZMod p)) = 0 := by
    intro j
    have ht := powerSum_add_primePower_modEq p a j.val ha x h
    rw [← hy] at ht
    have ht' : powerSum x j.val + (p : ℤ) ^ a *
        (((j.val + 1 : ℕ) : ℤ) * (∑ i, x i ^ j.val * h i)) ≡
        powerSum x j.val + 0 [ZMOD (p : ℤ) ^ (a + 1)] := by
      simpa only [add_zero] using ht.trans (hmom j).symm
    have hc := Int.ModEq.add_left_cancel' (powerSum x j.val)
      ht'
    have hm : (p : ℤ) ^ a *
        (((j.val + 1 : ℕ) : ℤ) * (∑ i, x i ^ j.val * h i)) ≡
        (p : ℤ) ^ a * 0 [ZMOD (p : ℤ) ^ a * p] := by
      simpa only [add_zero, mul_zero, pow_succ] using hc
    have hmod := Int.ModEq.mul_left_cancel' (pow_ne_zero a hp0) hm
    have hz : ((((j.val + 1 : ℕ) : ℤ) *
        (∑ i, x i ^ j.val * h i) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.modEq_zero_iff_dvd.mp hmod)
    simpa using hz
  have hkernel := linearized_powerSums_eq_zero hp hk
    (fun i => (x i : ZMod p)) (fun i => (h i : ZMod p)) hx hlinear
  intro i
  have hi : (h i : ZMod p) = 0 := congrFun hkernel i
  have hd : (p : ℤ) ∣ h i := (ZMod.intCast_zmod_eq_zero_iff_dvd (h i) p).mp hi
  have hzero : (0 : ℤ) ≡ h i [ZMOD (p : ℤ)] := hd.zero_modEq_int
  have hscaled := (hzero.mul_left' (c := (p : ℤ) ^ a)).add_left (x i)
  simpa [hh i, pow_succ] using hscaled

/-- Every nonsingular solution of the first `k` moment congruences
can be lifted to the next modulus power. Uniqueness is modular, not
uniqueness of the integer representatives chosen here. -/
theorem powerSums_modEq_existsLift {p k a : ℕ} (hp : p.Prime) (hk : k < p)
    (ha : 1 ≤ a) (x c : Fin k → ℤ)
    (hx : Function.Injective (fun i => (x i : ZMod p)))
    (hinit : ∀ j : Fin k, powerSum x j.val ≡ c j [ZMOD (p : ℤ) ^ a]) :
    ∃ y : Fin k → ℤ, (∀ i, x i ≡ y i [ZMOD (p : ℤ) ^ a]) ∧
      ∀ j : Fin k, powerSum y j.val ≡ c j [ZMOD (p : ℤ) ^ (a + 1)] := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  choose b hb using fun j => Int.modEq_iff_add_fac.mp (hinit j)
  obtain ⟨h, hh⟩ := powerSumJacobi_mulVec_surjective_mod_prime hp hk
    (fun i => (x i : ZMod p)) hx (fun j => (b j : ZMod p))
  let u : Fin k → ℤ := fun i => (h i).val
  have hu (i : Fin k) : (u i : ZMod p) = h i := by simp [u]
  refine ⟨fun i => x i + (p : ℤ) ^ a * u i, ?_, ?_⟩
  · intro i
    exact Int.modEq_iff_add_fac.mpr ⟨u i, rfl⟩
  · intro j
    have hJ : (∑ i, ((j.val + 1 : ℕ) : ZMod p) *
        (x i : ZMod p) ^ j.val * h i) = (b j : ZMod p) := by
      simpa [powerSumJacobi, Matrix.mulVec, dotProduct] using congrFun hh j
    have heq : ((((j.val + 1 : ℕ) : ℤ) *
        (∑ i, x i ^ j.val * u i) : ℤ) : ZMod p) = (b j : ZMod p) := by
      push_cast
      simpa [hu, Finset.mul_sum, mul_assoc] using hJ
    have hlin : ((j.val + 1 : ℕ) : ℤ) * (∑ i, x i ^ j.val * u i) ≡
        b j [ZMOD (p : ℤ)] := (ZMod.intCast_eq_intCast_iff _ _ p).mp heq
    have hs := (hlin.mul_left' (c := (p : ℤ) ^ a)).add_left (powerSum x j.val)
    have hs' : powerSum x j.val + (p : ℤ) ^ a *
        (((j.val + 1 : ℕ) : ℤ) * (∑ i, x i ^ j.val * u i)) ≡
        c j [ZMOD (p : ℤ) ^ (a + 1)] := by
      simpa only [hb j, pow_succ] using hs
    exact (powerSum_add_primePower_modEq p a j.val ha x u).symm.trans hs'

/-- Iterated uniqueness: equal residues modulo `p` and equal
moments modulo `p^b` determine a nonsingular tuple modulo `p^b`. -/
theorem powerSums_modEq_uniqueLift_all {p k : ℕ} (hp : p.Prime) (hk : k < p)
    (b : ℕ) (x y : Fin k → ℤ)
    (hx : Function.Injective (fun i => (x i : ZMod p)))
    (hxy : ∀ i, x i ≡ y i [ZMOD (p : ℤ)])
    (hmom : ∀ j : Fin k,
      powerSum x j.val ≡ powerSum y j.val [ZMOD (p : ℤ) ^ b]) :
    ∀ i, x i ≡ y i [ZMOD (p : ℤ) ^ b] := by
  revert hmom
  induction b with
  | zero =>
      intro _ i
      simp [Int.ModEq]
  | succ b ih =>
      intro hmom
      by_cases hb : b = 0
      · subst b
        simpa using hxy
      · apply powerSums_modEq_uniqueLift hp hk (by omega : 1 ≤ b) x y hx
        · apply ih
          intro j
          exact (hmom j).of_dvd (pow_dvd_pow (p : ℤ) (Nat.le_succ b))
        · exact hmom

/-- Iterated existence of a nonsingular lift to every finite height. -/
theorem powerSums_modEq_existsLift_all {p k : ℕ} (hp : p.Prime) (hk : k < p)
    (b : ℕ) (x c : Fin k → ℤ)
    (hx : Function.Injective (fun i => (x i : ZMod p)))
    (hinit : ∀ j : Fin k, powerSum x j.val ≡ c j [ZMOD (p : ℤ)]) :
    ∃ y : Fin k → ℤ, (∀ i, x i ≡ y i [ZMOD (p : ℤ)]) ∧
      ∀ j : Fin k, powerSum y j.val ≡ c j [ZMOD (p : ℤ) ^ b] := by
  induction b with
  | zero =>
      refine ⟨x, fun _ => Int.ModEq.rfl, ?_⟩
      intro j
      simp [Int.ModEq]
  | succ b ih =>
      by_cases hb : b = 0
      · subst b
        exact ⟨x, fun _ => Int.ModEq.rfl, by simpa using hinit⟩
      · obtain ⟨y, hxy, hymom⟩ := ih
        have hyinj : Function.Injective (fun i => (y i : ZMod p)) := by
          intro i j hij
          apply hx
          calc
            (x i : ZMod p) = (y i : ZMod p) :=
              (ZMod.intCast_eq_intCast_iff _ _ p).mpr (hxy i)
            _ = (y j : ZMod p) := hij
            _ = (x j : ZMod p) :=
              ((ZMod.intCast_eq_intCast_iff _ _ p).mpr (hxy j)).symm
        obtain ⟨z, hyz, hzmom⟩ :=
          powerSums_modEq_existsLift hp hk (by omega : 1 ≤ b) y c hyinj hymom
        refine ⟨z, ?_, hzmom⟩
        intro i
        apply (hxy i).trans
        exact (hyz i).of_dvd (by
          simpa using pow_dvd_pow (p : ℤ) (by omega : 1 ≤ b))

end LambertDigits.Primes.ShortSums
