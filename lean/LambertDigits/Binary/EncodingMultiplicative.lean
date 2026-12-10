import LambertDigits.Binary.FiniteEncoding
import LambertDigits.Collision.TestFunctions

/-!
# Normalized multiplicative tests of the artificial finite unit code

The exceptional zero categories can make `U(1)` different from one. The
literal code therefore satisfies `U(m*n) * U(1) = U(m) * U(n)` on coprime
arguments. Dividing its character value by the nonzero value at one gives
the genuine normalized multiplicative test required by the correlation
import. Its large-prime value is `e(t*θ)`, so the relevant major arcs are
those of `t*θ`, including every resonant arc when `t > 1`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary.FiniteEncoding

theorem factorization_zero_or_zero_of_coprime {m n : ℕ} (hmn : m.Coprime n)
    (p : ℕ) : m.factorization p = 0 ∨ n.factorization p = 0 := by
  by_cases hm : m = 0
  · subst m
    simp
  by_cases hn : n = 0
  · subst n
    simp
  have hg := congrArg (fun f : ℕ →₀ ℕ => f p) (Nat.factorization_gcd hm hn)
  rw [hmn.gcd_eq_one] at hg
  simp only [Nat.factorization_one, Finsupp.zero_apply, Finsupp.inf_apply] at hg
  omega

theorem valuationCode_mul_normalized {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    {m n : ℕ} (hmn : m.Coprime n) :
    valuationCode tags (m * n) * valuationCode tags 1 =
      valuationCode tags m * valuationCode tags n := by
  simp only [valuationCode, configurationCode_eq_prod_localUnit, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  simp only [finiteValuationConfig, Nat.factorization_mul_apply_of_coprime hmn,
    Nat.factorization_one, Finsupp.zero_apply]
  rcases factorization_zero_or_zero_of_coprime hmn p.val with hm | hn
  · rw [hm, zero_add, mul_comm]
  · rw [hn, add_zero]

theorem valuationCode_prime_outside {sites S₀ : Finset ℕ} {k c p : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (hp : p.Prime) (hps : p ∉ sites) : valuationCode tags p = valuationCode tags 1 := by
  apply congrArg (configurationCode tags)
  funext z
  have hzp : p ≠ z.val := by
    intro h
    exact hps (h.symm ▸ z.property)
  simp [finiteValuationConfig, hp.factorization, Finsupp.single_apply, hzp, Ne.symm hzp]

theorem norm_codeCharacter_eq_one {sites S₀ : Finset ℕ} {k c R : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 0 < c)
    (χ : DirichletCharacter ℂ (c ^ R)) (n : ℕ) :
    ‖χ (valuationCode tags n : ZMod (c ^ R))‖ = 1 := by
  have hu : IsUnit (valuationCode tags n : ZMod (c ^ R)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((valuationCode_coprime tags hc n).pow_right R)
  rcases hu with ⟨u, hu⟩
  rw [← hu]
  exact χ.unit_norm_eq_one u

theorem codeCharacter_ne_zero {sites S₀ : Finset ℕ} {k c R : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 0 < c)
    (χ : DirichletCharacter ℂ (c ^ R)) (n : ℕ) :
    χ (valuationCode tags n : ZMod (c ^ R)) ≠ 0 := by
  intro h
  have hh := norm_codeCharacter_eq_one tags hc χ n
  rw [h, norm_zero] at hh
  norm_num at hh

def normalizedCodeCharacter {sites S₀ : Finset ℕ} {k c R : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (χ : DirichletCharacter ℂ (c ^ R)) (n : ℕ) : ℂ :=
  χ (valuationCode tags n : ZMod (c ^ R)) /
    χ (valuationCode tags 1 : ZMod (c ^ R))

@[simp] theorem norm_normalizedCodeCharacter {sites S₀ : Finset ℕ} {k c R : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 0 < c)
    (χ : DirichletCharacter ℂ (c ^ R)) (n : ℕ) :
    ‖normalizedCodeCharacter tags χ n‖ = 1 := by
  simp only [normalizedCodeCharacter, norm_div, norm_codeCharacter_eq_one tags hc, div_one]

@[simp] theorem normalizedCodeCharacter_one {sites S₀ : Finset ℕ} {k c R : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 0 < c)
    (χ : DirichletCharacter ℂ (c ^ R)) : normalizedCodeCharacter tags χ 1 = 1 := by
  exact div_self (codeCharacter_ne_zero tags hc χ 1)

theorem normalizedCodeCharacter_mul {sites S₀ : Finset ℕ} {k c R : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 0 < c)
    (χ : DirichletCharacter ℂ (c ^ R)) {m n : ℕ} (hmn : m.Coprime n) :
    normalizedCodeCharacter tags χ (m * n) =
      normalizedCodeCharacter tags χ m * normalizedCodeCharacter tags χ n := by
  have he := congrArg χ (congrArg (fun z : ℕ => (z : ZMod (c ^ R)))
    (valuationCode_mul_normalized tags hmn))
  simp only [Nat.cast_mul, map_mul] at he
  unfold normalizedCodeCharacter
  field_simp [codeCharacter_ne_zero tags hc χ 1]
  exact he

theorem normalizedCodeCharacter_oneBoundedMultiplicative
    {sites S₀ : Finset ℕ} {k c R : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 0 < c)
    (χ : DirichletCharacter ℂ (c ^ R)) :
    LambertDigits.Collision.OneBoundedMultiplicative (normalizedCodeCharacter tags χ) :=
  ⟨fun n => (norm_normalizedCodeCharacter tags hc χ n).le,
    normalizedCodeCharacter_one tags hc χ,
    fun _ _ hmn => normalizedCodeCharacter_mul tags hc χ hmn⟩

theorem normalizedCodeCharacter_prime_outside {sites S₀ : Finset ℕ} {k c R p : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 0 < c)
    (χ : DirichletCharacter ℂ (c ^ R)) (hp : p.Prime) (hps : p ∉ sites) :
    normalizedCodeCharacter tags χ p = 1 := by
  rw [normalizedCodeCharacter, valuationCode_prime_outside tags hp hps]
  exact div_self (codeCharacter_ne_zero tags hc χ 1)

def artificialCodeTest {sites S₀ : Finset ℕ} {k c R : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (χ : DirichletCharacter ℂ (c ^ R)) (t : ℕ) (θ : ℝ) (n : ℕ) : ℂ :=
  normalizedCodeCharacter tags χ n * LambertDigits.Collision.omegaTest (t * θ) n

theorem artificialCodeTest_oneBoundedMultiplicative
    {sites S₀ : Finset ℕ} {k c R : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 0 < c)
    (χ : DirichletCharacter ℂ (c ^ R)) (t : ℕ) (θ : ℝ) :
    LambertDigits.Collision.OneBoundedMultiplicative (artificialCodeTest tags χ t θ) := by
  have hω := LambertDigits.Collision.omegaTest_oneBoundedMultiplicative ((t : ℝ) * θ)
  refine ⟨?_, ?_, ?_⟩
  · intro n
    simp only [artificialCodeTest, norm_mul, norm_normalizedCodeCharacter tags hc,
      LambertDigits.Collision.norm_omegaTest, mul_one, le_refl]
  · simp only [artificialCodeTest, normalizedCodeCharacter_one tags hc, hω.2.1, one_mul]
  · intro m n hmn
    simp only [artificialCodeTest, normalizedCodeCharacter_mul tags hc χ hmn,
      hω.2.2 m n hmn]
    ring

theorem artificialCodeTest_prime_outside {sites S₀ : Finset ℕ} {k c R p : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 0 < c)
    (χ : DirichletCharacter ℂ (c ^ R)) (t : ℕ) (θ : ℝ)
    (hp : p.Prime) (hps : p ∉ sites) :
    artificialCodeTest tags χ t θ p = LambertDigits.Collision.ePhase (t * θ) := by
  rw [artificialCodeTest, normalizedCodeCharacter_prime_outside tags hc χ hp hps,
    LambertDigits.Collision.omegaTest_prime _ hp, one_mul]

theorem continuous_artificialCodeTest_frequency {sites S₀ : Finset ℕ} {k c R : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (χ : DirichletCharacter ℂ (c ^ R)) (t n : ℕ) :
    Continuous (fun θ : ℝ => artificialCodeTest tags χ t θ n) :=
  continuous_const.mul ((LambertDigits.Collision.continuous_omegaTest_frequency n).comp
    (continuous_const.mul continuous_id))

#print axioms valuationCode_mul_normalized
#print axioms valuationCode_prime_outside
#print axioms normalizedCodeCharacter_oneBoundedMultiplicative
#print axioms artificialCodeTest_oneBoundedMultiplicative
#print axioms artificialCodeTest_prime_outside

end LambertDigits.Binary.FiniteEncoding
