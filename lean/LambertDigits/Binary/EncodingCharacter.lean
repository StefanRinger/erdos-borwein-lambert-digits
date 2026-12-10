import LambertDigits.Binary.EncodingMultiplicative
import LambertDigits.Collision.MarkTest

/-!
# Exact character expansion of the decoded finite unit class

The normalization at one is absorbed into each Fourier coefficient. Its
absolute coefficient sum remains exactly one. This gives the actual
finite-class indicator, not a new assumption about its distribution.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary.FiniteEncoding
open LambertDigits.Collision

variable {sites S₀ : Finset ℕ} {k c R : ℕ} [NeZero c]

def normalizedCharacterCoefficient
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a : (ZMod (c ^ R))ˣ) (χ : DirichletCharacter ℂ (c ^ R)) : ℂ :=
  characterCoefficient a χ * χ (valuationCode tags 1 : ZMod (c ^ R))

theorem norm_normalizedCharacterCoefficient
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a : (ZMod (c ^ R))ˣ) (χ : DirichletCharacter ℂ (c ^ R)) :
    ‖normalizedCharacterCoefficient tags a χ‖ = ‖characterCoefficient a χ‖ := by
  rw [normalizedCharacterCoefficient, norm_mul,
    norm_codeCharacter_eq_one tags (Nat.pos_of_ne_zero (NeZero.ne c)), mul_one]

theorem normalizedCharacterCoefficient_norm_sum
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (a : (ZMod (c ^ R))ˣ) :
    (∑ χ : DirichletCharacter ℂ (c ^ R), ‖normalizedCharacterCoefficient tags a χ‖) = 1 := by
  simp only [norm_normalizedCharacterCoefficient, characterCoefficient_norm_sum]

theorem normalizedCharacterCoefficient_pair_norm_sum
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (a b : (ZMod (c ^ R))ˣ) :
    (∑ χ : DirichletCharacter ℂ (c ^ R), ∑ ψ : DirichletCharacter ℂ (c ^ R),
      ‖normalizedCharacterCoefficient tags a χ * normalizedCharacterCoefficient tags b ψ‖) = 1 := by
  simp only [norm_mul, ← mul_sum, normalizedCharacterCoefficient_norm_sum, mul_one]

def codeClassIndicator (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a : (ZMod (c ^ R))ˣ) (n : ℕ) : ℂ :=
  if (valuationCode tags n : ZMod (c ^ R)) = a then 1 else 0

theorem codeClassIndicator_expansion
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a : (ZMod (c ^ R))ˣ) (n : ℕ) :
    codeClassIndicator tags a n =
      ∑ χ : DirichletCharacter ℂ (c ^ R),
        normalizedCharacterCoefficient tags a χ * normalizedCodeCharacter tags χ n := by
  rw [codeClassIndicator, character_expansion]
  apply sum_congr rfl
  intro χ _
  unfold normalizedCharacterCoefficient normalizedCodeCharacter
  field_simp [codeCharacter_ne_zero tags (Nat.pos_of_ne_zero (NeZero.ne c)) χ 1]

def codeMarkTest (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a : (ZMod (c ^ R))ˣ) (θ : ℝ) (n : ℕ) : ℂ :=
  codeClassIndicator tags a n * omegaTest θ n

theorem codeMarkTest_bound (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a : (ZMod (c ^ R))ˣ) (θ : ℝ) (n : ℕ) : ‖codeMarkTest tags a θ n‖ ≤ 1 := by
  rw [codeMarkTest, norm_mul, norm_omegaTest, mul_one]
  unfold codeClassIndicator
  split_ifs <;> norm_num

theorem continuous_codeMarkTest (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a : (ZMod (c ^ R))ˣ) (n : ℕ) :
    Continuous (fun θ : ℝ => codeMarkTest tags a θ n) :=
  continuous_const.mul (continuous_omegaTest_frequency n)

theorem codeMarkTest_expansion (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a : (ZMod (c ^ R))ˣ) (θ : ℝ) :
    codeMarkTest tags a θ = fun n => ∑ χ : DirichletCharacter ℂ (c ^ R),
      normalizedCharacterCoefficient tags a χ * artificialCodeTest tags χ 1 θ n := by
  funext n
  rw [codeMarkTest, codeClassIndicator_expansion, sum_mul]
  apply sum_congr rfl
  intro χ _
  simp only [artificialCodeTest, Nat.cast_one, one_mul, mul_assoc]

theorem code_mark_correlation_expansion (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a b : (ZMod (c ^ R))ˣ) (θ u : ℝ) (W : ℕ) (ξ h₁ h₂ : ℤ) :
    normalizedCorrelation (codeMarkTest tags a (-θ)) (codeMarkTest tags b θ) W ξ h₁ h₂ u =
      ∑ χ : DirichletCharacter ℂ (c ^ R), ∑ ψ : DirichletCharacter ℂ (c ^ R),
        (normalizedCharacterCoefficient tags a χ * normalizedCharacterCoefficient tags b ψ) *
          normalizedCorrelation (artificialCodeTest tags χ 1 (-θ))
            (artificialCodeTest tags ψ 1 θ) W ξ h₁ h₂ u := by
  rw [codeMarkTest_expansion, codeMarkTest_expansion, normalized_correlation_sum_left]
  simp_rw [normalized_correlation_sum_right, mul_sum, mul_assoc]

def configurationUnit (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (R : ℕ) (x : FiniteValuationConfig sites S₀ k) : (ZMod (c ^ R))ˣ :=
  ZMod.unitOfCoprime (configurationCode tags x)
    ((configurationCode_coprime tags (Nat.pos_of_ne_zero (NeZero.ne c)) x).pow_right R)

theorem codeClassIndicator_eq_configuration (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (hc : 2 ≤ c) (x : FiniteValuationConfig sites S₀ k) (n : ℕ) :
    codeClassIndicator tags (configurationUnit tags tags.bound x) n =
      if finiteValuationConfig sites S₀ k n = x then 1 else 0 := by
  have he : (valuationCode tags n : ZMod (c ^ tags.bound)) =
      (configurationUnit tags tags.bound x : ZMod (c ^ tags.bound)) ↔
      finiteValuationConfig sites S₀ k n = x := by
    simp only [configurationUnit, ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff']
    exact (configurationCode_mod_injective tags hc).eq_iff
  simp only [codeClassIndicator, he]

#print axioms normalizedCharacterCoefficient_norm_sum
#print axioms code_mark_correlation_expansion
#print axioms codeClassIndicator_eq_configuration

end LambertDigits.Binary.FiniteEncoding
