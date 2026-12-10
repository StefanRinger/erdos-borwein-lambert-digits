import LambertDigits.NumberFields.Binary.GroupParity
import LambertDigits.Collision.TestFunctions

/-! # The parity character and the exhaustive four group cases -/
noncomputable section
open Finset LambertDigits.NumberFields.Ideals
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary

/-- A nontrivial character of a finite group has exact mean zero. -/
theorem sum_character_eq_zero {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂ) (hχ : ∃ σ, χ σ ≠ 1) : (∑ σ : G, χ σ) = 0 := by
  obtain ⟨a, ha⟩ := hχ
  have hp : (∑ σ : G, χ (a * σ)) = ∑ σ : G, χ σ :=
    Equiv.sum_comp (Equiv.mulLeft a) χ
  simp only [map_mul, ← mul_sum] at hp
  have hz : (χ a - 1) * (∑ σ : G, χ σ) = 0 := by
    linear_combination hp
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ha)

namespace BinaryActionData
variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
variable (d : BinaryActionData G X)

/-- The actual parity sign extends to a group character. -/
def IsParityCharacter : Prop := ∃ χ : G →* ℂ, ∀ σ, χ σ = (d.paritySign σ : ℂ)

/-- The sign character is nontrivial exactly as a function on the actual group. -/
def IsNontrivialParityCharacter : Prop :=
  d.IsParityCharacter ∧ ∃ σ, d.paritySign σ ≠ 1

/-- A frequency is resonant precisely when its actual group phase is a character. -/
def IsResonant (θ : ℝ) : Prop :=
  ∃ χ : G →* ℂ, ∀ σ, χ σ = LambertDigits.Collision.ePhase (θ * (d.exponent σ : ℝ))

/-- A trivial parity sign has parity mean one. -/
theorem parityMean_eq_one_of_trivial (h : ∀ σ, d.paritySign σ = 1) : d.parityMean = 1 := by
  rw [d.parityMean_eq_average]
  simp [h, Fintype.card_ne_zero]

/-- A balanced parity sign is necessarily nontrivial. -/
theorem parity_nontrivial_of_balanced (h : d.parityMean = 0) :
    ∃ σ, d.paritySign σ ≠ 1 := by
  by_contra hn
  push_neg at hn
  have hh := d.parityMean_eq_one_of_trivial hn
  linarith

/-- The mean of every nontrivial parity character is zero. -/
theorem parityMean_eq_zero_of_character (h : d.IsNontrivialParityCharacter) : d.parityMean = 0 := by
  obtain ⟨⟨χ, hχ⟩, a, ha⟩ := h
  have hχa : χ a ≠ 1 := by
    rw [hχ a]
    exact_mod_cast ha
  have hs := sum_character_eq_zero χ ⟨a, hχa⟩
  have hr := congrArg Complex.re hs
  simp only [hχ, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.zero_re] at hr
  rw [d.parityMean_eq_average, hr, mul_zero]

/-- Case I.
-/
def CaseI : Prop := d.gcd = 1 ∧ d.parityMean ≠ 0

/-- Case II.
-/
def CaseII : Prop := d.IsNontrivialParityCharacter

/-- Case III, with the gcd criterion.
-/
def CaseIII : Prop := 2 ≤ d.gcd ∧ d.parityMean ≠ 0

/-- Case IV.
-/
def CaseIV : Prop := d.parityMean = 0 ∧ ¬ d.IsParityCharacter

variable [Nonempty X] [MulAction.IsPretransitive G X]

/-- Case II has gcd one. -/
theorem caseII_gcd_one (h : d.CaseII) : d.gcd = 1 :=
  d.gcd_eq_one_of_balanced (d.parityMean_eq_zero_of_character h)

/-- Case IV also has gcd one, strengthening the original odd-gcd conclusion. -/
theorem caseIV_gcd_one (h : d.CaseIV) : d.gcd = 1 := d.gcd_eq_one_of_balanced h.1

/-- The corrected case III is exactly the condition gcd at least two. -/
theorem caseIII_iff : d.CaseIII ↔ 2 ≤ d.gcd :=
  ⟨And.left, fun h => ⟨h, d.parityMean_ne_zero_of_gcd_ge_two h⟩⟩

/-- The four paper cases are exhaustive. -/
theorem cases_exhaustive : d.CaseI ∨ d.CaseII ∨ d.CaseIII ∨ d.CaseIV := by
  by_cases hp : d.parityMean = 0
  · by_cases hc : d.IsParityCharacter
    · exact Or.inr (Or.inl ⟨hc, d.parity_nontrivial_of_balanced hp⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hp, hc⟩))
  · have hg := d.gcd_pos
    by_cases h1 : d.gcd = 1
    · exact Or.inl ⟨h1, hp⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, hp⟩))

/-- The four paper cases are pairwise disjoint. -/
theorem cases_pairwise_disjoint :
    (d.CaseI → ¬ d.CaseII ∧ ¬ d.CaseIII ∧ ¬ d.CaseIV) ∧
    (d.CaseII → ¬ d.CaseIII ∧ ¬ d.CaseIV) ∧
    (d.CaseIII → ¬ d.CaseIV) := by
  constructor
  · rintro ⟨hg, hp⟩
    refine ⟨fun h => hp (d.parityMean_eq_zero_of_character h), ?_, fun h => hp h.1⟩
    rintro ⟨hg2, _⟩
    omega
  · constructor
    · intro h
      refine ⟨fun h3 => h3.2 (d.parityMean_eq_zero_of_character h), fun h4 => h4.2 h.1⟩
    · intro h3 h4
      exact h3.2 h4.1

end BinaryActionData
#print axioms sum_character_eq_zero
#print axioms BinaryActionData.parityMean_eq_zero_of_character
#print axioms BinaryActionData.cases_exhaustive
#print axioms BinaryActionData.cases_pairwise_disjoint
end LambertDigits.NumberFields.Binary
