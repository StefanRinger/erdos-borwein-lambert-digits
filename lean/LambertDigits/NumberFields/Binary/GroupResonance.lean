import LambertDigits.NumberFields.Binary.GroupCharacters
import LambertDigits.NumberFields.Binary.GroupPhaseLoss
import LambertDigits.NumberFields.Binary.GroupPhaseNorm

/-! # Exact classification of the binary group resonance set

finite-character orthogonality and the proved polynomial
zero restriction give the complete classification. The zero-frequency
lattice retains its actual gcd; the extra half frequency occurs exactly
for a nontrivial parity character.
-/
noncomputable section
open Finset LambertDigits.NumberFields.Ideals
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary

/-- The elementary phase of a multiple is the corresponding power. -/
theorem ePhase_nat_mul_right (θ : ℝ) (n : ℕ) :
    LambertDigits.Collision.ePhase (θ * (n : ℝ)) = LambertDigits.Collision.ePhase θ ^ n := by
  simpa only [LambertDigits.Collision.ePhase_eq_phaseChar, mul_comm] using LambertDigits.Digits.Laws.phaseChar_nat_mul n θ

/-- A half-integer frequency has phase plus or minus one. -/
theorem ePhase_half_integer {θ : ℝ} (hθ : ∃ k : ℤ, 2 * θ = k) :
    LambertDigits.Collision.ePhase θ = 1 ∨ LambertDigits.Collision.ePhase θ = -1 := by
  obtain ⟨k, hk⟩ := hθ
  have hs : LambertDigits.Collision.ePhase θ ^ 2 = 1 := by
    rw [← ePhase_nat_mul_right]
    change LambertDigits.Collision.ePhase (θ * (2 : ℝ)) = 1
    have he : θ * (2 : ℝ) = k := by linarith
    rw [he, LambertDigits.Collision.ePhase_eq_phaseChar, LambertDigits.Digits.Laws.phaseChar_intCast]
  have hz : (LambertDigits.Collision.ePhase θ - 1) * (LambertDigits.Collision.ePhase θ + 1) = 0 := by
    linear_combination hs
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (by linear_combination h)

namespace BinaryActionData
variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
variable (d : BinaryActionData G X)

/-- The complex observable version of the exact exponent distribution formula. -/
theorem distribution_sum_complex (f : Fin (d.m + 1) → ℂ) :
    (∑ j, (d.exponentDistribution j : ℂ) * f j) =
      (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) * ∑ σ : G, f (d.exponentIndex σ) := by
  apply Complex.ext
  · simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using d.distribution_sum (fun j => (f j).re)
  · simpa only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] using d.distribution_sum (fun j => (f j).im)

/-- The phase polynomial is the actual group-character average. -/
theorem phasePolynomial_eq_average (θ : ℝ) :
    d.phasePolynomial θ = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ σ : G, LambertDigits.Collision.ePhase (θ * (d.exponent σ : ℝ)) :=
  d.distribution_sum_complex (fun j => LambertDigits.Collision.ePhase (θ * (j.val : ℝ)))

/-- Every gcd-lattice frequency gives the trivial character. -/
theorem phase_one_of_gcd_integer {θ : ℝ}
    (hθ : ∃ k : ℤ, (d.gcd : ℝ) * θ = k) (σ : G) :
    LambertDigits.Collision.ePhase (θ * (d.exponent σ : ℝ)) = 1 := by
  obtain ⟨k, hk⟩ := hθ
  obtain ⟨q, hq⟩ := d.gcd_dvd σ
  have he : θ * (d.exponent σ : ℝ) = ((q : ℤ) * k : ℤ) := by
    rw [hq, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    nlinarith [hk]
  rw [he, LambertDigits.Collision.ePhase_eq_phaseChar, LambertDigits.Digits.Laws.phaseChar_intCast]

/-- Triviality of every group phase is exactly membership in the gcd lattice. -/
theorem all_phase_one_iff [Nonempty X] (θ : ℝ) :
    (∀ σ, LambertDigits.Collision.ePhase (θ * (d.exponent σ : ℝ)) = 1) ↔
      ∃ k : ℤ, (d.gcd : ℝ) * θ = k := by
  constructor
  · intro h
    apply (d.phaseLoss_eq_zero_iff θ).mp
    rw [d.phaseLoss_eq_average]
    have hc (σ : G) : Real.cos (2 * Real.pi * (d.exponent σ : ℝ) * θ) = 1 := by
      have hh := congrArg Complex.re (h σ)
      simpa only [LambertDigits.Collision.ePhase, Complex.exp_ofReal_mul_I_re, Complex.one_re,
        mul_assoc, mul_comm θ, mul_left_comm] using hh
    simp [hc]
  · intro h σ
    exact d.phase_one_of_gcd_integer h σ

/-- Every resonant character is real and takes only the two signs. -/
theorem resonant_character_signs {θ : ℝ} (χ : G →* ℂ)
    (hχ : ∀ σ, χ σ = LambertDigits.Collision.ePhase (θ * (d.exponent σ : ℝ))) (σ : G) :
    χ σ = 1 ∨ χ σ = -1 := by
  have hi : χ σ⁻¹ = χ σ := by rw [hχ, hχ, d.exponent_inv]
  have hm := χ.map_mul σ σ⁻¹
  rw [mul_inv_cancel, map_one, hi] at hm
  have hz : (χ σ - 1) * (χ σ + 1) = 0 := by linear_combination -hm
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (by linear_combination h)

variable [Nonempty X] [MulAction.IsPretransitive G X]

/-- the complete resonance classification in a single equivalence.
-/
theorem isResonant_iff (hX : 2 ≤ Fintype.card X) (θ : ℝ) :
    d.IsResonant θ ↔
      (∃ k : ℤ, (d.gcd : ℝ) * θ = k) ∨
        (d.IsNontrivialParityCharacter ∧ ∃ k : ℤ, 2 * θ = k) := by
  constructor
  · rintro ⟨χ, hχ⟩
    by_cases htriv : ∀ σ, χ σ = 1
    · left
      apply (d.all_phase_one_iff θ).mp
      intro σ
      rw [← hχ, htriv]
    · have hnon : ∃ σ, χ σ ≠ 1 := by push_neg at htriv; exact htriv
      have hp : d.phasePolynomial θ = 0 := by
        rw [d.phasePolynomial_eq_average]
        simp_rw [← hχ]
        rw [sum_character_eq_zero χ hnon, mul_zero]
      have hhalf := d.phasePolynomial_eq_zero_implies_half_integer hX θ hp
      have hbase : LambertDigits.Collision.ePhase θ = -1 := by
        rcases ePhase_half_integer hhalf with hpos | hneg
        · obtain ⟨σ, hσ⟩ := hnon
          exact False.elim (hσ (by rw [hχ, ePhase_nat_mul_right, hpos, one_pow]))
        · exact hneg
      have hpar (σ : G) : χ σ = (d.paritySign σ : ℂ) := by
        rw [hχ, ePhase_nat_mul_right, hbase]
        simp only [paritySign, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      right
      refine ⟨⟨⟨χ, hpar⟩, ?_⟩, hhalf⟩
      obtain ⟨σ, hσ⟩ := hnon
      refine ⟨σ, fun h => hσ ?_⟩
      rw [hpar, h, Complex.ofReal_one]
  · rintro (hlattice | ⟨⟨⟨χ, hχ⟩, _⟩, hhalf⟩)
    · exact ⟨1, fun σ => by simpa using (d.phase_one_of_gcd_integer hlattice σ).symm⟩
    · rcases ePhase_half_integer hhalf with hpos | hneg
      · refine ⟨1, fun σ => ?_⟩
        simp [ePhase_nat_mul_right, hpos]
      · refine ⟨χ, fun σ => ?_⟩
        rw [hχ, ePhase_nat_mul_right, hneg]
        simp only [paritySign, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]

/-- Cases I and III have exactly the gcd resonance lattice. -/
theorem isResonant_iff_of_parity_ne_zero (hX : 2 ≤ Fintype.card X)
    (hp : d.parityMean ≠ 0) (θ : ℝ) :
    d.IsResonant θ ↔ ∃ k : ℤ, (d.gcd : ℝ) * θ = k := by
  rw [d.isResonant_iff hX]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h
    · exact False.elim (hp (d.parityMean_eq_zero_of_character h))
  · exact Or.inl

/-- Case IV has exactly the gcd lattice, and its gcd is already proved to be one. -/
theorem isResonant_iff_caseIV (hX : 2 ≤ Fintype.card X) (hIV : d.CaseIV) (θ : ℝ) :
    d.IsResonant θ ↔ ∃ k : ℤ, θ = k := by
  rw [d.isResonant_iff hX, d.caseIV_gcd_one hIV]
  simp only [Nat.cast_one, one_mul]
  exact or_iff_left (fun h => hIV.2 h.1.1)

/-- Case II has precisely the integer and half-integer frequencies. -/
theorem isResonant_iff_caseII (hX : 2 ≤ Fintype.card X) (hII : d.CaseII) (θ : ℝ) :
    d.IsResonant θ ↔ ∃ k : ℤ, 2 * θ = k := by
  rw [d.isResonant_iff hX, d.caseII_gcd_one hII]
  simp only [Nat.cast_one, one_mul]
  constructor
  · rintro (⟨k, hk⟩ | ⟨_, h⟩)
    · exact ⟨2 * k, by rw [hk]; push_cast; ring⟩
    · exact h
  · intro h
    exact Or.inr ⟨hII, h⟩

end BinaryActionData
#print axioms BinaryActionData.resonant_character_signs
#print axioms BinaryActionData.isResonant_iff
#print axioms BinaryActionData.isResonant_iff_caseII
#print axioms BinaryActionData.isResonant_iff_caseIV
end LambertDigits.NumberFields.Binary
