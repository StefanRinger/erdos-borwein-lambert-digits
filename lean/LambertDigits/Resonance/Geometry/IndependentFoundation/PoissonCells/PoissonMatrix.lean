import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.PoissonCells.PoissonSwap

/-!
# Poisson weights on an additive exponent matrix

A safe cell supplies a matrix of natural exponents `E(label,rank)`.
Its additive rectangle identity expresses `E=A_label-q_rank`; uniform
row and column diameters give the precise local swap distortion. No
probability or atom inequality is assumed in these declarations.
-/

namespace LambertDigits.Digits.Foundation.PoissonCells

noncomputable section

/-- A balanced rectangle of exponents has a controlled actual Poisson likelihood ratio. -/
theorem poisson_balanced_four_le_exp {μ m R D : ℝ}
    (hμ : 0 < μ) (hm : 0 < m) (a b c d : ℕ)
    (hbal : a + d = b + c)
    (ha : m ≤ (a : ℝ) + 1) (hb : m ≤ (b : ℝ) + 1)
    (hc : m ≤ (c : ℝ) + 1) (hd : m ≤ (d : ℝ) + 1)
    (hrow : |(c : ℝ) - a| ≤ D) (hcol : |(b : ℝ) - a| ≤ R) :
    poissonWeight μ b * poissonWeight μ c ≤
      Real.exp (R * D / m) * (poissonWeight μ a * poissonWeight μ d) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hcol
  rcases Nat.le_total a b with hab | hba
  · obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hdval : d = c + δ := by omega
    subst d
    have hδnonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
    have hδ : (δ : ℝ) ≤ R := by
      simpa only [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg hδnonneg] using hcol
    have hbase := poisson_two_swap_le_exp hμ hm a c δ ha hc
    have he : (δ : ℝ) * |(c : ℝ) - a| / m ≤ R * D / m :=
      div_le_div_of_nonneg_right (mul_le_mul hδ hrow (abs_nonneg _) hR) hm.le
    exact hbase.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
      (mul_nonneg (poissonWeight_pos hμ _).le (poissonWeight_pos hμ _).le))
  · obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hba
    have hcval : c = d + δ := by omega
    subst c
    have hcolid : (b : ℝ) - ((b + δ : ℕ) : ℝ) = -(δ : ℝ) := by
      push_cast
      ring
    have hδnonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
    have hδ : (δ : ℝ) ≤ R := by
      simpa only [hcolid, abs_neg, abs_of_nonneg hδnonneg] using hcol
    have hrowid : ((d + δ : ℕ) : ℝ) - ((b + δ : ℕ) : ℝ) = (d : ℝ) - b := by
      push_cast
      ring
    have hrow' : |(b : ℝ) - d| ≤ D := by
      simpa only [hrowid, abs_sub_comm] using hrow
    have hbase := poisson_two_swap_le_exp hμ hm d b δ hd hb
    have he : (δ : ℝ) * |(b : ℝ) - d| / m ≤ R * D / m :=
      div_le_div_of_nonneg_right (mul_le_mul hδ hrow' (abs_nonneg _) hR) hm.le
    have hfinal := hbase.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
      (mul_nonneg (poissonWeight_pos hμ _).le (poissonWeight_pos hμ _).le))
    simpa only [mul_comm] using hfinal

/-- Every two-label rectangle of a safe additive exponent matrix has the same distortion bound. -/
theorem poisson_matrix_pair_le {α β : Type*} {μ m R D : ℝ}
    (hμ : 0 < μ) (hm : 0 < m) (E : α → β → ℕ)
    (hbal : ∀ u v r s, E u r + E v s = E u s + E v r)
    (hlower : ∀ u r, m ≤ (E u r : ℝ) + 1)
    (hrow : ∀ u v r, |(E v r : ℝ) - E u r| ≤ D)
    (hcol : ∀ u r s, |(E u s : ℝ) - E u r| ≤ R)
    (u v : α) (r s : β) :
    poissonWeight μ (E u r) * poissonWeight μ (E v s) ≤
      Real.exp (R * D / m) *
        (poissonWeight μ (E u s) * poissonWeight μ (E v r)) := by
  exact poisson_balanced_four_le_exp hμ hm (E u s) (E u r) (E v s) (E v r)
    (hbal u v s r) (hlower u s) (hlower u r) (hlower v s) (hlower v r)
    (hrow u v s) (hcol u s r)

end

end LambertDigits.Digits.Foundation.PoissonCells
