import LambertDigits.Resonance.ColourRegular

/-! # Transpositions with the complementary Poisson count attached to the card -/

noncomputable section
open Real
open scoped Classical

namespace LambertDigits.Resonance.Lattice.Colour.Band
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Resonance.Geometry.Converse (integerPoissonWeight_of_nonneg)

variable {α : Type*} {P : Grid} {U : Band α P} {μ m v₀ v₁ : ℝ}
  (h : U.Regular μ m v₀ v₁) {a b : Card}
include h

theorem count_lower (ha : U.Central μ m a) (i : α) :
    (μ - m) / 2 ≤ ((U.offset i + a.pivotHeight : ℤ) : ℝ) := by
  have he := (exact_band ha).1
  unfold trueSize at he
  simp only [offset, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  linarith only [he,(U.inside i).2,(abs_le.mp (typical ha)).2,
    (abs_le.mp (h.spread₀ i)).2,(abs_le.mp (h.spread₁ i)).2,h.lower,h.margin,h.mean,
    Nat.cast_nonneg (α := ℝ) P.L₀]

theorem offset_diff (i j : α) :
    |(U.offset i : ℝ) - (U.offset j : ℝ)| ≤ 2 * P.H := by
  simp only [offset, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  obtain ⟨hi,hi'⟩ := U.inside i
  obtain ⟨hj,hj'⟩ := U.inside j
  obtain ⟨hi₀,hi₀'⟩ := abs_le.mp (h.spread₀ i)
  obtain ⟨hi₁,hi₁'⟩ := abs_le.mp (h.spread₁ i)
  obtain ⟨hj₀,hj₀'⟩ := abs_le.mp (h.spread₀ j)
  obtain ⟨hj₁,hj₁'⟩ := abs_le.mp (h.spread₁ j)
  rw [abs_le]
  constructor <;> linarith [h.margin, Nat.cast_nonneg (α := ℝ) P.L₀]

omit h in
theorem height_diff (ha : U.Central μ m a) (hb : U.Central μ m b) :
    |(a.pivotHeight : ℝ) - (b.pivotHeight : ℝ)| ≤ 3 * P.H + 4 * sqrt μ := by
  obtain ⟨ha₁,ha₂⟩ := exact_band ha
  obtain ⟨hb₁,hb₂⟩ := exact_band hb
  unfold trueSize at ha₁ ha₂ hb₁ hb₂
  obtain ⟨ha₃,ha₄⟩ := abs_le.mp (typical ha)
  obtain ⟨hb₃,hb₄⟩ := abs_le.mp (typical hb)
  rw [abs_le]
  constructor <;> linarith

theorem weight_pair (ha : U.Central μ m a) (hb : U.Central μ m b)
    (mean : Fin 2 → ℝ) (h0 : mean 0 = μ - m) (h1 : 0 ≤ mean 1) (i j : α) :
    fullCardWeight mean (U.offset i) a * fullCardWeight mean (U.offset j) b ≤
    Real.exp 7 * (fullCardWeight mean (U.offset j) a * fullCardWeight mean (U.offset i) b) := by
  let z := fun (e : Card) (u : α) => (U.offset u + e.pivotHeight).toNat
  have hp := h.positive
  have hvalid {e : Card} (he : U.Central μ m e) (u : α) : 0 ≤ U.offset u + e.pivotHeight := by
    exact_mod_cast (half_pos hp).le.trans (count_lower h he u)
  have hz {e : Card} (he : U.Central μ m e) (u : α) :
      (z e u : ℝ) = (U.offset u : ℝ) + e.pivotHeight := by
    rw [← Int.cast_add, ← Int.cast_natCast (R := ℝ)]
    exact congrArg Int.cast (Int.toNat_of_nonneg (hvalid he u))
  have hcnt {e : Card} (he : U.Central μ m e) (u : α) :
      (μ - m) / 2 ≤ (z e u : ℝ) + 1 := by
    rw [hz he u, ← Int.cast_add]
    exact (count_lower h he u).trans (le_add_of_nonneg_right zero_le_one)
  have hbal : z a j + z b i = z a i + z b j := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_add, Nat.cast_add, hz ha, hz hb, hz ha, hz hb]
    ring
  have hoff : |(z a i : ℝ) - z a j| ≤ 2 * P.H := by
    rw [hz ha, hz ha, add_sub_add_right_eq_sub]
    exact offset_diff h i j
  have htag : |(z b j : ℝ) - z a j| ≤ 3 * P.H + 4 * sqrt μ := by
    rw [hz hb, hz ha, add_sub_add_left_eq_sub]
    exact height_diff hb ha
  have hpair := poisson_balanced_four_le_exp hp (half_pos hp) _ _ _ _ hbal
    (hcnt ha j) (hcnt ha i) (hcnt hb j) (hcnt hb i) htag hoff
  have hw {e : Card} (he : U.Central μ m e) (u : α) :
      fullCardWeight mean (U.offset u) e =
        poissonWeight (μ - m) (z e u) * fullCardFactor mean e := by
    rw [fullCardWeight, integerPoissonWeight_of_nonneg (hvalid he u), h0]
  have hn : ∀ k, 0 ≤ mean k := by
    intro k
    fin_cases k
    · exact h0.symm ▸ hp.le
    · exact h1
  rw [hw ha i, hw hb j, hw ha j, hw hb i, mul_mul_mul_comm,
    mul_mul_mul_comm (poissonWeight (μ - m) (z a j)), ← mul_assoc (Real.exp 7)]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (fullCardFactor_nonneg hn _)
    (fullCardFactor_nonneg hn _))
  exact hpair.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ((div_le_iff₀ (half_pos hp)).mpr h.scale))
    (mul_nonneg (poissonWeight_pos hp _).le (poissonWeight_pos hp _).le))

end LambertDigits.Resonance.Lattice.Colour.Band
