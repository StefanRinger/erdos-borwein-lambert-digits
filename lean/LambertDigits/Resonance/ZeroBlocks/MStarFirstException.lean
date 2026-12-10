import LambertDigits.Resonance.ZeroBlocks.Regularity
import LambertDigits.Resonance.ZeroBlocks.MStarTail

/-!
# The first exceptional event for the literal coefficient series

Regularity and the absolute far tail are tested on the same integer in
the same dyadic interval. Their union has density tending to zero.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Resonance.ZeroBlocks

theorem dyadicFrequency_or_le (P Q : ℕ → Prop) (N : ℕ) :
    dyadicFrequency (fun n => P n ∨ Q n) N ≤
      dyadicFrequency P N + dyadicFrequency Q N := by
  have heq : (Ioc N (2 * N)).filter (fun n => P n ∨ Q n) =
      (Ioc N (2 * N)).filter P ∪ (Ioc N (2 * N)).filter Q := by
    ext n
    simp only [mem_filter, mem_union]
    tauto
  have hc : (((Ioc N (2 * N)).filter (fun n => P n ∨ Q n)).card : ℝ) ≤
      (((Ioc N (2 * N)).filter P).card : ℝ) +
        (((Ioc N (2 * N)).filter Q).card : ℝ) := by
    rw [heq]
    exact_mod_cast card_union_le ((Ioc N (2 * N)).filter P) ((Ioc N (2 * N)).filter Q)
  have h := div_le_div_of_nonneg_right hc (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  rw [add_div] at h
  unfold dyadicFrequency
  convert h using 1 <;> congr

theorem dyadicFrequency_or_tendsto_zero {P Q : ℕ → ℕ → Prop}
    (hP : Tendsto (fun N : ℕ => dyadicFrequency (P N) N) atTop (𝓝 0))
    (hQ : Tendsto (fun N : ℕ => dyadicFrequency (Q N) N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => dyadicFrequency (fun n => P N n ∨ Q N n) N)
      atTop (𝓝 0) := by
  have hsum := hP.add hQ
  simp only [zero_add] at hsum
  exact squeeze_zero' (Eventually.of_forall (fun N => dyadicFrequency_nonneg _ N))
    (Eventually.of_forall (fun N => dyadicFrequency_or_le (P N) (Q N) N)) hsum

/-- The first exceptional event in Step 4, at an arbitrary fixed positive
tail threshold. Both disjuncts concern the same site `n`. -/
def firstException (w S B : ℕ) (g : ℕ → ℤ) (δ : ℝ) (n : ℕ) : Prop :=
  ¬IsRegular w S n ∨ δ ≤ absoluteFarTail B g n S

/-- A single positive tail exponent works for every base, threshold and
pair of scales satisfying the displayed hypotheses. -/
theorem exists_firstException_exponent {a : ℕ} {g : ℕ → ℤ} (hg : IsMStar a g) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ B : ℕ, 2 ≤ B → ∀ δ : ℝ, 0 < δ → ∀ w S : ℕ → ℕ,
        (∀ᶠ N : ℕ in atTop, 0 < w N) →
        (∀ᶠ N : ℕ in atTop, S N ≤ N) →
        Tendsto (fun N : ℕ => (S N : ℝ) / w N) atTop (𝓝 0) →
        (∀ᶠ N : ℕ in atTop,
          LambertDigits.Digits.Foundation.Resonant.logarithmicTailCutoff ((B : ℝ) ^ η) N ≤ S N) →
        Tendsto (fun N : ℕ => dyadicFrequency
          (firstException (w N) (S N) B g δ) N) atTop (𝓝 0) := by
  obtain ⟨η, hη, hη1, htail⟩ := exists_absoluteTail_exponent hg
  refine ⟨η, hη, hη1, ?_⟩
  intro B hB δ hδ w S hw hS hratio hcutoff
  exact dyadicFrequency_or_tendsto_zero
    (irregular_dyadicFrequency_tendsto_zero hw hS hratio)
    (htail B hB δ hδ S hcutoff)

/-- The literal `(x1)` threshold `B^(-L)/4` of the zero-block proof. -/
theorem exists_x1_exponent {a : ℕ} {g : ℕ → ℤ} (hg : IsMStar a g) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ B : ℕ, 2 ≤ B → ∀ L : ℕ, ∀ w S : ℕ → ℕ,
        (∀ᶠ N : ℕ in atTop, 0 < w N) →
        (∀ᶠ N : ℕ in atTop, S N ≤ N) →
        Tendsto (fun N : ℕ => (S N : ℝ) / w N) atTop (𝓝 0) →
        (∀ᶠ N : ℕ in atTop,
          LambertDigits.Digits.Foundation.Resonant.logarithmicTailCutoff ((B : ℝ) ^ η) N ≤ S N) →
        Tendsto (fun N : ℕ => dyadicFrequency
          (firstException (w N) (S N) B g (1 / (4 * (B : ℝ) ^ L))) N)
          atTop (𝓝 0) := by
  obtain ⟨η, hη, hη1, hx⟩ := exists_firstException_exponent hg
  refine ⟨η, hη, hη1, ?_⟩
  intro B hB L w S hw hS hratio hcutoff
  have hBr : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  exact hx B hB _ (by positivity) w S hw hS hratio hcutoff

#print axioms dyadicFrequency_or_tendsto_zero
#print axioms exists_firstException_exponent
#print axioms exists_x1_exponent

end LambertDigits.Resonance.ZeroBlocks
