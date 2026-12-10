import LambertDigits.Pairs.Arithmetic.UnmarkedCounts
import LambertDigits.NumberFields.Galois.ResonanceGeometricUpperBound

/-! # A genuine near dilation selected from the original unmarked excess -/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The positive
part is formed before the original full dilation mean.
-/
def unmarkedDilationExcess (C : ℝ → ℝ) (Γ : ℝ) (Y : ℝ) : ℝ :=
  (∑ a ∈ words Y (1/2), max 0 (C ((D Y : ℝ)*Y/a) - Γ)) / M Y (1/2)

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The near
dilation family is a genuine subset of the original full family.
-/
theorem unmarkedNearWordsSubset (Y : ℝ) {η : ℝ} (hη : η ≤ 1/2) :
    words Y η ⊆ words Y (1/2) := by
  intro a ha
  obtain ⟨hmem,hnear⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨hmem,?_⟩
  have hD := Nat.cast_nonneg (α := ℝ) (D Y)
  nlinarith

/-- Paper: cor:res-natural-conditional (Corollary 3.10). A small
actual positive excess selects a near dilation with a small collision
value; no prior pointwise collision upper bound is assumed.
-/
theorem unmarkedGoodNearDilation (C : ℝ → ℝ) (Γ Y : ℝ) {η ε : ℝ}
    (hη : 0 < η) (hηhalf : η ≤ 1/2) (hε : 0 < ε)
    (hex : unmarkedDilationExcess C Γ Y < η*ε) :
    ∃ a ∈ words Y η, C ((D Y : ℝ)*Y/a) ≤ Γ+ε := by
  by_contra hn
  push_neg at hn
  have hlower : (M Y η : ℝ)*ε ≤
      ∑ a ∈ words Y η, max 0 (C ((D Y : ℝ)*Y/a)-Γ) := by
    calc
      _ = ∑ _a ∈ words Y η, ε := by simp only [sum_const,nsmul_eq_mul,M]
      _ ≤ _ := sum_le_sum fun a ha => by
        have hpoint := le_max_right 0 (C ((D Y : ℝ)*Y/a)-Γ)
        have hbad := hn a ha
        linarith
  have hsub : (∑ a ∈ words Y η, max 0 (C ((D Y : ℝ)*Y/a)-Γ)) ≤
      ∑ a ∈ words Y (1/2), max 0 (C ((D Y : ℝ)*Y/a)-Γ) :=
    sum_le_sum_of_subset_of_nonneg (unmarkedNearWordsSubset Y hηhalf)
      (fun _ _ _ => le_max_left _ _)
  have hM : (0 : ℝ) < M Y (1/2) := by
    exact_mod_cast M_pos Y (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  have hu := (div_lt_iff₀ hM).mp hex
  have hnear : η*(D Y : ℝ) ≤ M Y η :=
    (card_dilations_bounds (D Y) hη.le (by linarith)).1
  have hfull : M Y (1/2) ≤ D Y := by
    have hs : words Y (1/2) ⊆ Icc 1 (D Y) := filter_subset _ _
    have hh := card_le_card hs
    simpa only [M,Nat.card_Icc,Nat.add_sub_cancel] using hh
  have hfullR : (M Y (1/2) : ℝ) ≤ D Y := by exact_mod_cast hfull
  have hm1 := mul_le_mul_of_nonneg_right hnear hε.le
  have hm2 := mul_le_mul_of_nonneg_left hfullR (mul_nonneg hη.le hε.le)
  change (∑ a ∈ words Y (1/2), max 0 (C ((D Y : ℝ)*Y/a)-Γ)) <
    η*ε*M Y (1/2) at hu
  nlinarith

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The free
notation is exactly the paper's existing plus excess, with the same set
of dilations and the same normalization.
-/
theorem unmarkedDilationExcessPlus :
    unmarkedDilationExcess LambertDigits.Arithmetic.Model.Cplus (1/2) = LambertDigits.Sieve.Shared.excessPlus := by
  funext Y
  simp only [unmarkedDilationExcess,LambertDigits.Sieve.Shared.excessPlus,M,
    words_half_eq_full]

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The minus
excess has its own actual collision function and the identical full mean.
-/
theorem unmarkedDilationExcessMinus :
    unmarkedDilationExcess LambertDigits.Arithmetic.Model.Cminus (1/2) = LambertDigits.Sieve.Shared.excessMinus := by
  funext Y
  simp only [unmarkedDilationExcess,LambertDigits.Sieve.Shared.excessMinus,M,
    words_half_eq_full]

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.unmarkedGoodNearDilation
