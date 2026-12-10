import LambertDigits.Additive.PowerPairParameters

/-! # The finite gap set used by the one common source cap -/
noncomputable section
open Filter Finset Real LambertDigits.Collision
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), exactly zero
and the genuine positive nonlinear exponent gaps, fixed at the outer scale. -/
def powerPairGapSet (alpha X : ℝ) : Finset ℕ :=
  insert 0 ((powerExponentPairs alpha (Nonlinear.exponentCap alpha X)).image (powerPairGap alpha))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the common
cap always includes the original unshifted source. -/
theorem zeroMemPowerPairGapSet (alpha X : ℝ) : 0∈powerPairGapSet alpha X := mem_insert_self _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every actual
two-frequency pair reads a gap in the common source cap. -/
theorem powerPairGapMem {alpha X : ℝ} {kl : ℕ×ℕ}
    (hkl : kl∈powerExponentPairs alpha (Nonlinear.exponentCap alpha X)) :
    powerPairGap alpha kl∈powerPairGapSet alpha X :=
  mem_insert_of_mem (mem_image.mpr ⟨kl,hkl,rfl⟩)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the cap's
actual finite union has O_alpha(lambda²) elements. -/
theorem powerPairGapSetCardBound {alpha X : ℝ} (ha : 1/2<alpha) (hX : 1≤lambda X) :
    ((powerPairGapSet alpha X).card : ℝ)≤(1+(3*alpha+6)^2)*lambda X^2 := by
  have hn : (powerPairGapSet alpha X).card≤
      (powerExponentPairs alpha (Nonlinear.exponentCap alpha X)).card+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le) 1)
  have hr : ((powerPairGapSet alpha X).card : ℝ)≤
      ((powerExponentPairs alpha (Nonlinear.exponentCap alpha X)).card : ℝ)+1 := by exact_mod_cast hn
  have hh := powerExponentPairCardBound ha hX
  have hs : (1 : ℝ)≤lambda X^2 := one_le_pow₀ hX
  nlinarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), all members
of the genuine cap set lie in every inner source scale. -/
theorem powerPairGapSetBoundEventually {alpha : ℝ} (ha : 1/2<alpha) (ha3 : alpha<3) :
    ∀ᶠ X : ℝ in atTop, ∀b∈powerPairGapSet alpha X, (b : ℝ)≤sqrt X := by
  filter_upwards [powerPairGapRangesEventually ha ha3 (by norm_num : (0 : ℝ)<1)]
    with X hX b hb
  rcases mem_insert.mp hb with rfl | hb
  · simpa only [Nat.cast_zero] using sqrt_nonneg X
  · obtain ⟨kl,hkl,rfl⟩ := mem_image.mp hb
    exact (hX kl hkl).2.1

end LambertDigits.Additive
