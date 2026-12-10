import LambertDigits.Additive.TwoFrequencySplit
import LambertDigits.Additive.PowerMatchingFibers

/-! # Positive orientation of the actual nonlinear exponent pairs -/
noncomputable section
open Finset LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), one positive
orientation of each unequal floor-power exponent pair. -/
def powerExponentPairs (alpha : ℝ) (K : ℕ) : Finset (ℕ×ℕ) :=
  ((range (K+1))×ˢ(range (K+1))).filter
    (fun kl => powerValue alpha kl.2 < powerValue alpha kl.1)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
positive source gap forced by equality of the two nonlinear images. -/
def powerPairGap (alpha : ℝ) (kl : ℕ×ℕ) : ℕ :=
  powerValue alpha kl.1-powerValue alpha kl.2

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every retained
exponent pair has a nonzero actual source gap. -/
theorem powerPairGapPos {alpha : ℝ} {K : ℕ} {kl : ℕ×ℕ}
    (hkl : kl∈powerExponentPairs alpha K) : 0<powerPairGap alpha kl :=
  Nat.sub_pos_of_lt (mem_filter.mp hkl).2

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), exponent
indices on the retained pairs stay below the paper cutoff. -/
theorem powerExponentPairBounds {alpha : ℝ} {K : ℕ} {kl : ℕ×ℕ}
    (hkl : kl∈powerExponentPairs alpha K) : kl.1≤K ∧ kl.2≤K := by
  obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hkl).1
  constructor <;> (have h1 := mem_range.mp hl; have h2 := mem_range.mp hr; omega)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the number
of actual two-site model tests is at most (K+1)². -/
theorem powerExponentPairsCardLe (alpha : ℝ) (K : ℕ) :
    (powerExponentPairs alpha K).card≤(K+1)^2 := by
  have h := card_filter_le ((range (K+1))×ˢ(range (K+1)))
    (fun kl => powerValue alpha kl.2 < powerValue alpha kl.1)
  simpa only [powerExponentPairs,card_product,card_range,pow_two] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
ordered source count, before the upper source endpoint is restored. -/
def powerPairSourceCount (alpha : ℝ) (K : ℕ) (u : ℝ) : ℂ :=
  2*∑kl∈powerExponentPairs alpha K,
    twoFrequencyCount (powerPairGap alpha kl) kl.1 kl.2 u

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
ordered product-kernel source sum, with no model substitution yet. -/
def powerPairLow (alpha : ℝ) (K : ℕ) (X u : ℝ) : ℂ :=
  2*∑kl∈powerExponentPairs alpha K,
    twoFrequencyLow (powerPairGap alpha kl) kl.1 kl.2 X u

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the positive
orientation doubled is exactly the full unequal-fibre Poisson sum. -/
theorem powerPairProductIdentity (alpha : ℝ) (K : ℕ) (p : ℕ → ℂ) :
    2*(∑kl∈powerExponentPairs alpha K,p kl.1*p kl.2)=
      (∑k∈range (K+1),p k)^2-powerMatchingSum alpha K p := by
  let S := range (K+1)
  have hleft : (∑kl∈powerExponentPairs alpha K,p kl.1*p kl.2)=
      ∑k∈S,∑l∈S,if powerValue alpha l<powerValue alpha k then p k*p l else 0 := by
    simp only [powerExponentPairs,sum_filter,sum_product,S]
  have hreverse : (∑k∈S,∑l∈S,if powerValue alpha k<powerValue alpha l then p k*p l else 0)=
      ∑k∈S,∑l∈S,if powerValue alpha l<powerValue alpha k then p k*p l else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    apply sum_congr rfl
    intro l hl
    split_ifs <;> ring
  have hmatch : powerMatchingSum alpha K p=
      ∑k∈S,∑l∈S,if powerValue alpha l=powerValue alpha k then p k*p l else 0 := by
    simp only [powerMatchingSum,powerValueFiber,sum_filter,S]
  have hfull : (∑k∈S,p k)^2=
      (∑k∈S,∑l∈S,if powerValue alpha l<powerValue alpha k then p k*p l else 0)+
      (∑k∈S,∑l∈S,if powerValue alpha k<powerValue alpha l then p k*p l else 0)+
      (∑k∈S,∑l∈S,if powerValue alpha l=powerValue alpha k then p k*p l else 0) := by
    rw [pow_two,sum_mul]
    simp_rw [mul_sum]
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro l hl
    rcases lt_trichotomy (powerValue alpha l) (powerValue alpha k) with h | h | h
    · simp [h,not_lt_of_gt h,ne_of_lt h]
    · simp [h]
    · simp [h,not_lt_of_gt h,Ne.symm (ne_of_lt h)]
  rw [hleft,hmatch]
  rw [hreverse] at hfull
  dsimp only [S] at hfull ⊢
  linear_combination -hfull

end LambertDigits.Additive
