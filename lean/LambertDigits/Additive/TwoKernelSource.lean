import LambertDigits.Additive.TwoKernelProfiles
import LambertDigits.Additive.TwoFrequencySplit

/-! # The real source-rest comparison for the two-frequency kernel -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
unconditioned bad-event proportion on the original real source scale. -/
def sourceBadMean (u : ℝ) (good : ℕ → Prop) : ℝ :=
  (((sample u).filter (fun n => ¬good n)).card : ℝ)/u

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), comparison
on an actual source event keeps its original mass and pays only its complement. -/
theorem finiteSourceBadComparison {u M : ℝ} (hu : 0<u) (good : ℕ → Prop)
    (F G : ℕ → ℂ) (B : ℕ → ℝ)
    (hF : ∀n,‖F n‖≤M) (hG : ∀n,‖G n‖≤M) (hB : ∀n,0≤B n)
    (hgood : ∀n∈sample u,good n → ‖F n-G n‖≤B n) :
    ‖sourcesMean u F-sourcesMean u G‖≤
      (∑n∈sample u,B n)/u+2*M*sourceBadMean u good := by
  have hind : (∑n∈sample u,if good n then (0 : ℝ) else 1)=
      (((sample u).filter (fun n => ¬good n)).card : ℝ) := by
    rw [card_filter]
    push_cast
    exact sum_congr rfl (fun n hn => by by_cases h : good n <;> simp [h])
  calc
    _ ≤ (∑n∈sample u,‖F n-G n‖)/u := sources_mean_difference_norm_le hu F G
    _ ≤ (∑n∈sample u,(B n+2*M*(if good n then (0 : ℝ) else 1)))/u := by
      apply div_le_div_of_nonneg_right _ hu.le
      apply sum_le_sum
      intro n hn
      by_cases hg : good n
      · simpa only [if_pos hg,mul_zero,add_zero] using hgood n hn hg
      · rw [if_neg hg,mul_one]
        have hh := (norm_sub_le (F n) (G n)).trans (add_le_add (hF n) (hG n))
        linarith [hB n]
    _ = _ := by
      rw [sum_add_distrib,←mul_sum,hind]
      unfold sourceBadMean
      ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
two-dimensional low source mean is compared before any model averaging.
The good-event hypotheses are exactly the two true outer-prime caps. -/
theorem twoKernelSourceError {X u M A : ℝ} (hu : 0<u) (b k l : ℕ)
    (good : ℕ → Prop) (hA : 0≤A)
    (hK : ∀x : ℝ,‖kernel (L₀ X) x‖≤M)
    (hshift : ∀x y δ ε : ℝ, |δ|≤(w X : ℝ) → |ε|≤(w X : ℝ) →
      ‖kernel (L₀ X) (x+δ)*kernel (L₀ X) (y+ε)-kernel (L₀ X) x*kernel (L₀ X) y‖≤
        A*(gridProfile (L₀ X) x*gridProfile (L₀ X) y))
    (hgood : ∀n∈sample u,good n →
      outsideCount X u n≤w X ∧ outsideCount X u (n+b)≤w X) :
    ‖twoFrequencyLow b k l X u-twoSiteMiddleMean X u b (twoKernelTest (L₀ X) k l)‖≤
      A*(twoSiteMiddleMean X u b (fun z => (twoKernelProfile (L₀ X) k l z : ℂ))).re+
        2*M^2*sourceBadMean u good := by
  have hM : 0≤M := (norm_nonneg (kernel (L₀ X) 0)).trans (hK 0)
  have hpoint (x y : ℝ) : ‖kernel (L₀ X) x*kernel (L₀ X) y‖≤M^2 := by
    rw [norm_mul,pow_two]
    exact mul_le_mul (hK x) (hK y) (norm_nonneg _) hM
  have hh := finiteSourceBadComparison hu good
    (fun n => kernel (L₀ X) ((omega n : ℝ)-(k : ℝ))*
      kernel (L₀ X) ((omega (n+b) : ℝ)-(l : ℝ)))
    (fun n => twoKernelTest (L₀ X) k l (meanCount X u n,meanCount X u (n+b)))
    (fun n => A*twoKernelProfile (L₀ X) k l (meanCount X u n,meanCount X u (n+b)))
    (fun n => hpoint _ _) (fun n => hpoint _ _)
    (fun n => mul_nonneg hA (twoKernelProfileNonneg _ _ _ _)) (by
      intro n hn hg
      obtain ⟨hleft,hright⟩ := hgood n hn hg
      have hleftR : |(outsideCount X u n : ℝ)|≤(w X : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast hleft
      have hrightR : |(outsideCount X u (n+b) : ℝ)|≤(w X : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast hright
      rw [omega_mean_outside X u n,omega_mean_outside X u (n+b)]
      simp only [Nat.cast_add,twoKernelTest,twoKernelProfile]
      convert hshift ((meanCount X u n : ℝ)-(k : ℝ))
        ((meanCount X u (n+b) : ℝ)-(l : ℝ))
        (outsideCount X u n : ℝ) (outsideCount X u (n+b) : ℝ) hleftR hrightR using 1 <;>
        congr 2 <;> ring)
  have he : (∑n∈sample u,A*twoKernelProfile (L₀ X) k l
      (meanCount X u n,meanCount X u (n+b)))/u =
      A*(twoSiteMiddleMean X u b (fun z => (twoKernelProfile (L₀ X) k l z : ℂ))).re := by
    change _ = A*(sourcesMean u (fun n =>
      (twoKernelProfile (L₀ X) k l (meanCount X u n,meanCount X u (n+b)) : ℂ))).re
    rw [sources_mean_of_real_re,←mul_sum]
    ring
  rw [he] at hh
  exact hh

end LambertDigits.Additive
