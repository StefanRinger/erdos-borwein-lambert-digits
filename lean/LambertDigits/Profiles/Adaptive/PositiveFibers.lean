import LambertDigits.Profiles.Adaptive.LocalClass
import LambertDigits.Foundations.Canonical.Foundations_Entropy.PoissonCentral

/-! # The finite profile-fiber estimate after root-window comparison

The comparison factor F and additive chain error e are both explicit.
Plateaus are permitted; no injectivity of the profile is asserted.
-/

noncomputable section
open Finset Real
open scoped Classical BigOperators

namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:positive (Proposition F.32), a finite interval fiber
after comparison across several root windows, including its additive error.
-/
theorem positiveIntervalCardinality (ψ : ℕ → ℤ) (b : ℕ) (T : Finset ℕ)
    {F s e : ℝ} (hF : 0 < F) (hs : 0 < s) (he : 0 ≤ e)
    (a q : ℝ) (hq : 0 ≤ q)
    (hlower : ∀ z ∈ T, ∀ w ∈ T, z < w →
      s / F * ((w : ℝ) - (z : ℝ)) - e ≤ variation ψ (z+b) (w+b))
    (hvalues : ∀ z ∈ T, a ≤ (ψ (z+b) : ℝ) ∧ (ψ (z+b) : ℝ) ≤ a+q) :
    (T.card : ℝ) ≤ 1 + F * (q+e) / s := by
  by_cases hT : T.Nonempty
  · let lo := T.min' hT
    let hi := T.max' hT
    have hlo : lo ∈ T := min'_mem T hT
    have hhi : hi ∈ T := max'_mem T hT
    have hlohi : lo ≤ hi := min'_le T hi hhi
    have hsub : T ⊆ Icc lo hi := by
      intro z hz
      exact mem_Icc.mpr ⟨min'_le T z hz, le_max' T z hz⟩
    have hcard : T.card ≤ hi+1-lo := by
      simpa only [Nat.card_Icc] using card_le_card hsub
    have hcardR : (T.card : ℝ) ≤ (hi : ℝ)-(lo : ℝ)+1 := by
      have hh : (T.card : ℝ) ≤ ((hi+1-lo : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hh
      linarith
    have hspan : (hi : ℝ)-(lo : ℝ) ≤ F*(q+e)/s := by
      by_cases heq : lo = hi
      · rw [heq, sub_self]
        exact div_nonneg (mul_nonneg hF.le (add_nonneg hq he)) hs.le
      · have hlt : lo < hi := lt_of_le_of_ne hlohi heq
        have hl := hlower lo hlo hi hhi hlt
        have hvar : variation ψ (lo+b) (hi+b) ≤ q := by
          unfold variation
          apply abs_le.mpr
          have hvl := hvalues lo hlo
          have hvh := hvalues hi hhi
          constructor <;> linarith
        have hlow : s/F*((hi : ℝ)-(lo : ℝ)) ≤ q+e := by linarith
        apply (le_div_iff₀ hs).mpr
        calc
          ((hi : ℝ)-(lo : ℝ))*s = F*(s/F*((hi : ℝ)-(lo : ℝ))) := by
            field_simp [hF.ne']
            <;> ring
          _ ≤ F*(q+e) := mul_le_mul_of_nonneg_left hlow hF.le
    linarith
  · have hzero : T = ∅ := not_nonempty_iff_eq_empty.mp hT
    rw [hzero, card_empty, Nat.cast_zero]
    exact add_nonneg zero_le_one (div_nonneg (mul_nonneg hF.le (add_nonneg hq he)) hs.le)

/-- Paper: prop:positive (Proposition F.32), the explicit constant
1+F(q₀+e)/s ≤ 3eF/min(s,1), with q₀=max(1,s).
-/
theorem positiveFiberConstant {F s e : ℝ} (hF : 1 ≤ F) (hs : 0 < s) (he : 1 ≤ e) :
    1 + F * (max 1 s + e) / s ≤ 3 * e * F / min s 1 := by
  have hF0 : 0 ≤ F := by linarith
  have heF : F ≤ e*F := by nlinarith
  have hone : 1 ≤ e*F := by linarith
  by_cases hs1 : s ≤ 1
  · rw [max_eq_left hs1, min_eq_left hs1]
    apply (le_div_iff₀ hs).mpr
    calc
      (1+F*(1+e)/s)*s = s+F+e*F := by field_simp [hs.ne']; ring
      _ ≤ 3*e*F := by nlinarith
  · have h1s : 1 ≤ s := le_of_lt (lt_of_not_ge hs1)
    rw [max_eq_right h1s, min_eq_right h1s, div_one]
    have hquot : F*(s+e)/s ≤ F+e*F := by
      apply (div_le_iff₀ hs).mpr
      have hmul := mul_le_mul_of_nonneg_left h1s (show 0 ≤ e*F by positivity)
      nlinarith
    nlinarith

/-- Paper: prop:positive (Proposition F.32), the conditional central
Poisson interval cap θ=18eF/(sqrt(mu) min(s,1)). No arithmetic-remainder
independence is assumed.
-/
theorem positivePoissonIntervalMass (ψ : ℕ → ℤ) (b : ℕ)
    {F s e μ u : ℝ} (hF : 1 ≤ F) (hs : 0 < s) (he : 1 ≤ e)
    (hμ : 1 ≤ μ) (hu : 2 ≤ u)
    (hlower : ∀ z ∈ LambertDigits.Foundations.Entropy.poissonCentral μ u,
      ∀ w ∈ LambertDigits.Foundations.Entropy.poissonCentral μ u, z < w →
        s/F*((w : ℝ)-(z : ℝ))-e ≤ variation ψ (z+b) (w+b))
    (a : ℝ) :
    (∑ z ∈ (LambertDigits.Foundations.Entropy.poissonCentral μ u).filter (fun z =>
      a ≤ (ψ (z+b) : ℝ) ∧ (ψ (z+b) : ℝ) ≤ a+max 1 s),
      LambertDigits.Foundations.Entropy.poissonCentralWeight μ u z) ≤
        18*e*F/(sqrt μ*min s 1) := by
  let T := (LambertDigits.Foundations.Entropy.poissonCentral μ u).filter (fun z =>
    a ≤ (ψ (z+b) : ℝ) ∧ (ψ (z+b) : ℝ) ≤ a+max 1 s)
  have hcard : (T.card : ℝ) ≤ 3*e*F/min s 1 := by
    apply (positiveIntervalCardinality ψ b T (by linarith : 0 < F) hs
      (by linarith : 0 ≤ e) a (max 1 s) (by positivity) ?_ ?_).trans
      (positiveFiberConstant hF hs he)
    · intro z hz w hw hzw
      exact hlower z (mem_filter.mp hz).1 w (mem_filter.mp hw).1 hzw
    · intro z hz
      exact (mem_filter.mp hz).2
  have hroot : 0 < sqrt μ := sqrt_pos.mpr (by linarith)
  have hmin : 0 < min s 1 := lt_min hs zero_lt_one
  change (∑ z ∈ T, LambertDigits.Foundations.Entropy.poissonCentralWeight μ u z) ≤ _
  calc
    _ ≤ ∑ _z ∈ T, 6/sqrt μ := by
      apply sum_le_sum
      intro z _
      exact LambertDigits.Foundations.Entropy.poisson_central_atom hμ hu z
    _ = (T.card : ℝ)*(6/sqrt μ) := by simp
    _ ≤ (3*e*F/min s 1)*(6/sqrt μ) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 18*e*F/(sqrt μ*min s 1) := by
      field_simp [hroot.ne',hmin.ne']
      <;> ring

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.positiveIntervalCardinality
#print axioms LambertDigits.Profiles.Adaptive.positiveFiberConstant
#print axioms LambertDigits.Profiles.Adaptive.positivePoissonIntervalMass
