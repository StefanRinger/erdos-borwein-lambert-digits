import LambertDigits.Pairs.Arithmetic.UnmarkedExcessSelection

/-! # The sharp cumulative upper bound from genuine unmarked excess -/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- Paper: cor:res-natural-conditional (Corollary 3.10). Actual near
dilations and the actual crossing term give a contracting source-prefix
recursion. No linear upper bound on the prefix count is assumed.
-/
theorem unmarkedContractingStep (N C E : ℝ → ℝ) (Γ : ℝ)
    (hmono : Monotone N)
    (hsplit : ∀ u : ℝ, 0 < u → N (2*u) = N u + u*(C u+E u))
    (hcross : Tendsto E atTop (𝓝 0))
    (hex : Tendsto (unmarkedDilationExcess C Γ) atTop (𝓝 0))
    {η ε : ℝ} (hη : 0 < η) (hη4 : η < 1/4) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∃ u : ℝ,
      0 ≤ u ∧ u ≤ (1/(2-2*η))*x ∧ N x ≤ N u+(Γ+2*ε)*u := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    (hex.eventually (gt_mem_nhds (mul_pos hη hε)))
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (hcross.eventually (gt_mem_nhds hε))
  let T := max 1 (max A B)
  refine ⟨2*T,fun x hx => ?_⟩
  let Y := x/2
  have hYT : T ≤ Y := by dsimp only [Y]; linarith
  have hY1 : 1 ≤ Y := (le_max_left _ _).trans hYT
  have hYA : A ≤ Y := (le_max_left _ _).trans ((le_max_right _ _).trans hYT)
  have hYB : B ≤ Y := (le_max_right _ _).trans ((le_max_right _ _).trans hYT)
  obtain ⟨a,ha,hgood⟩ := unmarkedGoodNearDilation C Γ Y hη (by linarith)
    hε (hA Y hYA)
  let u := (D Y : ℝ)*Y/a
  have ha0 : (0 : ℝ) < a := by exact_mod_cast dilations_pos ha
  have haD : (a : ℝ) ≤ D Y := by exact_mod_cast dilations_le ha
  have halo : (1-η)*(D Y : ℝ) < a := dilations_restricted ha
  have hYu : Y ≤ u := by
    apply (le_div_iff₀ ha0).mpr
    nlinarith
  have hu : u ≤ Y/(1-η) := by
    apply (div_le_div_iff₀ ha0 (show 0 < 1-η by linarith)).mpr
    nlinarith
  have hu0 : 0 < u := by linarith
  have hsmall : u ≤ (1/(2-2*η))*x := by
    apply hu.trans_eq
    dsimp only [Y]
    field_simp
    <;> ring
  have hxu : x ≤ 2*u := by dsimp only [Y] at hYu; linarith
  have hcr := (hB u (hYB.trans hYu)).le
  refine ⟨u,hu0.le,hsmall,?_⟩
  calc
    N x ≤ N (2*u) := hmono hxu
    _ = N u+u*(C u+E u) := hsplit u hu0
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left (add_le_add hgood hcr) hu0.le
      dsimp only [u] at hm ⊢
      nlinarith

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The existing
geometric recursion theorem closes the sharp cumulative upper bound,
without adding a second-moment or correlation hypothesis.
-/
theorem unmarkedCumulativeUpper (N C E : ℝ → ℝ) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hmono : Monotone N)
    (hsplit : ∀ u : ℝ, 0 < u → N (2*u) = N u+u*(C u+E u))
    (hcross : Tendsto E atTop (𝓝 0))
    (hex : Tendsto (unmarkedDilationExcess C Γ) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, N X/X ≤ Γ+ε := by
  intro ε hε
  let η := min (1/8 : ℝ) (ε/(16*(Γ+ε+1)))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη8 : η ≤ 1/8 := min_le_left _ _
  have hηb : 16*η*(Γ+ε+1) ≤ ε := by
    have hh := (le_div_iff₀ (show 0 < 16*(Γ+ε+1) by positivity)).mp
      (min_le_right (1/8 : ℝ) (ε/(16*(Γ+ε+1))))
    change η*(16*(Γ+ε+1)) ≤ ε at hh
    nlinarith
  let ρ := 1/(2-2*η)
  have hρ0 : 0 < ρ := one_div_pos.mpr (by linarith)
  have hρ1 : ρ < 1 := (div_lt_one (by linarith : 0 < 2-2*η)).mpr (by linarith)
  obtain ⟨X₀,hstep⟩ := unmarkedContractingStep N C E Γ hmono hsplit hcross hex
    hη (by linarith) (by positivity : 0 < ε/8)
  have hupper := LambertDigits.NumberFields.Galois.global_upper_of_contracting_step N
    ρ (Γ+2*(ε/8)) X₀ hρ0 hρ1 (by positivity)
    (hmono.monotoneOn (Set.Ici 0)) hstep (ε/2) (by positivity)
  have hcoef : (Γ+2*(ε/8))*ρ/(1-ρ) ≤ Γ+ε/2 := by
    have he : (Γ+2*(ε/8))*ρ/(1-ρ) = (Γ+ε/4)/(1-2*η) := by
      have hden : 0 < 2-2*η := by linarith
      have hgap : 0 < 1-2*η := by linarith
      have hρden : ρ*(2-2*η) = 1 := div_mul_cancel₀ 1 hden.ne'
      have hratio : ρ/(1-ρ) = 1/(1-2*η) := by
        apply (div_eq_div_iff (sub_pos.mpr hρ1).ne' hgap.ne').mpr
        nlinarith
      rw [mul_div_assoc,hratio]
      ring
    rw [he]
    apply (div_le_iff₀ (show 0 < 1-2*η by linarith)).mpr
    nlinarith [mul_nonneg hη.le hε.le]
  filter_upwards [hupper,eventually_gt_atTop (0 : ℝ)] with X hX hX0
  apply (div_le_iff₀ hX0).mpr
  exact hX.trans (mul_le_mul_of_nonneg_right (by linarith) hX0.le)

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.unmarkedContractingStep
#print axioms LambertDigits.Pairs.Arithmetic.unmarkedCumulativeUpper
