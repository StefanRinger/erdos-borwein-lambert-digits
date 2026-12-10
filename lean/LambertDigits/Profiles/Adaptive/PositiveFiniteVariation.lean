import LambertDigits.Profiles.Adaptive.WindowEnvelope

/-! # Exact telescoping of profile variation along root-window pieces -/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Profiles.Adaptive

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:positive
(Proposition F.32). On either monotone tail, ordered variations add exactly.
-/
theorem ProfileClass.variationAddOfLe
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {a b d : ℕ}
    (ha : N ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    variation ψ a d = variation ψ a b + variation ψ b d := by
  have hb : N ≤ b := ha.trans hab
  have hd : N ≤ d := hb.trans hbd
  rcases hK.monotoneTail with hm | hm
  · have hab' : (ψ a : ℝ) ≤ (ψ b : ℝ) := by exact_mod_cast hm ha hb hab
    have hbd' : (ψ b : ℝ) ≤ (ψ d : ℝ) := by exact_mod_cast hm hb hd hbd
    simp only [variation, abs_of_nonneg (sub_nonneg.mpr hab'),
      abs_of_nonneg (sub_nonneg.mpr hbd'),
      abs_of_nonneg (sub_nonneg.mpr (hab'.trans hbd'))]
    ring
  · have hab' : (ψ b : ℝ) ≤ (ψ a : ℝ) := by exact_mod_cast hm ha hb hab
    have hbd' : (ψ d : ℝ) ≤ (ψ b : ℝ) := by exact_mod_cast hm hb hd hbd
    simp only [variation, abs_of_nonpos (sub_nonpos.mpr hab'),
      abs_of_nonpos (sub_nonpos.mpr hbd'),
      abs_of_nonpos (sub_nonpos.mpr (hbd'.trans hab'))]
    ring

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:positive
(Proposition F.32). A finite increasing path pays one additive error per
piece, while all real lengths telescope without rounding loss.
-/
theorem ProfileClass.increasingPathVariationBounds
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (path : ℕ → ℕ)
    (hN : N ≤ path 0) (hmono : Monotone path) (A B : ℝ) (r : ℕ)
    (hstep : ∀ j, j < r →
      A*((path (j+1) : ℝ)-(path j : ℝ))-1 ≤ variation ψ (path j) (path (j+1)) ∧
      variation ψ (path j) (path (j+1)) ≤
        B*((path (j+1) : ℝ)-(path j : ℝ))+1) :
    A*((path r : ℝ)-(path 0 : ℝ))-(r : ℝ) ≤ variation ψ (path 0) (path r) ∧
      variation ψ (path 0) (path r) ≤
        B*((path r : ℝ)-(path 0 : ℝ))+(r : ℝ) := by
  induction r with
  | zero => simp [variation]
  | succ r ih =>
      have hprev := ih (fun j hj => hstep j (by omega))
      have hlast := hstep r (by omega)
      have hadd := hK.variationAddOfLe hN (hmono (Nat.zero_le r))
        (hmono (Nat.le_succ r))
      rw [hadd]
      push_cast
      constructor <;> nlinarith

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:positive
(Proposition F.32). A genuine short central step lies in its own
left endpoint's root window, preserving the original error one.
-/
theorem ProfileClass.shortCentralVariationBounds
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {V a b : ℕ} {slo shi : ℝ}
    (hV : 40 ≤ V) (hscale : 120 ≤ c*sqrt (V : ℝ))
    (haN : N ≤ a) (ha : 3*(V : ℝ)/4-1 ≤ (a : ℝ)) (hab : a ≤ b)
    (hdist : (b : ℝ)-(a : ℝ) ≤ (⌈c*sqrt (V : ℝ)/3⌉₊ : ℝ))
    (hlo : slo ≤ s a) (hhi : s a ≤ shi) :
    slo/Γ*((b : ℝ)-(a : ℝ))-1 ≤ variation ψ a b ∧
      variation ψ a b ≤ Γ*shi*((b : ℝ)-(a : ℝ))+1 := by
  by_cases heq : a = b
  · subst b
    simp [variation]
  have hlt : a < b := lt_of_le_of_ne hab heq
  have hΓ : 0 ≤ Γ := by linarith [hK.gammaGeOne]
  have hlen : 0 ≤ (b : ℝ)-(a : ℝ) := sub_nonneg.mpr (by exact_mod_cast hab)
  have hceil : (⌈c*sqrt (V : ℝ)/3⌉₊ : ℝ) < c*sqrt (V : ℝ)/3+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hsqrt := mul_le_mul_of_nonneg_left (sqrtLowerBoundInCentralRange hV ha)
    hK.widthPos.le
  have hwin : (b : ℝ) ≤ (a : ℝ)+c*sqrt (a : ℝ) := by nlinarith
  have hlocal := hK.window a haN a b le_rfl hlt hwin
  have hlower := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlo hΓ) hlen
  have hupper := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hΓ) hlen
  constructor <;> linarith

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.variationAddOfLe
#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.increasingPathVariationBounds
#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.shortCentralVariationBounds
