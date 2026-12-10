import LambertDigits.Profiles.Adaptive.LocalClass

/-! # Exact geometry of the central zone in Proposition
-/

noncomputable section
open Real

namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:positive (Proposition F.32), any displacement of at most
R sqrt(V) is covered by ceil(3R/c) genuine integer root-window steps.
-/
theorem rootStepCoverOfDistance {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R)
    (V z : ℕ) (hdist : |(z : ℝ)-(V : ℝ)| ≤ R*sqrt (V : ℝ)) :
    z ≤ V+⌈3*R/c⌉₊*⌈c*sqrt (V : ℝ)/3⌉₊ ∧
    V ≤ z+⌈3*R/c⌉₊*⌈c*sqrt (V : ℝ)/3⌉₊ := by
  let r : ℕ := ⌈3*R/c⌉₊
  let H : ℕ := ⌈c*sqrt (V : ℝ)/3⌉₊
  have hr : 3*R ≤ (r : ℝ)*c := (div_le_iff₀ hc).mp (Nat.le_ceil (3*R/c))
  have hH : c*sqrt (V : ℝ)/3 ≤ (H : ℝ) := Nat.le_ceil _
  have hmulR := mul_le_mul_of_nonneg_right hr (sqrt_nonneg (V : ℝ))
  have hmulH := mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg r)
  have hcover : R*sqrt (V : ℝ) ≤ (r : ℝ)*(H : ℝ) := by nlinarith
  have hd := hdist.trans hcover
  constructor
  · have hh : (z : ℝ) ≤ (V : ℝ)+(r : ℝ)*(H : ℝ) := by linarith [(abs_le.mp hd).2]
    exact_mod_cast hh
  · have hh : (V : ℝ) ≤ (z : ℝ)+(r : ℝ)*(H : ℝ) := by linarith [(abs_le.mp hd).1]
    exact_mod_cast hh

/-- Paper: prop:positive (Proposition F.32), a central Poisson count plus
a remainder at most sqrt(mu) has the displayed deterministic distance budget.
-/
theorem positiveCentralDistanceBudget {lam μ u ν : ℝ} {V z b : ℕ}
    (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (hu : 0 ≤ u)
    (hV : (V : ℝ) ≤ lam) (hV' : lam ≤ (V : ℝ)+1)
    (hμlam : μ ≤ lam) (hdev : |μ-lam| ≤ 20*ν)
    (hz : |(z : ℝ)-μ| ≤ u*sqrt μ) (hb : (b : ℝ) ≤ sqrt μ)
    (hsmall : 20*ν+1 ≤ sqrt lam) :
    |((z+b : ℕ) : ℝ)-(V : ℝ)| ≤ (u+2)*sqrt lam := by
  have hfloor : |lam-(V : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hV)]
    linarith
  have hroot : sqrt μ ≤ sqrt lam := sqrt_le_sqrt hμlam
  have hmid : |μ-(V : ℝ)| ≤ 20*ν+1 :=
    (abs_sub_le μ lam (V : ℝ)).trans (add_le_add hdev hfloor)
  have hz' : |((z+b : ℕ) : ℝ)-μ| ≤ |(z : ℝ)-μ|+(b : ℝ) := by
    have h := abs_add_le ((z : ℝ)-μ) (b : ℝ)
    have hbabs : |(b : ℝ)| = (b : ℝ) := abs_of_nonneg (Nat.cast_nonneg b)
    rw [hbabs] at h
    simpa only [Nat.cast_add,sub_add_eq_add_sub] using h
  have hdist := (abs_sub_le ((z+b : ℕ) : ℝ) μ (V : ℝ)).trans
    (add_le_add hz' hmid)
  have huRoot := mul_le_mul_of_nonneg_left hroot hu
  linarith

/-- Paper: prop:positive (Proposition F.32), replacing sqrt(lambda) by
the square root of the literal floor costs a factor at most two.
-/
theorem sqrtFloorScaleBound {lam : ℝ} {V : ℕ}
    (hV : 1 ≤ V) (hlam : lam ≤ (V : ℝ)+1) :
    sqrt lam ≤ 2*sqrt (V : ℝ) := by
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hVr : (1 : ℝ) ≤ V := by exact_mod_cast hV
  have hs := sq_sqrt (Nat.cast_nonneg V)
  nlinarith

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.rootStepCoverOfDistance
#print axioms LambertDigits.Profiles.Adaptive.positiveCentralDistanceBudget
#print axioms LambertDigits.Profiles.Adaptive.sqrtFloorScaleBound
