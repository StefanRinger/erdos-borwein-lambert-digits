import LambertDigits.MultiValue.Model.Exponential.AdaptiveWindows

/-! # Uniform mantissa thresholds for the adaptive independent pivot

The finite-type constants and the finite maximum of the resulting
thresholds are fixed before the output scale varies. No Diophantine
property of a conditioned or selected set is used.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

theorem pivot_finiteType {B : ℕ} {κ c₀ : ℝ}
    (ht : ∀ b ∈ d.independentClasses B, ∀ n : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio (a b) B - (n : ℝ) / q|)
    (hp : ∀ Y, MultiplicativelyIndependent (a (p.classIndex Y)) B) (Y : ℕ) :
    ∀ n : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |p.angle B Y - (n : ℝ) / q| :=
  ht (p.classIndex Y) ((d.mem_independentClasses B _).mpr (hp Y))

/-- all actual cell windows eventually exceed
their finite-type thresholds, with one common scale for all pivot choices.
-/
theorem mantissa_threshold_eventually {B : ℕ} (hB : 2 ≤ B) {κ c₀ : ℝ}
    (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (ht : ∀ b ∈ d.independentClasses B, ∀ n : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio (a b) B - (n : ℝ) / q|)
    (hp : ∀ Y, MultiplicativelyIndependent (a (p.classIndex Y)) B) :
    ∀ᶠ Y in atTop, ∀ (C : ModelData d) (c : C.ActualCell Y (p.selection B κ Y)),
      multiMantissaThreshold (C.pivotValue_one_lt (p.selection B κ Y)) hκ hc₀
        (p.pivot_finiteType ht hp Y) (p.classIndex Y) (p.classWeight_self Y) ≤
      cellWindowLength (p.angle B Y)
        ((p.selection B κ Y).effectiveMean (C.mean Y))
        (MembershipParameters.center d Y (p.classIndex Y)) (p.cellH Y) c.2 := by
  have ha (b : Fin rank) : 1 < (a b : ℝ) := by
    exact_mod_cast (show 1 < a b by have := d.two_le_value b; omega)
  have hself (b : Fin rank) : (log (a b : ℝ) / log (a b : ℝ)) = 1 :=
    div_self (log_pos (ha b)).ne'
  let threshold (b : ↥(d.independentClasses B)) : ℕ :=
    multiMantissaThreshold (ha b) hκ hc₀ (ht b b.property)
      (theta := fun j : Fin rank => log (a j : ℝ) / log (a b : ℝ)) b.val (hself b)
  let T : ℕ := (univ : Finset ↥(d.independentClasses B)).sup threshold
  filter_upwards [p.cellWindowLength_large_eventually hB T] with Y hY
  intro C c
  let b : ↥(d.independentClasses B) :=
    ⟨p.classIndex Y, (d.mem_independentClasses B _).mpr (hp Y)⟩
  have hle : threshold b ≤ T := Finset.le_sup (f := threshold) (mem_univ b)
  have hthreshold : threshold b =
      multiMantissaThreshold (C.pivotValue_one_lt (p.selection B κ Y)) hκ hc₀
        (p.pivot_finiteType ht hp Y) (p.classIndex Y) (p.classWeight_self Y) := rfl
  rw [hthreshold] at hle
  exact hle.trans (hY _ _ _)

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
