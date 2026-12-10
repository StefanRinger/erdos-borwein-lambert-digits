import LambertDigits.Primes.ShortSums.ContourLogL
import LambertDigits.Primes.ShortSums.ContourBudget
import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightClosure

/-!
# Connecting a narrower box to the unchanged large prime block

The box is an ordinary visible hypothesis. This adapter establishes
neither a zero-free region nor a new literature assumption. The existing
Mellin, Gamma, unsmoothing, and prime-power theorems are called unchanged.
-/

noncomputable section
open Complex Set Filter MeasureTheory LambertDigits.PrimeInputs
open scoped Topology

namespace LambertDigits.Primes.ShortSums

theorem contour_shift_bounds {X t : ℝ} (hX : 1 < X)
    (hl : 0 < LambertDigits.Collision.lambda X) {z : ℂ}
    (hz : z ∈ complexRectangle (-(width X / 8)) (1 / Real.log X)
      (4 * LambertDigits.Collision.lambda X)) :
    1 - width X / 8 ≤ (1 - (t : ℂ) * Complex.I + z).re ∧
      |(1 - (t : ℂ) * Complex.I + z).im + t| ≤ 4 * LambertDigits.Collision.lambda X := by
  have hd := width_pos hX
  have hL := Real.log_pos hX
  have hb : 0 < 1 / Real.log X := by positivity
  have hab : -(width X / 8) ≤ 1 / Real.log X := by linarith
  have hT : -(4 * LambertDigits.Collision.lambda X) ≤ 4 * LambertDigits.Collision.lambda X := by linarith
  simp only [complexRectangle, Complex.mem_reProdIm, uIcc_of_le hab,
    uIcc_of_le hT, mem_Icc] at hz
  have hre : (1 - (t : ℂ) * Complex.I + z).re = 1 + z.re := by simp
  have him : (1 - (t : ℂ) * Complex.I + z).im + t = z.im := by simp
  rw [hre, him]
  exact ⟨by linarith [hz.1.1], abs_le.mpr hz.2⟩

/-- The integrands agree on the unchanged right boundary. -/
theorem contour_integral_eq {X t Y₀ Y₁ : ℝ} (hX : 1 < X)
    (hl : 0 < LambertDigits.Collision.lambda X) (hY₀ : 0 < Y₀) (hY₁ : 0 < Y₁)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {F : ℂ → ℂ}
    (hRight : EqOn F (eulerLog χ) (logRegion X t ∩ {s : ℂ | 1 < s.re})) :
    (∫ y : ℝ in -(4 * LambertDigits.Collision.lambda X)..4 * LambertDigits.Collision.lambda X,
      contourKernel (shiftedLog F t) Y₀ Y₁
        (((1 / Real.log X : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y : ℝ in -(4 * LambertDigits.Collision.lambda X)..4 * LambertDigits.Collision.lambda X,
        mellinBlockIntegrand χ t (1 / Real.log X) Y₀ Y₁ y) := by
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le (by linarith : -(4 * LambertDigits.Collision.lambda X) ≤ 4 * LambertDigits.Collision.lambda X)] at hy
  have hyabs := abs_le.mpr hy
  have hL := Real.log_pos hX
  have hb : 0 < 1 / Real.log X := by positivity
  have hd := width_pos hX
  let z : ℂ := (((1 / Real.log X : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  have hzre : z.re = 1 / Real.log X := by simp [z]
  have hz0 : z ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    rw [hzre, Complex.zero_re] at hh
    linarith
  have hsone : 1 < (1 - (t : ℂ) * Complex.I + z).re := by simpa [z] using hb
  have hsU : 1 - (t : ℂ) * Complex.I + z ∈ logRegion X t := by
    rw [mem_logRegion_iff]
    have him : (1 - (t : ℂ) * Complex.I + z).im + t = y := by simp [z]
    rw [him]
    constructor <;> linarith
  change contourKernel (shiftedLog F t) Y₀ Y₁ z = _
  rw [contour_kernel_eq hY₀ hY₁ hz0, shiftedLog, hRight ⟨hsU, hsone⟩]
  unfold mellinBlockIntegrand
  change ((Y₁ : ℂ) ^ z - (Y₀ : ℂ) ^ z) * Complex.Gamma z *
      eulerLog χ (1 - (t : ℂ) * Complex.I + z) =
    ((Y₁ : ℂ) ^ z - (Y₀ : ℂ) ^ z) * Complex.Gamma z *
      eulerLog χ (1 + z - (t : ℂ) * Complex.I)
  congr 2
  ring

/-- Conditional transfer, explicitly not an analytic proof of the box. -/
theorem eventually_finite_mellin_bound_of_box
    (hkasten : ∀ᶠ X : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q], 1 ≤ q → (q : ℝ) ≤ modulusBound X →
        ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
          10 * LambertDigits.Collision.lambda X ≤ |t| → |t| ≤ X ^ (2 : ℕ) →
          ∀ s : ℂ, 1 - width X ≤ s.re →
            |s.im + t| ≤ 4 * LambertDigits.Collision.lambda X + 1 → χ.LFunction s ≠ 0) :
    ∀ᶠ X : ℝ in atTop,
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ modulusBound X →
        ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
          10 * LambertDigits.Collision.lambda X ≤ |t| → |t| ≤ X ^ (2 : ℕ) →
          ‖∫ v : ℝ in -(4 * LambertDigits.Collision.lambda X)..4 * LambertDigits.Collision.lambda X,
            mellinBlockIntegrand χ t (1 / Real.log X) (blockLowerBound X) X v‖ ≤ 2 := by
  obtain ⟨C, hC, hKontur⟩ := exists_contour_integral_majorant
  filter_upwards [eventually_large_height_basis, eventually_budget_le_one C, hkasten]
    with X hbase hbudget hbox
  rcases hbase with ⟨hX, hl, _hQ3, hL1⟩
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have hL := Real.log_pos hX1
  have hl0 : 0 < LambertDigits.Collision.lambda X := by linarith
  have hd := width_pos hX1
  have hdhalf := width_le_half hL1
  have haLo : -(1 / 8 : ℝ) ≤ -(width X / 8) := by linarith
  have ha : -(width X / 8) < 0 := by linarith
  have hb : 0 < 1 / Real.log X := by positivity
  have hbHi : 1 / Real.log X ≤ 1 := (div_le_one hL).mpr hL1
  have hT : 1 ≤ 4 * LambertDigits.Collision.lambda X := by linarith
  have hY₀ : 1 ≤ blockLowerBound X := by
    rw [blockLowerBound, Real.one_le_exp_iff]
    exact Real.rpow_nonneg hL.le _
  have hY₀pos : 0 < blockLowerBound X := Real.exp_pos _
  have hY : blockLowerBound X ≤ X := exp_log_rpow_le_self hX0 hL1 (by norm_num)
  intro q hq hqQ χ t htlo hthi
  letI : NeZero q := ⟨by omega⟩
  obtain ⟨F, hF, hExp, hRight⟩ := exists_logRegion hX hl χ htlo hthi
    (hbox q hq hqQ χ t htlo hthi)
  have hmap : MapsTo (fun z : ℂ => 1 - (t : ℂ) * Complex.I + z)
      (complexRectangle (-(width X / 8)) (1 / Real.log X) (4 * LambertDigits.Collision.lambda X))
      (logRegion X t) := by
    intro z hz
    have hh := contour_shift_bounds (t := t) hX1 hl0 hz
    apply mem_logRegion_iff.mpr
    constructor <;> linarith
  have hG : DifferentiableOn ℂ (shiftedLog F t)
      (complexRectangle (-(width X / 8)) (1 / Real.log X) (4 * LambertDigits.Collision.lambda X)) :=
    hF.comp (by fun_prop) hmap
  have hGbound : ∀ z ∈ complexRectangle (-(width X / 8)) (1 / Real.log X)
      (4 * LambertDigits.Collision.lambda X), ‖shiftedLog F t z‖ ≤ 30000 * Real.log X := by
    intro z hz
    have hh := contour_shift_bounds (t := t) hX1 hl0 hz
    exact norm_log_inner hX hl hL1 hqQ χ htlo hthi hF hExp hRight hh.1 hh.2
  have hfinite := hKontur (-(width X / 8)) (1 / Real.log X)
    (4 * LambertDigits.Collision.lambda X) (30000 * Real.log X) (blockLowerBound X) X
    (shiftedLog F t) haLo ha hb hbHi hT (by positivity) hY₀ hY hG hGbound
  rw [contour_integral_eq hX1 hl0 hY₀pos hX0 χ hRight] at hfinite
  exact hfinite.trans ((contour_majorant_le hC hX hl hL1).trans
    (hbudget.trans (by norm_num)))

/-- The target contract remains literally unchanged. The box remains visibly open. -/
theorem prime_block_large_height_of_box
    (hkasten : ∀ᶠ X : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q], 1 ≤ q → (q : ℝ) ≤ modulusBound X →
        ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
          10 * LambertDigits.Collision.lambda X ≤ |t| → |t| ≤ X ^ (2 : ℕ) →
          ∀ s : ℂ, 1 - width X ≤ s.re →
            |s.im + t| ≤ 4 * LambertDigits.Collision.lambda X + 1 → χ.LFunction s ≠ 0) :
    LambertDigits.PrimeInputs.primeBlockLargeHeight :=
  prime_block_large_height_of_finite_mellin_bound
    ⟨2, by norm_num, eventually_finite_mellin_bound_of_box hkasten⟩

#print axioms contour_integral_eq
#print axioms eventually_finite_mellin_bound_of_box
#print axioms prime_block_large_height_of_box

end LambertDigits.Primes.ShortSums
