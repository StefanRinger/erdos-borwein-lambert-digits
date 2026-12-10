import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightLogL
import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightRates
import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightLGrowth

/-!
# An explicit uniform bound for the canonical logarithm

The polynomial L-function bound `7q‖s‖` is bounded by `X^5` on the small
disks. Together with Borel–Carathéodory and the Euler series, this gives
the fixed bound `30000 log X`.
-/

noncomputable section
open Complex Set Metric

namespace LambertDigits.PrimeInputs

theorem norm_LFunction_disk_le_exp {X t v : ℝ} (hX : 10 ≤ X)
    (hl : 2 ≤ LambertDigits.Collision.lambda X) {q : ℕ} [NeZero q]
    (hqQ : (q : ℝ) ≤ modulusBound X) (χ : DirichletCharacter ℂ q)
    (htlo : 10 * LambertDigits.Collision.lambda X ≤ |t|) (hthi : |t| ≤ X ^ (2 : ℕ))
    (hv : |v + t| ≤ 4 * LambertDigits.Collision.lambda X)
    (hGrowth : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → 1 ≤ |s.im| →
      ‖χ.LFunction s‖ ≤ 7 * (q : ℝ) * ‖s‖) :
    ∀ s ∈ ball (logLCenter X v) (largeHeightWidth X / 2),
      ‖χ.LFunction s‖ ≤ Real.exp (5 * Real.log X) := by
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hlL : LambertDigits.Collision.lambda X ≤ Real.log X := Real.log_le_self hL.le
  have hL1 : 1 ≤ Real.log X := by linarith
  have hqX : (q : ℝ) ≤ X := by
    calc
      _ ≤ (Real.log X) ^ (1 / 125 : ℝ) := hqQ
      _ ≤ Real.log X := Real.rpow_le_self_of_one_le hL1 (by norm_num)
      _ ≤ X := Real.log_le_self hX0.le
  have hδhalf := large_height_width_le_half hX1 (by linarith : 1 ≤ LambertDigits.Collision.lambda X)
  intro s hs
  have hnorm : ‖s - logLCenter X v‖ < largeHeightWidth X / 2 := by
    simpa only [mem_ball, dist_eq_norm] using hs
  have hre := (Complex.abs_re_le_norm (s - logLCenter X v)).trans_lt hnorm
  change |s.re - (1 + largeHeightWidth X / 4)| < largeHeightWidth X / 2 at hre
  have hrelow : (1 / 2 : ℝ) ≤ s.re := by have := (abs_lt.mp hre).1; linarith
  have hrehi : s.re ≤ 2 := by have := (abs_lt.mp hre).2; linarith
  have hreg := logL_disk_subset_region hX1 (by linarith) hv hs
  have him := large_height_im_bounds hX hl htlo hthi (mem_logLRegion_iff.mp hreg).2.le
  have hsnorm : ‖s‖ ≤ 4 * X ^ (2 : ℕ) := by
    have hh := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at hh
    nlinarith [him.2]
  have h28 : (28 : ℝ) ≤ X ^ (2 : ℕ) := by nlinarith
  calc
    ‖χ.LFunction s‖ ≤ 7 * (q : ℝ) * ‖s‖ := hGrowth s hrelow (by linarith [him.1])
    _ ≤ 7 * X * (4 * X ^ (2 : ℕ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hqX (by norm_num)) hsnorm
        (norm_nonneg _) (by positivity)
    _ = 28 * X ^ (3 : ℕ) := by ring
    _ ≤ X ^ (5 : ℕ) := by
      have hh := mul_le_mul_of_nonneg_right h28 (pow_nonneg hX0.le 3)
      nlinarith
    _ = Real.exp (5 * Real.log X) := by
      simpa only [Real.exp_log hX0, Nat.cast_ofNat] using (Real.exp_nat_mul (Real.log X) 5).symm

/-- The continued branch has a fixed absolute logarithmic bound on the
whole narrower half-strip. -/
theorem norm_logL_innerRegion_le {X t : ℝ} (hX : 10 ≤ X)
    (hl : 2 ≤ LambertDigits.Collision.lambda X) {q : ℕ} [NeZero q]
    (hqQ : (q : ℝ) ≤ modulusBound X) (χ : DirichletCharacter ℂ q)
    (htlo : 10 * LambertDigits.Collision.lambda X ≤ |t|) (hthi : |t| ≤ X ^ (2 : ℕ))
    (hGrowth : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → 1 ≤ |s.im| →
      ‖χ.LFunction s‖ ≤ 7 * (q : ℝ) * ‖s‖)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (logLRegion X t))
    (hExp : EqOn (Complex.exp ∘ F) χ.LFunction (logLRegion X t))
    (hRight : EqOn F (eulerLog χ) (logLRegion X t ∩ {s : ℂ | 1 < s.re}))
    {s : ℂ} (hsre : 1 - largeHeightWidth X / 8 ≤ s.re)
    (hsim : |s.im + t| ≤ 4 * LambertDigits.Collision.lambda X) :
    ‖F s‖ ≤ 30000 * Real.log X := by
  have hX1 : 1 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hl0 : 0 < LambertDigits.Collision.lambda X := by linarith
  have hlL : LambertDigits.Collision.lambda X ≤ Real.log X := Real.log_le_self hL.le
  have hL1 : 1 ≤ Real.log X := by linarith
  have hδ := large_height_width_pos hX1 hl0
  have hinv := inv_large_height_width_le hX1 hl0
  have hcenter : 1 + 4 / largeHeightWidth X ≤ 4001 * Real.log X := by
    have hmul := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 4)
    have hmul' : 4 / largeHeightWidth X ≤ 4000 * Real.log X := by
      simpa only [mul_one_div, ← mul_assoc, show (4 : ℝ) * 1000 = 4000 by norm_num] using hmul
    linarith
  by_cases hsright : s.re ≤ 1 + largeHeightWidth X / 4
  · have hdiff : s - logLCenter X s.im =
        ((s.re - (1 + largeHeightWidth X / 4) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [logLCenter]
    have hdist : ‖s - logLCenter X s.im‖ ≤ 3 * largeHeightWidth X / 8 := by
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    have hBound := norm_LFunction_disk_le_exp hX hl hqQ χ htlo hthi hsim hGrowth
    have hh := norm_logL_disk_le hX1 (by linarith) hsim χ hF hExp hRight
      (by positivity : 0 < 5 * Real.log X) hBound hdist
    linarith
  · have hsright' : 1 + largeHeightWidth X / 4 < s.re := lt_of_not_ge hsright
    have hsone : 1 < s.re := by linarith
    have hsU : s ∈ logLRegion X t := by
      apply mem_logLRegion_iff.mpr
      constructor <;> linarith
    rw [hRight ⟨hsU, hsone⟩]
    have hlog := norm_eulerLog_le χ hsone
    have hinvs : 1 / (s.re - 1) ≤ 1 / (largeHeightWidth X / 4) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have heq : 1 / (largeHeightWidth X / 4) = 4 / largeHeightWidth X := by
      field_simp
    rw [heq] at hinvs
    linarith

/-- The canonical global branch together with the fully numerically
normalized bound on the inner region. The growth hypothesis is supplied
by the separate Abel-continuation proof and is not a new literature import. -/
theorem exists_logL_region_with_bound (hKhale : khaleZeroFree)
    {X t : ℝ} (hX : 10 ≤ X) (hl : 2 ≤ LambertDigits.Collision.lambda X)
    (hQ3 : (3 : ℝ) ≤ modulusBound X)
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ modulusBound X)
    (χ : DirichletCharacter ℂ q)
    (htlo : 10 * LambertDigits.Collision.lambda X ≤ |t|) (hthi : |t| ≤ X ^ (2 : ℕ))
    (hGrowth : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → 1 ≤ |s.im| →
      ‖χ.LFunction s‖ ≤ 7 * (q : ℝ) * ‖s‖) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (logLRegion X t) ∧
      EqOn (Complex.exp ∘ F) χ.LFunction (logLRegion X t) ∧
      EqOn F (eulerLog χ) (logLRegion X t ∩ {s : ℂ | 1 < s.re}) ∧
      ∀ s : ℂ, 1 - largeHeightWidth X / 8 ≤ s.re →
        |s.im + t| ≤ 4 * LambertDigits.Collision.lambda X → ‖F s‖ ≤ 30000 * Real.log X := by
  obtain ⟨F, hF, hExp, hRight⟩ := exists_logL_region hKhale hX hl hQ3 hq hqQ χ htlo hthi
  refine ⟨F, hF, hExp, hRight, ?_⟩
  intro s hsre hsim
  exact norm_logL_innerRegion_le hX hl hqQ χ htlo hthi hGrowth hF hExp hRight hsre hsim

/-- The literature-based conclusion of the entire logarithm construction.
The elementary growth bound is now fully discharged. -/
theorem exists_logL_region_with_bound_of_Khale (hKhale : khaleZeroFree)
    {X t : ℝ} (hX : 10 ≤ X) (hl : 2 ≤ LambertDigits.Collision.lambda X)
    (hQ3 : (3 : ℝ) ≤ modulusBound X)
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ modulusBound X)
    (χ : DirichletCharacter ℂ q)
    (htlo : 10 * LambertDigits.Collision.lambda X ≤ |t|) (hthi : |t| ≤ X ^ (2 : ℕ)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (logLRegion X t) ∧
      EqOn (Complex.exp ∘ F) χ.LFunction (logLRegion X t) ∧
      EqOn F (eulerLog χ) (logLRegion X t ∩ {s : ℂ | 1 < s.re}) ∧
      ∀ s : ℂ, 1 - largeHeightWidth X / 8 ≤ s.re →
        |s.im + t| ≤ 4 * LambertDigits.Collision.lambda X → ‖F s‖ ≤ 30000 * Real.log X :=
  exists_logL_region_with_bound hKhale hX hl hQ3 hq hqQ χ htlo hthi
    (fun _ hs hi => norm_LFunction_le χ hs hi)

#print axioms exists_logL_region_with_bound_of_Khale
#print axioms exists_logL_region_with_bound
#print axioms norm_LFunction_disk_le_exp
#print axioms norm_logL_innerRegion_le

end LambertDigits.PrimeInputs
