import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightRectangle
import LambertDigits.PrimeInputs.LargeHeightLogarithm
import LambertDigits.PrimeInputs.LargeHeightEulerLog
import LambertDigits.PrimeInputs.LargeHeightBorel
import Mathlib.Analysis.Convex.PathConnected

/-!
# A single canonically normalized branch of log L on a connected domain

The branch is constructed on the entire open half-strip and agrees with
the Euler-product series on its right-hand part. Thus local Borel bounds
are compatible with one global function for the subsequent contour shift.
-/

noncomputable section
open Complex Set Metric

namespace LambertDigits.PrimeInputs

def logLRegion (X t : ℝ) : Set ℂ :=
  {s | 1 - largeHeightWidth X < s.re} ∩
    {s | -t - (4 * LambertDigits.Collision.lambda X + 1) < s.im ∧
      s.im < -t + (4 * LambertDigits.Collision.lambda X + 1)}

def logLCenter (X v : ℝ) : ℂ := ⟨1 + largeHeightWidth X / 4, v⟩

theorem logLRegion_open (X t : ℝ) : IsOpen (logLRegion X t) :=
  (isOpen_Ioi.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

theorem logLRegion_convex (X t : ℝ) : Convex ℝ (logLRegion X t) :=
  ((convex_Ioi _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)

theorem mem_logLRegion_iff {X t : ℝ} {s : ℂ} :
    s ∈ logLRegion X t ↔ 1 - largeHeightWidth X < s.re ∧
      |s.im + t| < 4 * LambertDigits.Collision.lambda X + 1 := by
  simp only [logLRegion, mem_inter_iff, mem_ofPred_eq, abs_lt]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, by linarith, by linarith⟩

theorem logLCenter_mem_region {X t v : ℝ} (hX : 1 < X)
    (hl : 0 < LambertDigits.Collision.lambda X) (hv : |v + t| ≤ 4 * LambertDigits.Collision.lambda X) :
    logLCenter X v ∈ logLRegion X t := by
  rw [mem_logLRegion_iff]
  have hδ := large_height_width_pos hX hl
  change 1 - largeHeightWidth X < 1 + largeHeightWidth X / 4 ∧
    |v + t| < 4 * LambertDigits.Collision.lambda X + 1
  constructor <;> linarith

theorem logLRegion_differentiable {X t : ℝ} (hX : 10 ≤ X)
    (hl : 2 ≤ LambertDigits.Collision.lambda X)
    (htlo : 10 * LambertDigits.Collision.lambda X ≤ |t|) (hthi : |t| ≤ X ^ (2 : ℕ))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    DifferentiableOn ℂ χ.LFunction (logLRegion X t) := by
  intro s hs
  have hsim := (mem_logLRegion_iff.mp hs).2.le
  have hv := (large_height_im_bounds hX hl htlo hthi hsim).1
  have hsne : s ≠ 1 := by
    intro h
    simp only [h, Complex.one_im, abs_zero] at hv
    linarith
  exact (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hsne)).differentiableWithinAt

theorem logLRegion_nonzero (hKhale : khaleZeroFree)
    {X t : ℝ} (hX : 10 ≤ X) (hl : 2 ≤ LambertDigits.Collision.lambda X)
    (hQ3 : (3 : ℝ) ≤ modulusBound X)
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ modulusBound X)
    (χ : DirichletCharacter ℂ q)
    (htlo : 10 * LambertDigits.Collision.lambda X ≤ |t|) (hthi : |t| ≤ X ^ (2 : ℕ)) :
    ∀ s ∈ logLRegion X t, χ.LFunction s ≠ 0 := by
  intro s hs
  have hh := mem_logLRegion_iff.mp hs
  exact khale_rectangle hKhale hX hl hQ3 hq hqQ χ htlo hthi hh.1.le hh.2.le

/-- The Euler-product logarithm continued from the right exists on the
entire half-strip needed for the contour. -/
theorem exists_logL_region (hKhale : khaleZeroFree)
    {X t : ℝ} (hX : 10 ≤ X) (hl : 2 ≤ LambertDigits.Collision.lambda X)
    (hQ3 : (3 : ℝ) ≤ modulusBound X)
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ modulusBound X)
    (χ : DirichletCharacter ℂ q)
    (htlo : 10 * LambertDigits.Collision.lambda X ≤ |t|) (hthi : |t| ≤ X ^ (2 : ℕ)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (logLRegion X t) ∧
      EqOn (Complex.exp ∘ F) χ.LFunction (logLRegion X t) ∧
      EqOn F (eulerLog χ) (logLRegion X t ∩ {s : ℂ | 1 < s.re}) := by
  have hX1 : 1 < X := by linarith
  have hl0 : 0 < LambertDigits.Collision.lambda X := by linarith
  have hδ := large_height_width_pos hX1 hl0
  let c := logLCenter X (-t)
  have hc : c ∈ logLRegion X t :=
    logLCenter_mem_region hX1 hl0 (by simp; positivity)
  have hcre : 1 < c.re := by change 1 < 1 + largeHeightWidth X / 4; linarith
  letI : ContractibleSpace (logLRegion X t) :=
    (logLRegion_convex X t).contractibleSpace ⟨c, hc⟩
  have hsimply : IsSimplyConnected (logLRegion X t) := by
    change SimplyConnectedSpace (logLRegion X t)
    infer_instance
  obtain ⟨F, hF, hExp, hcenter⟩ := exists_holomorphicLog_normalized
    (logLRegion_open X t) hsimply (logLRegion_differentiable hX hl htlo hthi χ)
    (logLRegion_nonzero hKhale hX hl hQ3 hq hqQ χ htlo hthi) hc (exp_eulerLog χ hcre)
  refine ⟨F, hF, hExp, ?_⟩
  have hcRight : c ∈ logLRegion X t ∩ {s : ℂ | 1 < s.re} := ⟨hc, hcre⟩
  apply logBranch_unique
    ((logLRegion_convex X t).inter ((convex_Ioi 1).linear_preimage Complex.reLm)).isPreconnected
    (hF.continuousOn.mono inter_subset_left)
    ((eulerLog_differentiableOn χ).continuousOn.mono inter_subset_right) ?_ hcRight hcenter
  intro s hs
  exact (hExp hs.1).trans (exp_eulerLog χ hs.2).symm

/-- Every disk used in the paper lies entirely within the common domain
of the canonical branch. -/
theorem logL_disk_subset_region {X t v : ℝ} (hX : 1 < X)
    (hl : 1 ≤ LambertDigits.Collision.lambda X) (hv : |v + t| ≤ 4 * LambertDigits.Collision.lambda X) :
    ball (logLCenter X v) (largeHeightWidth X / 2) ⊆ logLRegion X t := by
  intro s hs
  have hδ := large_height_width_pos hX (lt_of_lt_of_le zero_lt_one hl)
  have hδhalf := large_height_width_le_half hX hl
  have hnorm : ‖s - logLCenter X v‖ < largeHeightWidth X / 2 := by
    simpa only [mem_ball, dist_eq_norm] using hs
  have hre := (Complex.abs_re_le_norm (s - logLCenter X v)).trans_lt hnorm
  have him := (Complex.abs_im_le_norm (s - logLCenter X v)).trans_lt hnorm
  change |s.re - (1 + largeHeightWidth X / 4)| < largeHeightWidth X / 2 at hre
  change |s.im - v| < largeHeightWidth X / 2 at him
  rw [mem_logLRegion_iff]
  constructor
  · have := (abs_lt.mp hre).1
    linarith
  · have htriangle : |s.im + t| ≤ |s.im - v| + |v + t| := by
      calc
        |s.im + t| = |(s.im - v) + (v + t)| := by congr 1; ring
        _ ≤ |s.im - v| + |v + t| := abs_add_le _ _
    linarith

/-- Borel–Carathéodory for the global branch. The only quantity not yet
evaluated here is the ordinary upper norm bound for L. -/
theorem norm_logL_disk_le {X t v M : ℝ} (hX : 1 < X)
    (hl : 1 ≤ LambertDigits.Collision.lambda X) (hv : |v + t| ≤ 4 * LambertDigits.Collision.lambda X)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (logLRegion X t))
    (hExp : EqOn (Complex.exp ∘ F) χ.LFunction (logLRegion X t))
    (hRight : EqOn F (eulerLog χ) (logLRegion X t ∩ {s : ℂ | 1 < s.re}))
    (hM : 0 < M)
    (hBound : ∀ s ∈ ball (logLCenter X v) (largeHeightWidth X / 2),
      ‖χ.LFunction s‖ ≤ Real.exp M)
    {s : ℂ} (hs : ‖s - logLCenter X v‖ ≤ 3 * largeHeightWidth X / 8) :
    ‖F s‖ ≤ 6 * M + 7 * (1 + 4 / largeHeightWidth X) := by
  have hl0 := lt_of_lt_of_le zero_lt_one hl
  have hδ := large_height_width_pos hX hl0
  have hsubset := logL_disk_subset_region hX hl hv
  have hc := logLCenter_mem_region hX hl0 hv
  have hcre : 1 < (logLCenter X v).re := by
    change 1 < 1 + largeHeightWidth X / 4
    linarith
  have hcenter : ‖F (logLCenter X v)‖ ≤ 1 + 4 / largeHeightWidth X := by
    rw [hRight ⟨hc, hcre⟩]
    have hh := norm_eulerLog_le χ hcre
    change ‖eulerLog χ (logLCenter X v)‖ ≤
      1 + 1 / (1 + largeHeightWidth X / 4 - 1) at hh
    convert hh using 1 <;> field_simp [hδ.ne'] <;> ring
  exact norm_logBranch_le hδ hM (hF.mono hsubset)
    (fun w hw => hExp (hsubset hw)) hBound hcenter hs

#print axioms exists_logL_region
#print axioms norm_logL_disk_le

end LambertDigits.PrimeInputs
