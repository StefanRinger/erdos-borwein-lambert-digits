import LambertDigits.Primes.ShortSums.ContourParameter
import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightLGrowth
import LambertDigits.PrimeInputs.LargeHeightLogarithm
import LambertDigits.PrimeInputs.LargeHeightEulerLog
import LambertDigits.PrimeInputs.LargeHeightBorel
import Mathlib.Analysis.Convex.PathConnected

/-!
# A logarithm branch from an ordinary zero-free box

No zero-free region is postulated or established here. The local hypothesis
`hnonzero` is visible in every transfer theorem statement. The general
logarithm and Borel theorems come from the existing development.
-/

noncomputable section
open Complex Set Metric LambertDigits.PrimeInputs
open scoped Topology

namespace LambertDigits.Primes.ShortSums

def logRegion (X t : ℝ) : Set ℂ :=
  {s | 1 - width X < s.re} ∩
    {s | -t - (4 * LambertDigits.Collision.lambda X + 1) < s.im ∧
      s.im < -t + (4 * LambertDigits.Collision.lambda X + 1)}

def logCenter (X v : ℝ) : ℂ := ⟨1 + width X / 4, v⟩

theorem logRegion_open (X t : ℝ) : IsOpen (logRegion X t) :=
  (isOpen_Ioi.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

theorem logRegion_convex (X t : ℝ) : Convex ℝ (logRegion X t) :=
  ((convex_Ioi _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)

theorem mem_logRegion_iff {X t : ℝ} {s : ℂ} :
    s ∈ logRegion X t ↔ 1 - width X < s.re ∧
      |s.im + t| < 4 * LambertDigits.Collision.lambda X + 1 := by
  simp only [logRegion, mem_inter_iff, mem_ofPred_eq, abs_lt]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;>
    exact ⟨h₁, by linarith, by linarith⟩

theorem logCenter_mem {X t v : ℝ} (hX : 1 < X)
    (hv : |v + t| ≤ 4 * LambertDigits.Collision.lambda X) : logCenter X v ∈ logRegion X t := by
  rw [mem_logRegion_iff]
  have hd := width_pos hX
  change 1 - width X < 1 + width X / 4 ∧ |v + t| < 4 * LambertDigits.Collision.lambda X + 1
  constructor <;> linarith

/-- This theorem is the only use of nonvanishing in this file. -/
theorem exists_logRegion {X t : ℝ} (hX : 10 ≤ X)
    (hl : 2 ≤ LambertDigits.Collision.lambda X)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (htlo : 10 * LambertDigits.Collision.lambda X ≤ |t|) (hthi : |t| ≤ X ^ (2 : ℕ))
    (hnonzero : ∀ s : ℂ, 1 - width X ≤ s.re →
      |s.im + t| ≤ 4 * LambertDigits.Collision.lambda X + 1 → χ.LFunction s ≠ 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (logRegion X t) ∧
      EqOn (Complex.exp ∘ F) χ.LFunction (logRegion X t) ∧
      EqOn F (eulerLog χ) (logRegion X t ∩ {s : ℂ | 1 < s.re}) := by
  have hX1 : 1 < X := by linarith
  have hd := width_pos hX1
  let c := logCenter X (-t)
  have hc : c ∈ logRegion X t := logCenter_mem hX1 (by simp; linarith)
  have hcre : 1 < c.re := by change 1 < 1 + width X / 4; linarith
  letI : ContractibleSpace (logRegion X t) :=
    (logRegion_convex X t).contractibleSpace ⟨c, hc⟩
  have hsimply : IsSimplyConnected (logRegion X t) := by
    change SimplyConnectedSpace (logRegion X t)
    infer_instance
  have hdiff : DifferentiableOn ℂ χ.LFunction (logRegion X t) := by
    intro s hs
    have him := (large_height_im_bounds hX hl htlo hthi
      (mem_logRegion_iff.mp hs).2.le).1
    have hsne : s ≠ 1 := by intro he; simp only [he, Complex.one_im, abs_zero] at him; linarith
    exact (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hsne)).differentiableWithinAt
  obtain ⟨F, hF, hExp, hcenter⟩ := exists_holomorphicLog_normalized
    (logRegion_open X t) hsimply hdiff
    (fun s hs => hnonzero s (mem_logRegion_iff.mp hs).1.le
      (mem_logRegion_iff.mp hs).2.le) hc (exp_eulerLog χ hcre)
  refine ⟨F, hF, hExp, ?_⟩
  apply logBranch_unique
    ((logRegion_convex X t).inter ((convex_Ioi 1).linear_preimage Complex.reLm)).isPreconnected
    (hF.continuousOn.mono inter_subset_left)
    ((eulerLog_differentiableOn χ).continuousOn.mono inter_subset_right) ?_ ⟨hc, hcre⟩ hcenter
  intro s hs
  exact (hExp hs.1).trans (exp_eulerLog χ hs.2).symm

theorem logDisk_subset {X t v : ℝ} (hX : 1 < X) (hL : 1 ≤ Real.log X)
    (hv : |v + t| ≤ 4 * LambertDigits.Collision.lambda X) :
    ball (logCenter X v) (width X / 2) ⊆ logRegion X t := by
  intro s hs
  have hd := width_pos hX
  have hdhalf := width_le_half hL
  have hnorm : ‖s - logCenter X v‖ < width X / 2 := by
    simpa only [mem_ball, dist_eq_norm] using hs
  have hre := (Complex.abs_re_le_norm (s - logCenter X v)).trans_lt hnorm
  have him := (Complex.abs_im_le_norm (s - logCenter X v)).trans_lt hnorm
  change |s.re - (1 + width X / 4)| < width X / 2 at hre
  change |s.im - v| < width X / 2 at him
  rw [mem_logRegion_iff]
  have htriangle : |s.im + t| ≤ |s.im - v| + |v + t| := by
    calc
      |s.im + t| = |(s.im - v) + (v + t)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  constructor
  · have := (abs_lt.mp hre).1
    linarith
  · linarith

/-- On the small disks, the already established polynomial bound suffices. -/
theorem norm_L_disk {X t v : ℝ} (hX : 10 ≤ X)
    (hl : 2 ≤ LambertDigits.Collision.lambda X) (hL : 1 ≤ Real.log X)
    {q : ℕ} [NeZero q] (hqQ : (q : ℝ) ≤ modulusBound X)
    (χ : DirichletCharacter ℂ q)
    (htlo : 10 * LambertDigits.Collision.lambda X ≤ |t|) (hthi : |t| ≤ X ^ (2 : ℕ))
    (hv : |v + t| ≤ 4 * LambertDigits.Collision.lambda X) :
    ∀ s ∈ ball (logCenter X v) (width X / 2),
      ‖χ.LFunction s‖ ≤ Real.exp (5 * Real.log X) := by
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have hqX : (q : ℝ) ≤ X :=
    hqQ.trans ((Real.rpow_le_self_of_one_le hL (by norm_num)).trans (Real.log_le_self hX0.le))
  have hd := width_le_half hL
  intro s hs
  have hnorm : ‖s - logCenter X v‖ < width X / 2 := by
    simpa only [mem_ball, dist_eq_norm] using hs
  have hre := (Complex.abs_re_le_norm (s - logCenter X v)).trans_lt hnorm
  change |s.re - (1 + width X / 4)| < width X / 2 at hre
  have hrelow : (1 / 2 : ℝ) ≤ s.re := by have := (abs_lt.mp hre).1; linarith
  have hrehi : s.re ≤ 2 := by have := (abs_lt.mp hre).2; linarith
  have him := large_height_im_bounds hX hl htlo hthi
    (mem_logRegion_iff.mp (logDisk_subset hX1 hL hv hs)).2.le
  have hsnorm : ‖s‖ ≤ 4 * X ^ (2 : ℕ) := by
    have hh := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at hh
    nlinarith [him.2]
  have h28 : (28 : ℝ) ≤ X ^ (2 : ℕ) := by nlinarith
  calc
    ‖χ.LFunction s‖ ≤ 7 * (q : ℝ) * ‖s‖ := norm_LFunction_le χ hrelow (by linarith [him.1])
    _ ≤ 7 * X * (4 * X ^ (2 : ℕ)) := by gcongr
    _ = 28 * X ^ (3 : ℕ) := by ring
    _ ≤ X ^ (5 : ℕ) := by
      have hh := mul_le_mul_of_nonneg_right h28 (pow_nonneg hX0.le 3)
      nlinarith
    _ = Real.exp (5 * Real.log X) := by
      simpa only [Real.exp_log hX0, Nat.cast_ofNat] using (Real.exp_nat_mul (Real.log X) 5).symm

/-- On the inner contour, the global branch has the same size as in the existing development. -/
theorem norm_log_inner {X t : ℝ} (hX : 10 ≤ X)
    (hl : 2 ≤ LambertDigits.Collision.lambda X) (hL : 1 ≤ Real.log X)
    {q : ℕ} [NeZero q] (hqQ : (q : ℝ) ≤ modulusBound X)
    (χ : DirichletCharacter ℂ q)
    (htlo : 10 * LambertDigits.Collision.lambda X ≤ |t|) (hthi : |t| ≤ X ^ (2 : ℕ))
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (logRegion X t))
    (hExp : EqOn (Complex.exp ∘ F) χ.LFunction (logRegion X t))
    (hRight : EqOn F (eulerLog χ) (logRegion X t ∩ {s : ℂ | 1 < s.re}))
    {s : ℂ} (hsre : 1 - width X / 8 ≤ s.re)
    (hsim : |s.im + t| ≤ 4 * LambertDigits.Collision.lambda X) : ‖F s‖ ≤ 30000 * Real.log X := by
  have hX1 : 1 < X := by linarith
  have hL0 := Real.log_pos hX1
  have hd := width_pos hX1
  have hinv := inv_width_le hL
  have hcenterBound : 1 + 4 / width X ≤ 4001 * Real.log X := by
    have hh := mul_le_mul_of_nonneg_left hinv (show (0 : ℝ) ≤ 4 by norm_num)
    have he : 4 * (1 / width X) = 4 / width X := by ring
    rw [he] at hh
    linarith
  by_cases hsright : s.re ≤ 1 + width X / 4
  · let c := logCenter X s.im
    have hc : c ∈ logRegion X t := logCenter_mem hX1 hsim
    have hcre : 1 < c.re := by change 1 < 1 + width X / 4; linarith
    have hcenter : ‖F c‖ ≤ 1 + 4 / width X := by
      rw [hRight ⟨hc, hcre⟩]
      have hh := norm_eulerLog_le χ hcre
      change ‖eulerLog χ c‖ ≤ 1 + 1 / (1 + width X / 4 - 1) at hh
      convert hh using 1 <;> field_simp [hd.ne'] <;> ring
    have hdiff : s - c = ((s.re - (1 + width X / 4) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [c, logCenter]
    have hdist : ‖s - c‖ ≤ 3 * width X / 8 := by
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    have hsubset := logDisk_subset hX1 hL hsim
    have hh := norm_logBranch_le hd (show 0 < 5 * Real.log X by positivity)
      (hF.mono hsubset) (fun w hw => hExp (hsubset hw))
      (norm_L_disk hX hl hL hqQ χ htlo hthi hsim) hcenter hdist
    linarith
  · have hsone : 1 < s.re := by linarith
    have hsU : s ∈ logRegion X t := by
      apply mem_logRegion_iff.mpr
      constructor <;> linarith
    rw [hRight ⟨hsU, hsone⟩]
    have hh := norm_eulerLog_le χ hsone
    have hi : 1 / (s.re - 1) ≤ 1 / (width X / 4) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have he : 1 / (width X / 4) = 4 / width X := by field_simp
    rw [he] at hi
    linarith

#print axioms exists_logRegion
#print axioms norm_log_inner

end LambertDigits.Primes.ShortSums
