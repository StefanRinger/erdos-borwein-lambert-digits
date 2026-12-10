import LambertDigits.Applications.Classical.CircleDistance
import LambertDigits.Certificates.Constants.NumericsTail
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product coupling of the binary series

This file develops the independent decomposition into prefix and remainder
directly on the existing product probability space. It introduces no
mixing assumption.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Applications.Classical

/-- The limit of the mixed distance test in the real circle model. -/
def realPairIntegral (μ : Measure ℝ) : ℝ :=
  ∫ x, ∫ y, LambertDigits.Averages.circDist y x ∂μ ∂μ

/-- The realization of the product model shifted by `s` columns. -/
def binaryShift (s : ℕ) (ω : LambertDigits.Digits.Laws.BinarySample) : LambertDigits.Digits.Laws.BinarySample :=
  fun j => ω (s + j)

@[fun_prop] theorem continuous_circDist_pair :
    Continuous (fun p : ℝ × ℝ => LambertDigits.Averages.circDist p.1 p.2) := by
  simp_rw [← dist_coe_eq_circDist]
  exact ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).dist
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd)

@[fun_prop] theorem measurable_circDist_pair :
    Measurable (fun p : ℝ × ℝ => LambertDigits.Averages.circDist p.1 p.2) :=
  continuous_circDist_pair.measurable

theorem integrable_circDist {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun ω => LambertDigits.Averages.circDist (f ω) (g ω)) μ := by
  apply (integrable_const (1 / 2 : ℝ)).mono'
    (measurable_circDist_pair.comp (hf.prodMk hg)).aestronglyMeasurable
  exact Eventually.of_forall (fun ω => by
    change ‖LambertDigits.Averages.circDist (f ω) (g ω)‖ ≤ 1 / 2
    rw [Real.norm_of_nonneg (LambertDigits.Averages.circDist_nonneg _ _)]
    exact LambertDigits.Averages.circDist_le_half _ _)

theorem circDist_fract (x y : ℝ) :
    LambertDigits.Averages.circDist (Int.fract x) (Int.fract y) =
      LambertDigits.Averages.circDist x y := by
  simp only [← dist_coe_eq_circDist, AddCircle.coe_fract]

theorem circDist_nat_mul_fract (n : ℕ) (x y : ℝ) :
    LambertDigits.Averages.circDist ((n : ℝ) * Int.fract x) (Int.fract y) =
      LambertDigits.Averages.circDist ((n : ℝ) * x) y := by
  simp only [← dist_coe_eq_circDist, ← nsmul_eq_mul, AddCircle.coe_nsmul,
    AddCircle.coe_fract]

theorem circDist_diff_right_le (x y z : ℝ) :
    |LambertDigits.Averages.circDist x y - LambertDigits.Averages.circDist x z| ≤ |y - z| := by
  calc
    _ ≤ dist (y : UnitAddCircle) (z : UnitAddCircle) := by
      simpa only [dist_coe_eq_circDist, Real.dist_eq] using
        dist_dist_dist_le_right (x : UnitAddCircle) (y : UnitAddCircle) (z : UnitAddCircle)
    _ = LambertDigits.Averages.circDist y z := dist_coe_eq_circDist _ _
    _ ≤ |y - z| := by
      simpa using LambertDigits.Averages.circDist_le_abs_sub_int y z 0

@[fun_prop] theorem measurable_binaryShift (s : ℕ) : Measurable (binaryShift s) := by
  unfold binaryShift
  fun_prop

theorem columnProduct_map_binaryShift (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (s : ℕ) :
    (LambertDigits.Digits.Laws.columnProduct ρ).map (binaryShift s) = LambertDigits.Digits.Laws.columnProduct ρ := by
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ρ)
    (fun a b h => Nat.add_left_cancel h)

theorem binaryShift_series_law (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (s : ℕ) :
    (LambertDigits.Digits.Laws.columnProduct ρ).map
        (fun ω => LambertDigits.Digits.Laws.binaryRandomSeries (binaryShift s ω)) =
      LambertDigits.Digits.Laws.binaryRawLaw ρ := by
  change (LambertDigits.Digits.Laws.columnProduct ρ).map
    (LambertDigits.Digits.Laws.binaryRandomSeries ∘ binaryShift s) = _
  rw [← Measure.map_map LambertDigits.Digits.Laws.measurable_binaryRandomSeries
    (measurable_binaryShift s), columnProduct_map_binaryShift]
  rfl

theorem binaryPrefix_shift_independent (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (s : ℕ) :
    IndepFun (LambertDigits.Certificates.Constants.binaryPrefix s) (binaryShift s) (LambertDigits.Digits.Laws.columnProduct ρ) := by
  have hi : iIndepFun (fun j (ω : LambertDigits.Digits.Laws.BinarySample) => ω j)
      (LambertDigits.Digits.Laws.columnProduct ρ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ (n : ℕ) => n) (by fun_prop)
  apply IndepFun.indepFun_process (LambertDigits.Certificates.Constants.measurable_binaryPrefix s)
    (fun _ => by unfold binaryShift; fun_prop)
  intro I
  let T : Finset ℕ := I.image (fun j => s + j)
  have hdis : Disjoint (Finset.range s) T := by
    apply Finset.disjoint_left.mpr
    intro j hj hjT
    obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hjT
    have hj' := Finset.mem_range.mp hj
    omega
  have hind := hi.indepFun_finset (Finset.range s) T hdis (fun _ => by fun_prop)
  let g : ((i : Finset.range s) → ℕ) → ℝ :=
    fun v => ∑ i : Finset.range s, (v i : ℝ) / (2 : ℝ) ^ (i.val + 1)
  let q : ((i : T) → ℕ) → ((i : I) → ℕ) := fun v i =>
    v ⟨s + i.val, Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
  have hh := hind.comp (φ := g) (ψ := q) (by unfold g; fun_prop) (by unfold q; fun_prop)
  convert hh using 1
  · funext ω
    simp only [g, Function.comp_def, LambertDigits.Certificates.Constants.binaryPrefix, LambertDigits.Digits.Laws.binaryTerm]
    exact (Finset.sum_attach _ _).symm
  · rfl

theorem binaryShift_series_prefix_independent (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (s : ℕ) :
    IndepFun (fun ω => LambertDigits.Digits.Laws.binaryRandomSeries (binaryShift s ω))
      (LambertDigits.Certificates.Constants.binaryPrefix s) (LambertDigits.Digits.Laws.columnProduct ρ) :=
  (binaryPrefix_shift_independent ρ s).symm.comp
    LambertDigits.Digits.Laws.measurable_binaryRandomSeries measurable_id

theorem binaryRandomTail_eq_shift_div (s : ℕ) (ω : LambertDigits.Digits.Laws.BinarySample) :
    LambertDigits.Digits.Laws.binaryRandomTail s ω =
      LambertDigits.Digits.Laws.binaryRandomSeries (binaryShift s ω) / (2 : ℝ)^s := by
  unfold LambertDigits.Digits.Laws.binaryRandomTail LambertDigits.Digits.Laws.binaryRandomSeries
  rw [← tsum_div_const]
  apply tsum_congr
  intro j
  simp only [LambertDigits.Digits.Laws.binaryTerm, binaryShift, div_div, ← pow_add]
  congr 2
  omega

theorem binaryPrefix_scaled_integer (s : ℕ) (ω : LambertDigits.Digits.Laws.BinarySample) :
    ∃ z : ℤ, (2 : ℝ)^s * LambertDigits.Certificates.Constants.binaryPrefix s ω = z := by
  induction s with
  | zero => exact ⟨0, by simp [LambertDigits.Certificates.Constants.binaryPrefix]⟩
  | succ s ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨2 * z + (ω s : ℤ), ?_⟩
    have hp : (2 : ℝ)^s ≠ 0 := by positivity
    have hsum : LambertDigits.Certificates.Constants.binaryPrefix (s + 1) ω =
        LambertDigits.Certificates.Constants.binaryPrefix s ω + LambertDigits.Digits.Laws.binaryTerm s ω := by
      simp [LambertDigits.Certificates.Constants.binaryPrefix, Finset.sum_range_succ]
    rw [hsum]
    calc
      _ = 2 * ((2 : ℝ)^s * LambertDigits.Certificates.Constants.binaryPrefix s ω) + (ω s : ℝ) := by
        simp only [LambertDigits.Digits.Laws.binaryTerm, pow_succ]
        field_simp
      _ = _ := by rw [hz]; push_cast; ring

theorem coe_int_unitAddCircle (z : ℤ) : ((z : ℝ) : UnitAddCircle) = 0 := by
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  exact ⟨z, by simp⟩

theorem binarySeries_scaled_circle (s : ℕ) (ω : LambertDigits.Digits.Laws.BinarySample)
    (hs : Summable (fun j => LambertDigits.Digits.Laws.binaryTerm j ω)) :
    (((2 : ℝ)^s * LambertDigits.Digits.Laws.binaryRandomSeries ω : ℝ) : UnitAddCircle) =
      (LambertDigits.Digits.Laws.binaryRandomSeries (binaryShift s ω) : UnitAddCircle) := by
  rw [LambertDigits.Certificates.Constants.binaryRandomSeries_eq_prefix_add_tail s ω hs, mul_add,
    AddCircle.coe_add]
  obtain ⟨z, hz⟩ := binaryPrefix_scaled_integer s ω
  rw [hz, coe_int_unitAddCircle, zero_add, binaryRandomTail_eq_shift_div]
  congr 1
  field_simp

end LambertDigits.Applications.Classical
