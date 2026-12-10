import LambertDigits.Probability.InitialCellBalance
import LambertDigits.Probability.InitialArrayTailVoid
import LambertDigits.Probability.InitialArrayTailDistribution

/-!
# Array errors for a newly normalized cell family

The original field size J does not automatically control errors on a thin
selection. Both original errors are explicitly normalized here by the
new cell count j, common to all initial values.
-/
noncomputable section
open scoped BigOperators Classical Topology
open MeasureTheory Filter Asymptotics
namespace LambertDigits.Probability

/-- Pointwise comparison of budgets and square sums transfers separate small errors.
The denominator on both sides is the new cell count j, never silently J.
The comparisons may hold only eventually because finitely many initial
arrays can be inadmissible. -/
theorem initial_array_error_of_comparison
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {J j k : ℕ → ℕ}
    (F : ∀ n, MeasurableReadField (Ω n) (J n) (k n))
    (R : ∀ n, MeasurableReadField (Ω n) (j n) (k n))
    (μ : ∀ n, Measure (Ω n)) (c : ℕ → ℕ)
    (hKle : ∀ᶠ n in atTop, (R n).kMean (μ n) ≤ (F n).kMean (μ n))
    (hS2le : ∀ᶠ n in atTop, (R n).s2Mean (μ n) ≤ (F n).s2Mean (μ n))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / j n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / j n) atTop (𝓝 0)) :
    Tendsto (fun n => (c n : ℝ) * (R n).kMean (μ n) / j n) atTop (𝓝 0) ∧
    Tendsto (fun n => (R n).s2Mean (μ n) / j n) atTop (𝓝 0) := by
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0 : ℝ))) hK
    · exact Eventually.of_forall (fun n =>
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) ((R n).k_mean_nonneg (μ n)))
          (Nat.cast_nonneg _))
    · exact hKle.mono (fun n hn => div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0 : ℝ))) hS2
    · exact Eventually.of_forall (fun n =>
        div_nonneg ((R n).s2_mean_nonneg (μ n)) (Nat.cast_nonneg _))
    · exact hS2le.mono (fun n hn => div_le_div_of_nonneg_right hn (Nat.cast_nonneg _))

section ZellArrays
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {J j k : ℕ → ℕ}
    (F : ∀ n, MeasurableReadField (Ω n) (J n) (k n))
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (T : ∀ n, Ω n → targetList (J n))
    (hcard : ∀ n s, (T n s).card = j n)
    (hT : ∀ n a, MeasurableSet {s | a ∈ T n s})

/-- The actual array of selected, reindexed fields. -/
abbrev measurableCellArray (n : ℕ) : MeasurableReadField (Ω n) (j n) (k n) :=
  (F n).cellRestriction (T n) (hcard n) (hT n)

/-- The original errors, already normalized by j, control the new errors separately. -/
theorem initial_cell_array_error (c : ℕ → ℕ)
    (hKint : ∀ᶠ n in atTop, Integrable (fun s => ((F n).field s).K ()) (μ n))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / j n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / j n) atTop (𝓝 0)) :
    Tendsto (fun n => (c n : ℝ) *
      (measurableCellArray F T hcard hT n).kMean (μ n) / j n) atTop (𝓝 0) ∧
    Tendsto (fun n => (measurableCellArray F T hcard hT n).s2Mean (μ n) / j n)
      atTop (𝓝 0) := by
  apply initial_array_error_of_comparison F (measurableCellArray F T hcard hT) μ c
  · exact hKint.mono (fun n hn =>
      (F n).cell_restriction_k_mean_le (μ n) (T n) (hcard n) (hT n) hn)
  · exact Eventually.of_forall (fun n =>
      (F n).cell_restriction_s2_mean_le (μ n) (T n) (hcard n) (hT n))
  · exact hK
  · exact hS2

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- The required integrability is likewise transferred only eventually. -/
theorem initial_cell_array_tail
    (hTail : ∀ᶠ n in atTop,
      Integrable (fun s => ((F n).field s).K ()) (μ n) ∧ 0 < j n) :
    ∀ᶠ n in atTop,
      Integrable (fun s => ((measurableCellArray F T hcard hT n).field s).K ()) (μ n) ∧
        0 < j n :=
  hTail.mono (fun n hn =>
    ⟨(F n).cell_restriction_k_integrable (μ n) (T n) (hcard n) (hT n) hn.1, hn.2⟩)

/-- The hypothetical geometry transfers with the same deterministic bounds. -/
theorem initial_cell_array_geometry {I c mStar : ℕ → ℕ}
    {m : ∀ n, Ω n → Fin (k n) → ℕ}
    (G : ∀ n s, Geometry ((F n).field s) (I n) (c n) (mStar n) (fun _ => m n s)) :
    ∀ n s, Geometry ((measurableCellArray F T hcard hT n).field s)
      (I n) (c n) (mStar n) (fun _ => m n s) :=
  fun n s => (F n).cell_restriction_geometry (T n) (hcard n) (hT n) (G n) s

variable {I c mStar : ℕ → ℕ} {m : ∀ n, Ω n → Fin (k n) → ℕ}
    (G : ∀ n s, Geometry ((F n).field s) (I n) (c n) (mStar n) (fun _ => m n s))
    (hTail : ∀ᶠ n in atTop,
      Integrable (fun s => ((F n).field s).K ()) (μ n) ∧ 0 < j n)
include G hTail

/-- The first void limit on the selected family: the array limit at fixed B. -/
theorem initial_cell_array_void_fixed_b (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (j n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / j n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / j n) atTop (𝓝 0))
    (hb : limsup (fun n => (measurableCellArray F T hcard hT n).bMean (μ n)) atTop ≤ lam)
    (B : ℝ) (hB : 4 < B) (halpha : 1 / 2 < 1 - lam / Real.log B) :
    Real.exp (-(lam + binaryEntropy (1 - lam / Real.log B)) /
      (1 - lam / Real.log B)) ≤
      liminf (fun n => (measurableCellArray F T hcard hT n).emptyMean (μ n)) atTop := by
  have he := initial_cell_array_error F μ T hcard hT c
    (hTail.mono (fun _ hn => hn.1)) hK hS2
  exact initial_array_void_fixed_b_tail (measurableCellArray F T hcard hT) μ
    (initial_cell_array_geometry F T hcard hT G)
    (initial_cell_array_tail F μ T hcard hT hTail) lam hI he.1 he.2 hb B hB halpha

/-- The second void limit follows afterward; the mean intensity is the selected one. -/
theorem initial_cell_array_void_liminf (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (j n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / j n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / j n) atTop (𝓝 0))
    (hb : limsup (fun n => (measurableCellArray F T hcard hT n).bMean (μ n)) atTop ≤ lam) :
    Real.exp (-lam) ≤
      liminf (fun n => (measurableCellArray F T hcard hT n).emptyMean (μ n)) atTop := by
  have he := initial_cell_array_error F μ T hcard hT c
    (hTail.mono (fun _ hn => hn.1)) hK hS2
  exact initial_array_void_liminf_tail (measurableCellArray F T hcard hT) μ
    (initial_cell_array_geometry F T hcard hT G)
    (initial_cell_array_tail F μ T hcard hT hTail) lam hI he.1 he.2 hb

/-- Literal little-o inputs explicitly refer to the new cell count j. -/
theorem initial_cell_array_void_little_o (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (j n : ℝ)))
    (hK : (fun n => (c n : ℝ) * (F n).kMean (μ n)) =o[atTop] (fun n => (j n : ℝ)))
    (hS2 : (fun n => (F n).s2Mean (μ n)) =o[atTop] (fun n => (j n : ℝ)))
    (hb : limsup (fun n => (measurableCellArray F T hcard hT n).bMean (μ n)) atTop ≤ lam) :
    Real.exp (-lam) ≤
      liminf (fun n => (measurableCellArray F T hcard hT n).emptyMean (μ n)) atTop := by
  have hj := hTail.mono (fun _ hn => hn.2)
  exact initial_cell_array_void_liminf F μ T hcard hT G hTail lam hI
    (initial_array_quotient_zero_of_little_o hj hK)
    (initial_array_quotient_zero_of_little_o hj hS2) hb

/-- The collision lower bound for the actual selected mean intensity. -/
theorem initial_cell_array_mean_collision
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (j n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / j n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / j n) atTop (𝓝 0)) :
    Tendsto (fun n => max 0
      (((measurableCellArray F T hcard hT n).bMean (μ n)) ^ 2 -
        (measurableCellArray F T hcard hT n).p2Mean (μ n) / j n)) atTop (𝓝 0) := by
  have he := initial_cell_array_error F μ T hcard hT c
    (hTail.mono (fun _ hn => hn.1)) hK hS2
  exact initial_array_mean_collision_tail (measurableCellArray F T hcard hT) μ
    (initial_cell_array_geometry F T hcard hT G)
    (initial_cell_array_tail F μ T hcard hT hTail) hI he.1 he.2

end ZellArrays
#print axioms initial_array_error_of_comparison
#print axioms initial_cell_array_error
#print axioms initial_cell_array_tail
#print axioms initial_cell_array_geometry
#print axioms initial_cell_array_void_fixed_b
#print axioms initial_cell_array_void_liminf
#print axioms initial_cell_array_void_little_o
#print axioms initial_cell_array_mean_collision
end LambertDigits.Probability
