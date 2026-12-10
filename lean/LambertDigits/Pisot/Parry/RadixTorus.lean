import LambertDigits.Foundations.Canonical.Pisot_Geometry.ApproximationAssembly
import LambertDigits.Pisot.Geometry.GreedyPrefix

/-!
# Sign and radix shifts of the actual power orbit

The adapters apply to the existing notions `HaarGeneric`,
`torusPowerOrbit`, `normalizedValue`, and `IsBetaNormal`. A shift affects
only finitely many initial times. In particular, the full expansion of
`|t|` and the greedy iteration are not replaced by fractional powers.
-/

noncomputable section

open Filter Finset MeasureTheory
open scoped Topology

namespace LambertDigits.Pisot.Parry

open LambertDigits.Pisot.Geometry

/-- The existing complex boundary estimate gives a reversible Cesàro
shift adapter. -/
theorem tendsto_complex_cesaro_shift_iff (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) (k : ℕ) (L : ℂ) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, a (n + k)) / (N : ℂ)) atTop (𝓝 L) ↔
      Tendsto (fun N : ℕ => (∑ n ∈ range N, a n) / (N : ℂ)) atTop (𝓝 L) := by
  have hd := LambertDigits.Averages.tendsto_cesaro_shift_sub_zero a ha k
  constructor
  · intro h
    have hh := h.sub hd
    simp only [sub_zero] at hh
    apply hh.congr'
    exact Eventually.of_forall fun N => by ring
  · intro h
    have hh := h.add hd
    simp only [add_zero] at hh
    apply hh.congr'
    exact Eventually.of_forall fun N => by ring

/-- Haar genericity is unchanged by removing a finite initial segment. -/
theorem haarGeneric_shift_iff {ι : Type*} [Fintype ι]
    (x : ℕ → UnitAddTorus ι) (k : ℕ) :
    HaarGeneric (fun n => x (n + k)) ↔ HaarGeneric x := by
  rw [haarGeneric_iff_fourier, haarGeneric_iff_fourier]
  have hb (a : ι → ℤ) (n : ℕ) : ‖UnitAddTorus.mFourier a (x n)‖ ≤ 1 := by
    simpa only [UnitAddTorus.mFourier_norm] using
      (UnitAddTorus.mFourier a).norm_coe_le_norm (x n)
  constructor
  · intro h a ha
    exact (tendsto_complex_cesaro_shift_iff
      (fun n => UnitAddTorus.mFourier a (x n)) (hb a) k 0).mp (h a ha)
  · intro h a ha
    exact (tendsto_complex_cesaro_shift_iff
      (fun n => UnitAddTorus.mFourier a (x n)) (hb a) k 0).mpr (h a ha)

theorem mFourier_neg_argument {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (z : UnitAddTorus ι) :
    UnitAddTorus.mFourier a (-z) = UnitAddTorus.mFourier (-a) z := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply,
    fourier_apply, smul_neg, neg_smul]

theorem haarGeneric_neg_of_generic {ι : Type*} [Fintype ι]
    {x : ℕ → UnitAddTorus ι} (hx : HaarGeneric x) :
    HaarGeneric (fun n => -x n) := by
  apply (haarGeneric_iff_fourier _).mpr
  intro a ha
  have hn : -a ≠ 0 := neg_ne_zero.mpr ha
  simpa only [LambertDigits.Averages.jointTorusCesaro, mFourier_neg_argument] using
    haarGeneric_fourier_zero hx (-a) hn

/-- Reflection preserves the literal Haar-genericity predicate in both
directions. -/
theorem haarGeneric_neg_iff {ι : Type*} [Fintype ι]
    (x : ℕ → UnitAddTorus ι) :
    HaarGeneric (fun n => -x n) ↔ HaarGeneric x := by
  constructor
  · intro hx
    simpa only [neg_neg] using haarGeneric_neg_of_generic hx
  · exact haarGeneric_neg_of_generic

theorem haarGeneric_torusPowerOrbit_neg_iff (β t : ℝ) (q : ℕ) :
    HaarGeneric (torusPowerOrbit β (-t) q) ↔ HaarGeneric (torusPowerOrbit β t q) := by
  rw [torusPowerOrbit_neg]
  exact haarGeneric_neg_iff _

theorem haarGeneric_torusPowerOrbit_abs_iff (β t : ℝ) (q : ℕ) :
    HaarGeneric (torusPowerOrbit β |t| q) ↔ HaarGeneric (torusPowerOrbit β t q) := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg (lt_of_not_ge ht), haarGeneric_torusPowerOrbit_neg_iff]

theorem torusPowerOrbit_mul_pow (β t : ℝ) (q M : ℕ) :
    torusPowerOrbit β (β ^ M * t) q =
      fun n => torusPowerOrbit β t q (n + M) := by
  funext n i
  change (((β ^ (n + i.val) * (β ^ M * t) : ℝ) : UnitAddCircle)) =
    (((β ^ (n + M + i.val) * t : ℝ) : UnitAddCircle))
  congr 1
  rw [show n + M + i.val = (n + i.val) + M by omega, pow_add]
  ring

theorem haarGeneric_torusPowerOrbit_mul_pow_iff (β t : ℝ) (q M : ℕ) :
    HaarGeneric (torusPowerOrbit β (β ^ M * t) q) ↔
      HaarGeneric (torusPowerOrbit β t q) := by
  rw [torusPowerOrbit_mul_pow]
  exact haarGeneric_shift_iff _ _

/-- Scaling down by `β^M` inserts precisely `M` times before the original
power orbit. The starting values may be arbitrary real numbers. -/
theorem torusPowerOrbit_div_pow_shift {β : ℝ} (hβ : β ≠ 0)
    (t : ℝ) (q M : ℕ) :
    (fun n => torusPowerOrbit β (t / β ^ M) q (n + M)) =
      torusPowerOrbit β t q := by
  funext n i
  change (((β ^ (n + M + i.val) * (t / β ^ M) : ℝ) : UnitAddCircle)) =
    (((β ^ (n + i.val) * t : ℝ) : UnitAddCircle))
  congr 1
  rw [show n + M + i.val = (n + i.val) + M by omega, pow_add]
  field_simp [hβ]

theorem haarGeneric_torusPowerOrbit_div_pow_iff {β : ℝ} (hβ : β ≠ 0)
    (t : ℝ) (q M : ℕ) :
    HaarGeneric (torusPowerOrbit β (t / β ^ M) q) ↔
      HaarGeneric (torusPowerOrbit β t q) := by
  have hh := haarGeneric_shift_iff (torusPowerOrbit β (t / β ^ M) q) M
  rw [torusPowerOrbit_div_pow_shift hβ] at hh
  exact hh.symm

/-- The torus side uses the same absolute-value and arbitrary radix-power
convention as the project's full greedy expansion. -/
theorem haarGeneric_torusPowerOrbit_abs_div_pow_iff {β : ℝ} (hβ : β ≠ 0)
    (t : ℝ) (q M : ℕ) :
    HaarGeneric (torusPowerOrbit β (|t| / β ^ M) q) ↔
      HaarGeneric (torusPowerOrbit β t q) := by
  rw [haarGeneric_torusPowerOrbit_div_pow_iff hβ,
    haarGeneric_torusPowerOrbit_abs_iff]

theorem haarGeneric_normalizedValue_iff {β : ℝ} (hβ : 1 < β)
    (t : ℝ) (q : ℕ) :
    HaarGeneric (torusPowerOrbit β (normalizedValue β t) q) ↔
      HaarGeneric (torusPowerOrbit β t q) := by
  exact haarGeneric_torusPowerOrbit_abs_div_pow_iff
    (ne_of_gt (lt_trans zero_lt_one hβ)) t q (normalizationExponent β t)

/-- On the half-open unit interval, the existing full-expansion predicate
is exactly genericity of the unshifted actual greedy expansion. -/
theorem isBetaNormal_iff_greedyGeneric_of_mem_Ico {β x : ℝ} (hβ : 1 < β)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    IsBetaNormal β x ↔ GreedyGeneric β x := by
  have hM : |x| < β ^ (0 : ℕ) := by
    simpa only [abs_of_nonneg hx.1, pow_zero] using hx.2
  simpa only [pow_zero, div_one, abs_of_nonneg hx.1, hβ, true_and] using
    isBetaNormal_iff_of_normalizing_power 0 hM

theorem normalizedValue_eq_of_abs_eq (β : ℝ) {s t : ℝ} (hst : |s| = |t|) :
    normalizedValue β s = normalizedValue β t := by
  classical
  let E : ℝ → ℕ := fun u => if h : ∃ M : ℕ, u < β ^ M then Nat.find h else 0
  change |s| / β ^ E |s| = |t| / β ^ E |t|
  rw [hst]

theorem isBetaNormal_neg_iff (β t : ℝ) :
    IsBetaNormal β (-t) ↔ IsBetaNormal β t := by
  unfold IsBetaNormal
  rw [normalizedValue_eq_of_abs_eq β (abs_neg t)]

theorem isBetaNormal_abs_iff (β t : ℝ) :
    IsBetaNormal β |t| ↔ IsBetaNormal β t := by
  unfold IsBetaNormal
  rw [normalizedValue_eq_of_abs_eq β (abs_abs t)]

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.haarGeneric_shift_iff
#print axioms LambertDigits.Pisot.Parry.haarGeneric_neg_iff
#print axioms LambertDigits.Pisot.Parry.haarGeneric_torusPowerOrbit_div_pow_iff
#print axioms LambertDigits.Pisot.Parry.haarGeneric_normalizedValue_iff
#print axioms LambertDigits.Pisot.Parry.isBetaNormal_iff_greedyGeneric_of_mem_Ico
