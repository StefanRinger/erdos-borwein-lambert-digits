import LambertDigits.NumberFields.Binary.Law.ResonanceMarksCapping
import LambertDigits.Certificates.PureExcessCellMean

/-!
# First and quadratic target moments of the actual remainder marks

The target rate is `(t/r) π_φ`. For aggregated phase classes it is generally
not bounded by one, but it is bounded by the fixed constant `t/r`.
The general finite kernel allows exactly such fixed bounds. The first
moment is computed exactly under the original initial weights; the
quadratic moment has a boundary error uniform in the initial phase.
The sum of squares converges to `2 Γ_γ`.
-/

noncomputable section
open Finset Filter LambertDigits.NumberFields.Galois
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Binary.Law
namespace PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

def phaseIndex (_d : PartiallyActiveData c t) (v : ℤ) : ℕ := (v % t).toNat

theorem phaseIndex_cast (v : ℤ) : (d.phaseIndex v : ℤ) = v % t :=
  Int.toNat_of_nonneg (Int.emod_nonneg _
    (by exact_mod_cast (by have ht := d.one_le_t; omega : t ≠ 0)))

theorem phaseIndex_lt (v : ℤ) : d.phaseIndex v < t := by
  have ht : (0 : ℤ) < t := by exact_mod_cast (by have ht := d.one_le_t; omega : 0 < t)
  exact_mod_cast (show (d.phaseIndex v : ℤ) < t by
    rw [d.phaseIndex_cast]; exact Int.emod_lt_of_pos _ ht)

theorem periodicMarkLabel_phase_reduced (r P k n : ℕ) :
    (d.periodicMarkLabel r P k n).2 % t = (d.periodicMarkLabel r P k n).2 := by
  exact Int.emod_emod _ _

theorem periodicMarkLabel_phaseIndex_cast (r P k n : ℕ) :
    (d.phaseIndex (d.periodicMarkLabel r P k n).2 : ℤ) =
      (d.periodicMarkLabel r P k n).2 := by
  rw [d.phaseIndex_cast, d.periodicMarkLabel_phase_reduced]

def unitClass (_d : PartiallyActiveData c t) (r R γ : ℕ) (v : ℤ × ℤ) : Prop :=
  v.1 ≠ 0 ∧ v.1 % ((c ^ r) ^ R : ℕ) = γ

theorem residueMarkPredicate_iff_phaseIndex (r R γ φ P k n : ℕ) :
    d.residueMarkPredicate r R γ φ (d.periodicMarkLabel r P k n) ↔
      d.unitClass r R γ (d.periodicMarkLabel r P k n) ∧
        d.phaseIndex (d.periodicMarkLabel r P k n).2 = φ := by
  have hφ := d.periodicMarkLabel_phaseIndex_cast r P k n
  simp only [residueMarkPredicate, unitClass]
  constructor
  · rintro ⟨hU, hγ, hphase⟩
    refine ⟨⟨hU, hγ⟩, ?_⟩
    exact_mod_cast hφ.trans hphase
  · rintro ⟨⟨hU, hγ⟩, hphase⟩
    exact ⟨hU, hγ, hφ.symm.trans (by exact_mod_cast hphase)⟩

def classRate (r R γ φ P k : ℕ) : ℝ :=
  (t : ℝ) / r * d.cappedClassDensity r R γ φ P k

theorem classRate_bounds (r R γ φ P k : ℕ) :
    0 ≤ d.classRate r R γ φ P k ∧ d.classRate r R γ φ P k ≤ (t : ℝ) / r := by
  constructor
  · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (d.cappedClassDensity_nonneg r R γ φ P k)
  · simpa only [mul_one, classRate] using mul_le_mul_of_nonneg_left
      (d.cappedClassDensity_le_one r R γ φ P k)
      (div_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg r))

def classSourceWeight (r R γ P k n : ℕ) : ℝ :=
  if d.unitClass r R γ (d.periodicMarkLabel r P k n) then
    d.classRate r R γ (d.phaseIndex (d.periodicMarkLabel r P k n).2) P k else 0

theorem classSourceWeight_bounds (r R γ P k n : ℕ) :
    0 ≤ d.classSourceWeight r R γ P k n ∧
      d.classSourceWeight r R γ P k n ≤ (t : ℝ) / r := by
  unfold classSourceWeight
  split_ifs
  · exact d.classRate_bounds r R γ _ P k
  · exact ⟨le_rfl, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

theorem classSourceWeight_eq_sum (r R γ P k n : ℕ) :
    d.classSourceWeight r R γ P k n =
      ∑ φ ∈ Finset.range t,
        (if d.residueMarkPredicate r R γ φ (d.periodicMarkLabel r P k n)
          then 1 else 0) * d.classRate r R γ φ P k := by
  simp_rw [d.residueMarkPredicate_iff_phaseIndex]
  by_cases hU : d.unitClass r R γ (d.periodicMarkLabel r P k n)
  · simp [classSourceWeight, hU, d.phaseIndex_lt]
  · simp [classSourceWeight, hU]

def classSquareMass (r R γ P k : ℕ) : ℝ :=
  (t : ℝ) / r * ∑ φ ∈ Finset.range t, (d.cappedClassDensity r R γ φ P k) ^ 2

/-- First target moment of the actual gcd source marks, separated by phase. -/
def initialClippedClassWeightedMean (Y : ℝ) (r R γ P k a j : ℕ) : ℝ :=
  ∑ φ ∈ Finset.range t,
    d.classRate r R γ φ P k * d.initialClippedClassMean Y r R γ φ a j

/-- Comparison with the capped quadratic target main term. The only
mark error is twice the existing type error. -/
theorem initialClippedClassWeightedMean_error (Y : ℝ) {r P k a : ℕ}
    (ha : 0 < a) (haQ : a ∣ LambertDigits.Arithmetic.Model.PaperParameter.Q Y)
    (hperiod : d.markPeriod r P k ∣ LambertDigits.Arithmetic.Model.PaperParameter.Q Y / a)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P) (R γ j : ℕ) :
    |d.initialClippedClassWeightedMean Y r R γ P k a j -
      d.classSquareMass r R γ P k| ≤
      (2 * LambertDigits.Binary.badTypeError P k) * ∑ φ ∈ Finset.range t, d.classRate r R γ φ P k := by
  let M := LambertDigits.Arithmetic.Model.PaperParameter.Q Y / a
  have hM : 0 < M :=
    Nat.div_pos (Nat.le_of_dvd (LambertDigits.Arithmetic.Model.PaperParameter.Q_pos Y) haQ) ha
  have hqM : LambertDigits.Binary.phasePeriod r t ∣ M :=
    (Nat.dvd_mul_right (LambertDigits.Binary.phasePeriod r t) _).trans hperiod
  have hφ (φ : ℕ) :
      |d.initialClippedClassMean Y r R γ φ a j - d.cappedClassDensity r R γ φ P k| ≤
        2 * LambertDigits.Binary.badTypeError P k := by
    rw [d.initialClippedClassMean_eq_density Y ha haQ hqM]
    calc
      _ ≤ |d.clippedClassDensity M r R γ φ - d.classDensity r R γ φ| +
          |d.classDensity r R γ φ - d.cappedClassDensity r R γ φ P k| :=
        abs_sub_le _ _ _
      _ ≤ LambertDigits.Binary.badTypeError P k + LambertDigits.Binary.badTypeError P k :=
        add_le_add (by rw [abs_sub_comm]; exact d.classDensity_clipped_error hM hperiod hS R γ φ)
          (d.classDensity_capped_error r R γ φ P k hS)
      _ = _ := by ring
  have hmain : d.classSquareMass r R γ P k =
      ∑ φ ∈ Finset.range t, d.classRate r R γ φ P k * d.cappedClassDensity r R γ φ P k := by
    unfold classSquareMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro φ hφ
    unfold classRate
    ring
  rw [initialClippedClassWeightedMean, hmain, ← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    _ ≤ ∑ φ ∈ Finset.range t,
        |d.classRate r R γ φ P k * d.initialClippedClassMean Y r R γ φ a j -
          d.classRate r R γ φ P k * d.cappedClassDensity r R γ φ P k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro φ hmem
      rw [← mul_sub, abs_mul, abs_of_nonneg (d.classRate_bounds r R γ φ P k).1]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left (hφ φ) (d.classRate_bounds r R γ φ P k).1

theorem classRate_sum_le (r R γ P k : ℕ) :
    (∑ φ ∈ Finset.range t, d.classRate r R γ φ P k) ≤ (t : ℝ) * ((t : ℝ) / r) := by
  calc
    _ ≤ ∑ _φ ∈ Finset.range t, (t : ℝ) / r :=
      Finset.sum_le_sum (fun φ hφ => (d.classRate_bounds r R γ φ P k).2)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- First target moment, simultaneously for all admissible q and all sources j. -/
theorem classSourceWeight_mean_eventually (r R γ P k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ q : ℕ, 0 < q → q ≤ LambertDigits.Arithmetic.Model.PaperParameter.D Y → ∀ j : ℕ,
      (∑ s : Fin (LambertDigits.Arithmetic.Model.PaperParameter.Q Y),
        LambertDigits.Arithmetic.Model.PaperParameter.initialWeight Y s *
          d.classSourceWeight r R γ P k (LambertDigits.Arithmetic.Model.coverIndex q s.val + j)) =
          d.classSquareMass r R γ P k := by
  have hall : ∀ᶠ Y : ℝ in atTop, ∀ φ ∈ Finset.range t, ∀ q : ℕ,
      0 < q → q ≤ LambertDigits.Arithmetic.Model.PaperParameter.D Y → ∀ j : ℕ,
        LambertDigits.Binary.FiniteEncoding.initialLabelMean Y q j
          (d.periodicMarkLabel r P k) (d.residueMarkPredicate r R γ φ) =
            d.cappedClassDensity r R γ φ P k := by
    exact (Finset.eventually_all _).mpr
      (fun φ hφ => d.cappedClass_initialMean_eventually_exact r R γ φ P k)
  filter_upwards [hall] with Y hY
  intro q hq hqD j
  simp_rw [d.classSourceWeight_eq_sum, mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  change (∑ φ ∈ Finset.range t,
    LambertDigits.Binary.FiniteEncoding.initialLabelMean Y q j
      (d.periodicMarkLabel r P k) (d.residueMarkPredicate r R γ φ) *
        d.classRate r R γ φ P k) = _
  unfold classSquareMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro φ hφ
  rw [hY φ hφ q hq hqD j]
  unfold classRate
  ring

/-- Target of a physical cell z before the prime-count field is known. -/
def classTarget (r R γ P k n₀ z : ℕ) : ℝ :=
  d.classRate r R γ (d.phaseIndex (-(r : ℤ) * n₀ - z)) P k

theorem classTarget_bounds (r R γ P k n₀ z : ℕ) :
    0 ≤ d.classTarget r R γ P k n₀ z ∧
      d.classTarget r R γ P k n₀ z ≤ (t : ℝ) / r :=
  d.classRate_bounds r R γ _ P k

/-- The landing adapter requires only the actual source phase. -/
theorem classTarget_eq_sourceWeight {r R γ P k n n₀ z : ℕ}
    (hU : d.unitClass r R γ (d.periodicMarkLabel r P k n))
    (hphase : (d.periodicMarkLabel r P k n).2 = (-(r : ℤ) * n₀ - z) % t) :
    d.classTarget r R γ P k n₀ z = d.classSourceWeight r R γ P k n := by
  simp only [classTarget, classSourceWeight, if_pos hU]
  congr 1
  simp only [phaseIndex, hphase, Int.emod_emod]

/-- The landing equation z+t*y+κ=r*j uses E modulo t, including the
arithmetic remainder κ; it does not replace E by the shadow exponent. -/
theorem literalMarkLabel_phase_of_landing {r n₀ j z : ℕ} {y κ : ℤ}
    (hκ : Int.ModEq (t : ℤ) κ (d.exponent (n₀ + j) : ℤ))
    (hland : (z : ℤ) + (t : ℤ) * y + κ = (r : ℤ) * j) :
    (d.literalMarkLabel r (n₀ + j)).2 = (-(r : ℤ) * n₀ - z) % t := by
  have hh : Int.ModEq (t : ℤ) (κ - (r : ℤ) * (n₀ + j : ℕ))
      (-(r : ℤ) * n₀ - z) := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨y, ?_⟩
    push_cast
    nlinarith [hland]
  exact (hκ.symm.sub (Int.ModEq.rfl)).trans hh

theorem classTarget_landing {r R γ P k n₀ j z : ℕ} {y κ : ℤ}
    (hlabel : d.periodicMarkLabel r P k (n₀ + j) = d.literalMarkLabel r (n₀ + j))
    (hU : d.unitMark (n₀ + j) ≠ 0 ∧
      d.unitMark (n₀ + j) % ((c ^ r) ^ R : ℕ) = γ)
    (hκ : Int.ModEq (t : ℤ) κ (d.exponent (n₀ + j) : ℤ))
    (hland : (z : ℤ) + (t : ℤ) * y + κ = (r : ℤ) * j) :
    d.classTarget r R γ P k n₀ z = d.classSourceWeight r R γ P k (n₀ + j) := by
  apply d.classTarget_eq_sourceWeight
  · simpa only [hlabel, unitClass, literalMarkLabel] using hU
  · rw [hlabel]
    exact d.literalMarkLabel_phase_of_landing hκ hland

theorem classTarget_square_eq_sum (r R γ P k n₀ z : ℕ) :
    (d.classTarget r R γ P k n₀ z) ^ 2 =
      ∑ φ ∈ Finset.range t,
        if Int.ModEq (t : ℤ) z (-(r : ℤ) * n₀ - φ) then
          (d.classRate r R γ φ P k) ^ 2 else 0 := by
  have hiff (φ : ℕ) (hφ : φ < t) :
      Int.ModEq (t : ℤ) z (-(r : ℤ) * n₀ - φ) ↔
        d.phaseIndex (-(r : ℤ) * n₀ - z) = φ := by
    have hφZ : (φ : ℤ) < t := by exact_mod_cast hφ
    have hmod : Int.ModEq (t : ℤ) z (-(r : ℤ) * n₀ - φ) ↔
        Int.ModEq (t : ℤ) (-(r : ℤ) * n₀ - z) φ := by
      rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
      have he : (φ : ℤ) - (-(r : ℤ) * n₀ - z) =
          -((-(r : ℤ) * n₀ - φ) - z) := by ring
      rw [he, dvd_neg]
    rw [hmod, Int.ModEq, Int.emod_eq_of_lt (Nat.cast_nonneg _) hφZ]
    rw [← d.phaseIndex_cast]
    norm_cast
  have he : (∑ φ ∈ Finset.range t,
      if Int.ModEq (t : ℤ) z (-(r : ℤ) * n₀ - φ) then
        (d.classRate r R γ φ P k) ^ 2 else 0) =
      ∑ φ ∈ Finset.range t,
        if d.phaseIndex (-(r : ℤ) * n₀ - z) = φ then
          (d.classRate r R γ φ P k) ^ 2 else 0 := by
    apply Finset.sum_congr rfl
    intro φ hφ
    simp only [hiff φ (Finset.mem_range.mp hφ)]
  rw [he]
  simp [classTarget, d.phaseIndex_lt]

/-- Congruence count with an arbitrary fixed rate, without an artificial rate≤1. -/
theorem weighted_congruence_square_error (d : PartiallyActiveData c t)
    {A B : ℕ} (hAB : A ≤ B)
    (ζ : ℤ) (lam : ℝ) :
    |(∑ z ∈ Finset.Ioc A B, if Int.ModEq (t : ℤ) z ζ then lam ^ 2 else 0) -
      ((B : ℝ) - A) / t * lam ^ 2| ≤ (2 * (t : ℝ)) * lam ^ 2 := by
  have hc := LambertDigits.Certificates.congruence_filter_Ioc_error
    (by have ht := d.one_le_t; omega : 0 < t) hAB ζ
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← sub_mul, abs_mul,
    abs_of_nonneg (sq_nonneg lam)]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg lam)

/-- Quadratic target moment on the unchanged physical cell interval. -/
theorem classTarget_square_sum_error {r x₀ ell : ℕ} (hr : 0 < r) (hx : x₀ ≤ ell)
    (R γ P k n₀ : ℕ) :
    |(∑ z ∈ Finset.Ioc (r * x₀) (r * ell), (d.classTarget r R γ P k n₀ z) ^ 2) -
      ((ell : ℝ) - x₀) * d.classSquareMass r R γ P k| ≤
      (2 * (t : ℝ)) * ∑ φ ∈ Finset.range t, (d.classRate r R γ φ P k) ^ 2 := by
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast (by have ht := d.one_le_t; omega : t ≠ 0)
  have hmain : (∑ φ ∈ Finset.range t,
      ((((r * ell : ℕ) : ℝ) - (r * x₀ : ℕ)) / t) *
        (d.classRate r R γ φ P k) ^ 2) =
      ((ell : ℝ) - x₀) * d.classSquareMass r R γ P k := by
    unfold classSquareMass
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro φ hφ
    unfold classRate
    push_cast
    field_simp
    <;> ring
  simp_rw [d.classTarget_square_eq_sum]
  rw [Finset.sum_comm, ← hmain, ← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    _ ≤ ∑ φ ∈ Finset.range t,
        |(∑ z ∈ Finset.Ioc (r * x₀) (r * ell),
          if Int.ModEq (t : ℤ) z (-(r : ℤ) * n₀ - φ) then
            (d.classRate r R γ φ P k) ^ 2 else 0) -
          ((((r * ell : ℕ) : ℝ) - (r * x₀ : ℕ)) / t) *
            (d.classRate r R γ φ P k) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum (fun φ hφ =>
      d.weighted_congruence_square_error (Nat.mul_le_mul_left r hx)
        (-(r : ℤ) * n₀ - φ) (d.classRate r R γ φ P k))

/-- The target moments attain exactly the collision constant of the original data. -/
theorem classSquareMass_tendsto (r R γ : ℕ) :
    Tendsto (fun P => d.classSquareMass r R γ P (2 * P)) atTop
      (𝓝 (2 * d.collisionConstant r R γ)) := by
  have hh := (tendsto_finsetSum (Finset.range t)
    (fun φ hφ => (d.cappedClassDensity_tendsto r R γ φ).pow 2)).const_mul
      ((t : ℝ) / r)
  have hconstant : (t : ℝ) / r * ∑ φ ∈ Finset.range t, (d.classDensity r R γ φ) ^ 2 =
      2 * d.collisionConstant r R γ := by
    unfold collisionConstant
    ring
  simpa only [classSquareMass, hconstant] using hh

/-- Integration of the quadratic moment over arbitrary initial weights.
The phase shift may depend on the initial class and dilation. -/
theorem classTarget_square_weighted_error {S : Type*} [Fintype S]
    (w : S → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1)
    (ds : Finset ℕ) (n₀ : S → ℕ → ℕ) {r x₀ ell : ℕ}
    (hr : 0 < r) (hx : x₀ ≤ ell) (R γ P k : ℕ) :
    |(∑ s, w s * ∑ q ∈ ds, ∑ z ∈ Finset.Ioc (r * x₀) (r * ell),
        (d.classTarget r R γ P k (n₀ s q) z) ^ 2) -
      (ds.card : ℝ) * ((ell : ℝ) - x₀) * d.classSquareMass r R γ P k| ≤
      (ds.card : ℝ) * ((2 * (t : ℝ)) *
        ∑ φ ∈ Finset.range t, (d.classRate r R γ φ P k) ^ 2) := by
  let F : S → ℕ → ℝ := fun s q =>
    ∑ z ∈ Finset.Ioc (r * x₀) (r * ell), (d.classTarget r R γ P k (n₀ s q) z) ^ 2
  let C : ℝ := ((ell : ℝ) - x₀) * d.classSquareMass r R γ P k
  let E : ℝ := (2 * (t : ℝ)) *
    ∑ φ ∈ Finset.range t, (d.classRate r R γ φ P k) ^ 2
  have hp (s : S) (q : ℕ) : |F s q - C| ≤ E :=
    d.classTarget_square_sum_error hr hx R γ P k (n₀ s q)
  have hs (s : S) : |∑ q ∈ ds, (F s q - C)| ≤ (ds.card : ℝ) * E := by
    calc
      _ ≤ ∑ q ∈ ds, |F s q - C| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ ds, E := Finset.sum_le_sum (fun q hq => hp s q)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have heq : (∑ s, w s * ∑ q ∈ ds, F s q) - (ds.card : ℝ) * C =
      ∑ s, w s * ∑ q ∈ ds, (F s q - C) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  change |(∑ s, w s * ∑ q ∈ ds, F s q) - (ds.card : ℝ) * ((ell : ℝ) - x₀) *
    d.classSquareMass r R γ P k| ≤ (ds.card : ℝ) * E
  rw [mul_assoc, heq]
  calc
    _ ≤ ∑ s, |w s * ∑ q ∈ ds, (F s q - C)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s, w s * |∑ q ∈ ds, (F s q - C)| := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [abs_mul, abs_of_nonneg (hw0 s)]
    _ ≤ ∑ s, w s * ((ds.card : ℝ) * E) :=
      Finset.sum_le_sum (fun s hs' => mul_le_mul_of_nonneg_left (hs s) (hw0 s))
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]

/-- The original uniform initial classes satisfy the weight conditions. -/
theorem classTarget_square_initial_error (Y : ℝ) (ds : Finset ℕ)
    {r x₀ ell : ℕ} (hr : 0 < r) (hx : x₀ ≤ ell) (R γ P k : ℕ) :
    |(∑ s : Fin (LambertDigits.Arithmetic.Model.PaperParameter.Q Y),
        LambertDigits.Arithmetic.Model.PaperParameter.initialWeight Y s * ∑ q ∈ ds,
          ∑ z ∈ Finset.Ioc (r * x₀) (r * ell),
            (d.classTarget r R γ P k (LambertDigits.Arithmetic.Model.coverIndex q s.val) z) ^ 2) -
      (ds.card : ℝ) * ((ell : ℝ) - x₀) * d.classSquareMass r R γ P k| ≤
      (ds.card : ℝ) * ((2 * (t : ℝ)) *
        ∑ φ ∈ Finset.range t, (d.classRate r R γ φ P k) ^ 2) :=
  d.classTarget_square_weighted_error (LambertDigits.Arithmetic.Model.PaperParameter.initialWeight Y)
    (LambertDigits.Arithmetic.Model.PaperParameter.initial_weight_nonneg Y)
    (LambertDigits.Arithmetic.Model.PaperParameter.initial_weight_sum Y) ds
    (fun s q => LambertDigits.Arithmetic.Model.coverIndex q s.val) hr hx R γ P k

#print axioms classSourceWeight_mean_eventually
#print axioms classTarget_square_sum_error
#print axioms classSquareMass_tendsto
#print axioms classTarget_square_initial_error

end PartiallyActiveData
end LambertDigits.NumberFields.Binary.Law
