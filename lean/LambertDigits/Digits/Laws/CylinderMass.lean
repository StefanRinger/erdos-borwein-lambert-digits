import LambertDigits.Digits.Laws.BinaryCylinder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Floor

/-!
# Conditional binary cylinder masses

The exact carry recursion is integrated against a head/tail fixed-point law.
All bounds are internal statements about an explicitly supplied probability law.
-/

open MeasureTheory Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable section

def binaryWordIndicator (R v : ℕ) (x : ℝ) : ℝ :=
  if wordCode 2 R x = v then 1 else 0

def binaryWordMass (η : Measure ℝ) (R v : ℕ) : ℝ :=
  ∫ x, binaryWordIndicator R v x ∂η

def parityMass (ρ : Measure ℕ) (a b : ℕ) : ℝ :=
  ∫ n, (if (n + a) % 2 = b then 1 else 0 : ℝ) ∂ρ

@[fun_prop] theorem measurable_wordCode (R : ℕ) : Measurable (wordCode 2 R) := by
  unfold wordCode
  fun_prop

@[fun_prop] theorem measurable_binaryWordIndicator (R v : ℕ) :
    Measurable (binaryWordIndicator R v) := by
  unfold binaryWordIndicator
  exact Measurable.ite ((measurableSet_singleton v).preimage (measurable_wordCode R))
    measurable_const measurable_const

theorem binaryWordIndicator_nonneg (R v : ℕ) (x : ℝ) :
    0 ≤ binaryWordIndicator R v x := by unfold binaryWordIndicator; split_ifs <;> norm_num

theorem norm_binaryWordIndicator_le (R v : ℕ) (x : ℝ) :
    ‖binaryWordIndicator R v x‖ ≤ 1 := by unfold binaryWordIndicator; split_ifs <;> norm_num

theorem integrable_binaryWordIndicator (η : Measure ℝ) [IsFiniteMeasure η] (R v : ℕ) :
    Integrable (binaryWordIndicator R v) η :=
  (integrable_const (1 : ℝ)).mono' (measurable_binaryWordIndicator R v).aestronglyMeasurable
    (Eventually.of_forall (norm_binaryWordIndicator_le R v))

theorem binaryWordMass_eq_measure (η : Measure ℝ) (R v : ℕ) :
    binaryWordMass η R v = η.real {x | wordCode 2 R x = v} := by
  have hs : MeasurableSet {x | wordCode 2 R x = v} :=
    (measurableSet_singleton v).preimage (measurable_wordCode R)
  simpa only [binaryWordMass, binaryWordIndicator, Set.indicator, Set.mem_setOf_eq,
    Pi.one_apply] using (integral_indicator_one (μ := η) hs)

theorem binaryWordMass_nonneg (η : Measure ℝ) (R v : ℕ) :
    0 ≤ binaryWordMass η R v := integral_nonneg (binaryWordIndicator_nonneg R v)

theorem parityMass_nonneg (ρ : Measure ℕ) (a b : ℕ) :
    0 ≤ parityMass ρ a b := by
  apply integral_nonneg
  intro n
  dsimp
  split_ifs <;> norm_num

theorem integrable_parityIndicator (ρ : Measure ℕ) [IsFiniteMeasure ρ] (a b : ℕ) :
    Integrable (fun n => (if (n + a) % 2 = b then 1 else 0 : ℝ)) ρ := by
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  exact Eventually.of_forall (fun n => by split_ifs <;> norm_num)

theorem parityMass_le_one (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (a b : ℕ) :
    parityMass ρ a b ≤ 1 := by
  have h := integral_mono (integrable_parityIndicator ρ a b) (integrable_const (1 : ℝ))
    (fun n => by split_ifs <;> norm_num)
  simpa [parityMass] using h

theorem binaryWordMass_head_tail (ρ : Measure ℕ) (η : Measure ℝ)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
    (hη : ∀ᵐ x ∂η, 0 ≤ x)
    (hfix : η = (ρ.prod η).map (fun z : ℕ × ℝ => ((z.1 : ℝ) + z.2) / 2))
    (R v : ℕ) :
    binaryWordMass η (R + 1) v =
      ∫ x, (if wordCode 2 R x = v % 2 ^ R then parityMass ρ ⌊x⌋₊ (v / 2 ^ R)
        else 0) ∂η := by
  let f : ℕ × ℝ → ℝ := fun z => binaryWordIndicator (R + 1) v (((z.1 : ℝ) + z.2) / 2)
  have hf : Integrable f (ρ.prod η) := by
    apply (integrable_const (1 : ℝ)).mono'
      ((measurable_binaryWordIndicator _ _).comp (by fun_prop)).aestronglyMeasurable
    exact Eventually.of_forall (fun z => norm_binaryWordIndicator_le _ _ _)
  unfold binaryWordMass
  conv_lhs => rw [hfix]
  rw [integral_map (by fun_prop) (by fun_prop)]
  change (∫ z, f z ∂ρ.prod η) = _
  rw [integral_prod_symm f hf]
  apply integral_congr_ae
  filter_upwards [hη] with x hx
  change (∫ n, binaryWordIndicator (R + 1) v (((n : ℝ) + x) / 2) ∂ρ) = _
  simp_rw [binaryWordIndicator, wordCode_half_nat_add_eq_iff R _ v hx]
  by_cases hw : wordCode 2 R x = v % 2 ^ R
  · simp only [hw, true_and, if_true]
    rfl
  · simp only [hw, false_and, if_false, integral_zero]

theorem binaryWordMass_step_bounds (ρ : Measure ℕ) (η : Measure ℝ)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
    (hη : ∀ᵐ x ∂η, 0 ≤ x)
    (hfix : η = (ρ.prod η).map (fun z : ℕ × ℝ => ((z.1 : ℝ) + z.2) / 2))
    {p q : ℝ} (hpar : ∀ a b : ℕ, b < 2 →
      p ≤ parityMass ρ a b ∧ parityMass ρ a b ≤ q)
    (R v : ℕ) (hv : v < 2 ^ (R + 1)) :
    p * binaryWordMass η R (v % 2 ^ R) ≤ binaryWordMass η (R + 1) v ∧
    binaryWordMass η (R + 1) v ≤ q * binaryWordMass η R (v % 2 ^ R) := by
  have hb : v / 2 ^ R < 2 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ R)).mpr
    simpa [pow_succ, Nat.mul_comm] using hv
  let g : ℝ → ℝ := fun x => if wordCode 2 R x = v % 2 ^ R then
    parityMass ρ ⌊x⌋₊ (v / 2 ^ R) else 0
  have hgm : Measurable g := by
    apply Measurable.ite
      ((measurableSet_singleton (v % 2 ^ R)).preimage (measurable_wordCode R))
    · exact (measurable_from_nat (f := fun a => parityMass ρ a (v / 2 ^ R))).comp
        measurable_id.nat_floor
    · exact measurable_const
  have hg : Integrable g η := by
    apply (integrable_const (1 : ℝ)).mono' hgm.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    dsimp [g]
    split_ifs
    · rw [abs_of_nonneg (parityMass_nonneg _ _ _)]
      exact parityMass_le_one _ _ _
    · norm_num
  rw [binaryWordMass_head_tail ρ η hη hfix R v]
  change p * binaryWordMass η R (v % 2 ^ R) ≤ ∫ x, g x ∂η ∧
    (∫ x, g x ∂η) ≤ q * binaryWordMass η R (v % 2 ^ R)
  constructor
  · rw [binaryWordMass, ← integral_const_mul]
    apply integral_mono ((integrable_binaryWordIndicator η _ _).const_mul p) hg
    intro x
    dsimp [binaryWordIndicator, g]
    split_ifs
    · simpa only [mul_one] using (hpar ⌊x⌋₊ _ hb).1
    · simp only [mul_zero, le_refl]
  · rw [binaryWordMass, ← integral_const_mul]
    apply integral_mono hg ((integrable_binaryWordIndicator η _ _).const_mul q)
    intro x
    dsimp [binaryWordIndicator, g]
    split_ifs
    · simpa only [mul_one] using (hpar ⌊x⌋₊ _ hb).2
    · simp only [mul_zero, le_refl]

theorem wordCode_zero (x : ℝ) : wordCode 2 0 x = 0 := by
  have h := wordCode_lt (by decide : 0 < (2 : ℕ)) 0 x
  norm_num at h
  omega

theorem binaryWordMass_zero (η : Measure ℝ) [IsProbabilityMeasure η] :
    binaryWordMass η 0 0 = 1 := by
  simp [binaryWordMass, binaryWordIndicator, wordCode_zero]

theorem binaryWordMass_bounds (ρ : Measure ℕ) (η : Measure ℝ)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
    (hη : ∀ᵐ x ∂η, 0 ≤ x)
    (hfix : η = (ρ.prod η).map (fun z : ℕ × ℝ => ((z.1 : ℝ) + z.2) / 2))
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpar : ∀ a b : ℕ, b < 2 → p ≤ parityMass ρ a b ∧ parityMass ρ a b ≤ q)
    (R v : ℕ) (hv : v < 2 ^ R) :
    p ^ R ≤ binaryWordMass η R v ∧ binaryWordMass η R v ≤ q ^ R := by
  induction R generalizing v with
  | zero =>
    have hv0 : v = 0 := by norm_num at hv; omega
    simp [hv0, binaryWordMass_zero]
  | succ R ih =>
    have hw := ih (v % 2 ^ R) (Nat.mod_lt _ (by positivity))
    have hs := binaryWordMass_step_bounds ρ η hη hfix hpar R v hv
    constructor
    · calc
        p ^ (R + 1) = p * p ^ R := by rw [pow_succ]; ring
        _ ≤ p * binaryWordMass η R (v % 2 ^ R) := mul_le_mul_of_nonneg_left hw.1 hp
        _ ≤ binaryWordMass η (R + 1) v := hs.1
    · calc
        binaryWordMass η (R + 1) v ≤ q * binaryWordMass η R (v % 2 ^ R) := hs.2
        _ ≤ q * q ^ R := mul_le_mul_of_nonneg_left hw.2 hq
        _ = q ^ (R + 1) := by rw [pow_succ]; ring

theorem measure_singleton_eq_zero_of_binaryWordMass_bound
    (η : Measure ℝ) [IsFiniteMeasure η] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ R v : ℕ, v < 2 ^ R → binaryWordMass η R v ≤ q ^ R) (x : ℝ) :
    η {x} = 0 := by
  have hmass (R : ℕ) : η.real {x} ≤ q ^ R := by
    calc
      η.real {x} ≤ η.real {y | wordCode 2 R y = wordCode 2 R x} := by
        refine measureReal_mono ?_ (measure_ne_top η _)
        intro y hy
        change wordCode 2 R y = wordCode 2 R x
        rw [Set.mem_singleton_iff.mp hy]
      _ = binaryWordMass η R (wordCode 2 R x) := (binaryWordMass_eq_measure _ _ _).symm
      _ ≤ q ^ R := hbound R _ (wordCode_lt (by decide : 0 < (2 : ℕ)) R x)
  have hzero : η.real {x} = 0 := by
    apply le_antisymm
    · exact ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
        (Eventually.of_forall hmass)
    · exact ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right (measure_ne_top η _)

theorem nullSingletonClass_of_binaryWordMass_bound
    (η : Measure ℝ) [IsFiniteMeasure η] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ R v : ℕ, v < 2 ^ R → binaryWordMass η R v ≤ q ^ R) :
    NullSingletonClass η := by
  exact ⟨measure_singleton_eq_zero_of_binaryWordMass_bound η hq0 hq1 hbound⟩

end
end LambertDigits.Digits.Laws
