import LambertDigits.Resonance.ZeroBlocks.Definitions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real and integer dyadic scales

The real-scale interval is exactly `X < n ≤ 2X`. No asymptotic sampling
convention is silently substituted in the endpoint.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace LambertDigits.Resonance.ZeroBlocks

/-- The paper's frequency at a real scale `X`. -/
def realDyadicFrequency (P : ℕ → Prop) (X : ℝ) : ℝ := by
  classical
  exact (((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter P).card : ℝ) / X

/-- Lower frequency over all real scales. -/
def realLowerFrequency (P : ℕ → Prop) : ℝ :=
  Filter.liminf (realDyadicFrequency P) atTop

/-- On positive scales, the floor endpoints describe precisely the real interval. -/
theorem mem_realDyadic_interval {X : ℝ} (hX : 0 ≤ X) (n : ℕ) :
    n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊ ↔ X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := by
  rw [mem_Ioc, Nat.floor_lt hX, Nat.le_floor_iff (by linarith : 0 ≤ 2 * X)]

/-- At an integer scale this is the original exact frequency. -/
theorem realDyadicFrequency_natCast (P : ℕ → Prop) (N : ℕ) :
    realDyadicFrequency P (N : ℝ) = dyadicFrequency P N := by
  unfold realDyadicFrequency dyadicFrequency
  rw [Nat.floor_natCast, show (2 : ℝ) * (N : ℝ) = ((2 * N : ℕ) : ℝ) by norm_num,
    Nat.floor_natCast]

theorem realDyadicFrequency_nonneg (P : ℕ → Prop) {X : ℝ} (hX : 0 ≤ X) :
    0 ≤ realDyadicFrequency P X := by
  unfold realDyadicFrequency
  positivity

theorem realDyadicFrequency_le_two (P : ℕ → Prop) {X : ℝ} (hX : 1 ≤ X) :
    realDyadicFrequency P X ≤ 2 := by
  classical
  have hXpos : 0 < X := by linarith
  apply (div_le_iff₀ hXpos).2
  calc
    (((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter P).card : ℝ) ≤
        ((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) := by exact_mod_cast card_filter_le _ _
    _ ≤ (⌊2 * X⌋₊ : ℝ) := by
      exact_mod_cast (show (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card ≤ ⌊2 * X⌋₊ by
        simp only [Nat.card_Ioc]; exact Nat.sub_le _ _)
    _ ≤ 2 * X := Nat.floor_le (by linarith)

/-- Rounding the left endpoint costs at most `1/X` in the useful direction. -/
theorem dyadicFrequency_floor_sub_inv_le_real (P : ℕ → Prop) {X : ℝ}
    (hX : 1 ≤ X) :
    dyadicFrequency P ⌊X⌋₊ - X⁻¹ ≤ realDyadicFrequency P X := by
  classical
  let m := ⌊X⌋₊
  let C := ((Ioc m (2 * m)).filter P).card
  have hXpos : 0 < X := by linarith
  have hm : 1 ≤ m := (Nat.le_floor_iff hXpos.le).2 (by simpa using hX)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hfloor : (m : ℝ) ≤ X := Nat.floor_le hXpos.le
  have hgap : X < (m : ℝ) + 1 := Nat.lt_floor_add_one X
  have h2m : 2 * m ≤ ⌊2 * X⌋₊ := by
    apply (Nat.le_floor_iff (by linarith : 0 ≤ 2 * X)).2
    push_cast
    linarith
  have hsub : (Ioc m (2 * m)).filter P ⊆ (Ioc m ⌊2 * X⌋₊).filter P := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hi, hp⟩
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,
      (mem_Ioc.mp hi).2.trans h2m⟩, hp⟩
  have hC : (C : ℝ) ≤ m := by
    have hh : C ≤ m := by
      calc
        C ≤ (Ioc m (2 * m)).card := card_filter_le _ _
        _ = m := by simp; omega
    exact_mod_cast hh
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hround : (C : ℝ) / m - X⁻¹ ≤ (C : ℝ) / X := by
    have hg : (C : ℝ) * (X - m) ≤ (m : ℝ) := by nlinarith
    have hid : (C : ℝ) / m - X⁻¹ =
        ((C : ℝ) * X - m) / ((m : ℝ) * X) := by
      field_simp
    rw [hid, div_le_div_iff₀ (mul_pos hmpos hXpos) hXpos]
    nlinarith
  calc
    _ = (C : ℝ) / m - X⁻¹ := rfl
    _ ≤ (C : ℝ) / X := hround
    _ ≤ realDyadicFrequency P X := by
      apply div_le_div_of_nonneg_right _ hXpos.le
      exact_mod_cast card_le_card hsub

/-- The lower dyadic frequency is unchanged when every real scale is allowed. -/
theorem realLowerFrequency_eq (P : ℕ → Prop) :
    realLowerFrequency P = lowerFrequency P := by
  have hrealLow : IsBoundedUnder (· ≥ ·) atTop (realDyadicFrequency P) :=
    isBoundedUnder_of_eventually_ge
      ((eventually_ge_atTop (1 : ℝ)).mono (fun X hX =>
        realDyadicFrequency_nonneg P (by linarith)))
  have hrealHigh : IsCoboundedUnder (· ≥ ·) atTop (realDyadicFrequency P) :=
    isCoboundedUnder_ge_of_eventually_le atTop
      ((eventually_ge_atTop (1 : ℝ)).mono (fun X hX => realDyadicFrequency_le_two P hX))
  apply le_antisymm
  · have hmapUpper : IsBoundedUnder (· ≤ ·)
        (Filter.map (fun n : ℕ => (n : ℝ)) atTop) (realDyadicFrequency P) := by
      refine ⟨1, ?_⟩
      change ∀ᶠ n : ℕ in atTop, realDyadicFrequency P (n : ℝ) ≤ 1
      exact Eventually.of_forall (fun n => by
        rw [realDyadicFrequency_natCast]; exact dyadicFrequency_le_one P n)
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).liminf_le_liminf_comp
      (u := realDyadicFrequency P) hmapUpper.isCoboundedUnder_ge hrealLow
    simpa only [realLowerFrequency, lowerFrequency, Function.comp_def,
      realDyadicFrequency_natCast] using h
  · apply (le_liminf_iff hrealHigh hrealLow).2
    intro b hb
    obtain ⟨b', hbb', hb'⟩ := exists_between hb
    have hnat : ∀ᶠ N : ℕ in atTop, b' < dyadicFrequency P N :=
      eventually_lt_of_lt_liminf hb'
        (isBoundedUnder_of ⟨0, dyadicFrequency_nonneg P⟩)
    have hreal := (tendsto_nat_floor_atTop (α := ℝ)).eventually hnat
    have hsmall : ∀ᶠ X : ℝ in atTop, X⁻¹ < b' - b :=
      tendsto_inv_atTop_zero.eventually (gt_mem_nhds (sub_pos.mpr hbb'))
    filter_upwards [hreal, hsmall, eventually_ge_atTop (1 : ℝ)] with X hn hs hX
    have hround := dyadicFrequency_floor_sub_inv_le_real P hX
    linarith

end LambertDigits.Resonance.ZeroBlocks
