import LambertDigits.Arithmetic.Model.ModelPrimeBands
import LambertDigits.Arithmetic.Model.ModelSieveAssumptions

/-!
# Finite prime band geometry and the modulus budget

The bands have endpoints z^(2^(-i)).
A concrete finite number of bands covers every prime window above 3.
The weighted order budget is computed exactly and gives exponent
2k₀+4 for every modulus product that occurs.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelBands

def bound (z : ℝ) (i : ℕ) : ℝ := z ^ ((1 / 2 : ℝ) ^ i)
def band (P : Finset ℕ) (z : ℝ) (i : ℕ) : Finset ℕ :=
  P.filter fun p => bound z (i + 1) < (p : ℝ) ∧ (p : ℝ) ≤ bound z i
def count (z : ℝ) : ℕ := ⌈Real.log z⌉₊

@[simp] theorem bound_zero (z : ℝ) : bound z 0 = z := by simp [bound]

theorem bound_pos {z : ℝ} (hz : 0 < z) (i : ℕ) : 0 < bound z i :=
  Real.rpow_pos_of_pos hz _

theorem bound_antitone {z : ℝ} (hz : 1 ≤ z) : Antitone (bound z) := by
  apply antitone_nat_of_succ_le
  intro i
  apply Real.rpow_le_rpow_of_exponent_le hz
  rw [pow_succ]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) i]

theorem bound_square {z : ℝ} (hz : 0 ≤ z) (i : ℕ) :
    bound z (i + 1) ^ 2 = bound z i := by
  unfold bound
  rw [← Real.rpow_mul_natCast hz _ 2]
  congr 1
  rw [pow_succ]
  ring

theorem band_subset (P : Finset ℕ) (z : ℝ) (i : ℕ) : band P z i ⊆ P :=
  filter_subset _ _

theorem bands_disjoint (P : Finset ℕ) {z : ℝ} (hz : 1 ≤ z)
    {i j : ℕ} (hij : i ≠ j) : Disjoint (band P z i) (band P z j) := by
  have hone {a b : ℕ} (hab : a < b) : Disjoint (band P z a) (band P z b) := by
    apply disjoint_left.mpr
    intro p hpa hpb
    have ha := (mem_filter.mp hpa).2.1
    have hb := (mem_filter.mp hpb).2.2
    have hm := bound_antitone hz (Nat.succ_le_iff.mpr hab)
    linarith
  rcases lt_or_gt_of_ne hij with h | h
  · exact hone h
  · exact (hone h).symm

/-- Finite coverage is an exact endpoint statement, before choosing K. -/
theorem mem_band_of_endpoints (P : Finset ℕ) (z : ℝ) (K p : ℕ)
    (hp : p ∈ P) (hlow : bound z K < (p : ℝ)) (hhigh : (p : ℝ) ≤ z) :
    ∃ i ∈ range K, p ∈ band P z i := by
  induction K with
  | zero => simp only [bound_zero] at hlow; linarith
  | succ K ih =>
      by_cases hmid : (p : ℝ) ≤ bound z K
      · exact ⟨K, mem_range.mpr (Nat.lt_succ_self K), mem_filter.mpr ⟨hp, hlow, hmid⟩⟩
      · obtain ⟨i, hi, hpi⟩ := ih (lt_of_not_ge hmid)
        exact ⟨i, mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self K)), hpi⟩

private theorem nat_le_two_pow (m : ℕ) : (m : ℝ) ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      have hpow : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      rw [Nat.cast_succ, pow_succ]
      linarith

/-- The last endpoint is below 3; no unbounded band family is retained. -/
theorem last_bound_lt_three {z : ℝ} (hz : 1 ≤ z) : bound z (count z) < 3 := by
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hceil : Real.log z ≤ (count z : ℝ) := Nat.le_ceil _
  have hpow := nat_le_two_pow (count z)
  have hm := mul_le_mul_of_nonneg_right (hceil.trans hpow)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (count z))
  have hcancel : (2 : ℝ) ^ count z * (1 / 2 : ℝ) ^ count z = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hcancel] at hm
  unfold bound
  rw [Real.rpow_def_of_pos hz0]
  exact (Real.exp_le_exp.mpr hm).trans_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))

theorem prime_window_covers (P : Finset ℕ) {z : ℝ} (hz : 1 ≤ z)
    (hP : ∀ p ∈ P, (3 : ℝ) ≤ p ∧ (p : ℝ) ≤ z) :
    ∀ p ∈ P, ∃ i ∈ range (count z), p ∈ band P z i := by
  intro p hp
  exact mem_band_of_endpoints P z _ p hp
    ((last_bound_lt_three hz).trans_le (hP p hp).1) (hP p hp).2

/-- A convenient sufficient condition for the printed number of bands. -/
theorem count_le_log_n {N z : ℝ} (hlog : 2 ≤ Real.log N) (hz : 1 ≤ z)
    (hzupper : Real.log z ≤ Real.log N / 16) : (count z : ℝ) ≤ Real.log N := by
  have hc := Nat.ceil_lt_add_one (Real.log_nonneg hz)
  change (count z : ℝ) < Real.log z + 1 at hc
  linarith

/-- Exact finite geometric budget; the positive tail is kept explicitly. -/
theorem weight_sum_exact (k : ℝ) (K : ℕ) :
    (∑ i ∈ range K, (k + 2 * (i : ℝ)) * (1 / 2 : ℝ) ^ i) =
      2 * k + 4 - (2 * k + 4 * (K : ℝ) + 4) * (1 / 2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [sum_range_succ, ih, Nat.cast_succ, pow_succ]
      ring

theorem weight_sum_le (k : ℝ) (hk : 0 ≤ k) (K : ℕ) :
    (∑ i ∈ range K, (k + 2 * (i : ℝ)) * (1 / 2 : ℝ) ^ i) ≤ 2 * k + 4 := by
  rw [weight_sum_exact]
  have hp : 0 ≤ (2 * k + 4 * (K : ℝ) + 4) * (1 / 2 : ℝ) ^ K := by positivity
  linarith

/-- The entire truncated product has exponent at most 2k+4. -/
theorem modulus_budget {z : ℝ} (hz : 1 ≤ z) (k K : ℕ) :
    (∏ i ∈ range K, bound z i ^ (k + 2 * i)) ≤ z ^ (2 * (k : ℝ) + 4) := by
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hterm (i : ℕ) : bound z i ^ (k + 2 * i) =
      z ^ (((k : ℝ) + 2 * (i : ℝ)) * (1 / 2 : ℝ) ^ i) := by
    unfold bound
    rw [← Real.rpow_mul_natCast hz0.le]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [← Real.rpow_sum_of_pos hz0]
  exact Real.rpow_le_rpow_of_exponent_le hz (weight_sum_le _ (Nat.cast_nonneg k) K)

/-- The printed upper window bound gives the exact quarter-power modulus cap. -/
theorem modulus_budget_paper {N z : ℝ} (hN : 1 ≤ N) (hz : 1 ≤ z) (k K : ℕ)
    (hupper : z ≤ N ^ ((8 * (k : ℝ) + 16)⁻¹)) :
    (∏ i ∈ range K, bound z i ^ (k + 2 * i)) ≤ N ^ (1 / 4 : ℝ) := by
  calc
    _ ≤ z ^ (2 * (k : ℝ) + 4) := modulus_budget hz k K
    _ ≤ (N ^ ((8 * (k : ℝ) + 16)⁻¹)) ^ (2 * (k : ℝ) + 4) :=
      Real.rpow_le_rpow (by linarith) hupper (by positivity)
    _ = N ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul (by linarith : 0 ≤ N)]
      congr 1
      have hden : 8 * (k : ℝ) + 16 ≠ 0 := by positivity
      field_simp
      ring

/-- The same upper window bound also bounds the finite number of bands. -/
theorem count_le_log_n_paper {N z : ℝ} (hN : 1 ≤ N) (hz : 1 ≤ z)
    (hlog : 2 ≤ Real.log N) (k : ℕ)
    (hupper : z ≤ N ^ ((8 * (k : ℝ) + 16)⁻¹)) :
    (count z : ℝ) ≤ Real.log N := by
  apply count_le_log_n hlog hz
  have h := Real.log_le_log (by linarith : 0 < z) hupper
  rw [Real.log_rpow (by linarith : 0 < N)] at h
  have hi : (8 * (k : ℝ) + 16)⁻¹ ≤ (16 : ℝ)⁻¹ := by
    apply inv_anti₀ (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hm := mul_le_mul_of_nonneg_right hi (by linarith : 0 ≤ Real.log N)
  calc
    Real.log z ≤ _ := h
    _ ≤ (16 : ℝ)⁻¹ * Real.log N := hm
    _ = Real.log N / 16 := by ring

#print axioms bands_disjoint
#print axioms prime_window_covers
#print axioms count_le_log_n
#print axioms modulus_budget
#print axioms modulus_budget_paper
#print axioms count_le_log_n_paper

end LambertDigits.Arithmetic.Model.ModelBands
