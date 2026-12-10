import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FractionalTail
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Class-free scalar tail kernel copied from `LambertDigits.Pisot.Transfer.GeometricTruncation`. The original import also includes bilateral Pisot matrix geometry.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Normality.Divergence

/-- Auxiliary construction for Paper: transfer:geometric-tails (Lemma A.8). -/
def natTail (f : ℕ → ℝ) (L : ℕ) : ℝ := ∑' j : ℕ, if L ≤ j then f j else 0

/-- Auxiliary construction for Paper: transfer:geometric-tails (Lemma A.8). -/
theorem summable_natTail_terms {f : ℕ → ℝ} (hf : Summable f) (L : ℕ) :
    Summable (fun j => if L ≤ j then f j else 0) := by
  apply hf.norm.of_norm_bounded
  intro j
  by_cases hj : L ≤ j <;> simp [hj]

/-- Auxiliary construction for Paper: transfer:geometric-tails (Lemma A.8). -/
theorem natTail_eq_shift {f : ℕ → ℝ} (hf : Summable f) (L : ℕ) :
    natTail f L = ∑' j : ℕ, f (j + L) := by
  have h := (summable_natTail_terms hf L).sum_add_tsum_nat_add L
  have hzero : (∑ j ∈ range L, if L ≤ j then f j else 0) = 0 := by
    apply sum_eq_zero
    intro j hj
    exact if_neg (not_le_of_gt (mem_range.mp hj))
  rw [hzero, zero_add] at h
  simpa only [Nat.le_add_left, if_true, natTail] using h.symm

/-- Auxiliary construction for Paper: transfer:geometric-tails (Lemma A.8). -/
theorem natTail_nonneg {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (L : ℕ) :
    0 ≤ natTail f L := tsum_nonneg (fun j => by split_ifs <;> simp_all)

/-- Auxiliary construction for Paper: transfer:geometric-tails (Lemma A.8). -/
theorem natTail_tendsto_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (natTail f) atTop (𝓝 0) := by
  have heq : natTail f = (fun L => ∑' j : ℕ, f (j + L)) :=
    funext (natTail_eq_shift hf)
  rw [heq]
  exact tendsto_sum_nat_add f

/-- Auxiliary construction for Paper: transfer:geometric-tails (Lemma A.8). -/
theorem natTail_mul_left (f : ℕ → ℝ) (c : ℝ) (L : ℕ) :
    natTail (fun j => c * f j) L = c * natTail f L := by
  unfold natTail
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  split_ifs <;> simp

/-- Auxiliary construction for Paper: transfer:geometric-tails (Lemma A.8). -/
theorem natTail_le_natTail {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hfg : ∀ j, f j ≤ g j) (L : ℕ) : natTail f L ≤ natTail g L := by
  apply (summable_natTail_terms hf L).tsum_le_tsum _ (summable_natTail_terms hg L)
  intro j
  split_ifs <;> simp_all

/-- Auxiliary construction for Paper: transfer:geometric-tails (Lemma A.8). -/
theorem natTail_geometric {r : ℝ} (hr : ‖r‖ < 1) (L : ℕ) :
    natTail (fun j : ℕ => r ^ j) L = r ^ L / (1 - r) := by
  rw [natTail_eq_shift (summable_geometric_of_norm_lt_one hr)]
  simp only [pow_add]
  rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hr]
  ring

/-- Auxiliary construction for Paper: transfer:geometric-tails (Lemma A.8). -/
theorem natTail_near_far_le {f g : ℕ → ℝ} {r A : ℝ} {L K : ℕ}
    (hf : Summable f) (hg : Summable g) (hr : ‖r‖ < 1)
    (hr0 : 0 ≤ r) (hA : 0 ≤ A) (hg0 : ∀ j, 0 ≤ g j)
    (hnear : ∀ j, j < K → f j ≤ A * r ^ j)
    (hfar : ∀ j, K ≤ j → f j ≤ g j) :
    natTail f L ≤ A * (r ^ L / (1 - r)) + natTail g K := by
  have hgeom := (summable_geometric_of_norm_lt_one hr).mul_left A
  have hupper : ∀ j : ℕ, (if L ≤ j then f j else 0) ≤
      A * (if L ≤ j then r ^ j else 0) + (if K ≤ j then g j else 0) := by
    intro j
    by_cases hL : L ≤ j
    · by_cases hK : K ≤ j
      · simp only [if_pos hL, if_pos hK]
        exact (hfar j hK).trans (le_add_of_nonneg_left (by positivity))
      · simpa only [if_pos hL, if_neg hK, add_zero] using hnear j (Nat.lt_of_not_ge hK)
    · simp only [if_neg hL, mul_zero, zero_add]
      split_ifs <;> simp_all
  have hsright : Summable (fun j : ℕ => A * (if L ≤ j then r ^ j else 0)) :=
    (summable_natTail_terms (summable_geometric_of_norm_lt_one hr) L).mul_left A
  have hbound := (summable_natTail_terms hf L).tsum_le_tsum hupper
    (hsright.add (summable_natTail_terms hg K))
  rw [Summable.tsum_add hsright (summable_natTail_terms hg K), tsum_mul_left] at hbound
  change natTail f L ≤ A * natTail (fun j : ℕ => r ^ j) L + natTail g K at hbound
  rwa [natTail_geometric hr] at hbound

/-- Auxiliary construction for Paper: transfer:geometric-tails (Lemma A.8). -/
theorem inverse_power_geometric_le_sqrt {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {k j : ℕ} (hkj : 2 * k ≤ j) :
    (r⁻¹) ^ k * r ^ j ≤ (Real.sqrt r) ^ j := by
  have hq0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
  have hq1 : Real.sqrt r ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hr1
  have heq : (Real.sqrt r) ^ (2 * k) = r ^ k := by
    rw [pow_mul, Real.sq_sqrt hr0.le]
  have hpow : (Real.sqrt r) ^ j ≤ r ^ k :=
    heq ▸ pow_le_pow_of_le_one hq0 hq1 hkj
  rw [inv_pow, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hr0 k)]
  calc
    r ^ j = (Real.sqrt r) ^ j * (Real.sqrt r) ^ j := by
      rw [← mul_pow, ← pow_two, Real.sq_sqrt hr0.le]
    _ ≤ (Real.sqrt r) ^ j * r ^ k :=
      mul_le_mul_of_nonneg_left hpow (pow_nonneg hq0 j)

/-- Auxiliary construction for Paper: transfer:geometric-tails (Lemma A.8). -/
theorem summable_linear_geometric {r : ℝ} (hr : ‖r‖ < 1) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) * r ^ j) := by
  simpa only [add_mul, one_mul] using
    (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable.add
      (summable_geometric_of_norm_lt_one hr)

/-- Auxiliary construction for Paper: transfer:geometric-tails (Lemma A.8). -/
theorem amplified_linear_tail_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {k K : ℕ} (hK : 2 * k ≤ K) :
    (r⁻¹) ^ k * natTail (fun j : ℕ => ((j : ℝ) + 1) * r ^ j) K ≤
      natTail (fun j : ℕ => ((j : ℝ) + 1) * (Real.sqrt r) ^ j) K := by
  have hrnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hr0] using hr1
  have hqnorm : ‖Real.sqrt r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_lt_sqrt hr0.le hr1
  rw [← natTail_mul_left]
  apply (summable_natTail_terms ((summable_linear_geometric hrnorm).mul_left _) K).tsum_le_tsum _
    (summable_natTail_terms (summable_linear_geometric hqnorm) K)
  intro j
  by_cases hj : K ≤ j
  · simp only [if_pos hj]
    calc
      _ = ((j : ℝ) + 1) * ((r⁻¹) ^ k * r ^ j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (inverse_power_geometric_le_sqrt hr0 hr1.le (hK.trans hj)) (by positivity)
  · simp [if_neg hj]

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.natTail
#print axioms LambertDigits.Normality.Divergence.natTail
#check LambertDigits.Normality.Divergence.summable_natTail_terms
#print axioms LambertDigits.Normality.Divergence.summable_natTail_terms
#check LambertDigits.Normality.Divergence.natTail_eq_shift
#print axioms LambertDigits.Normality.Divergence.natTail_eq_shift
#check LambertDigits.Normality.Divergence.natTail_nonneg
#print axioms LambertDigits.Normality.Divergence.natTail_nonneg
#check LambertDigits.Normality.Divergence.natTail_tendsto_zero
#print axioms LambertDigits.Normality.Divergence.natTail_tendsto_zero
#check LambertDigits.Normality.Divergence.natTail_mul_left
#print axioms LambertDigits.Normality.Divergence.natTail_mul_left
#check LambertDigits.Normality.Divergence.natTail_le_natTail
#print axioms LambertDigits.Normality.Divergence.natTail_le_natTail
#check LambertDigits.Normality.Divergence.natTail_geometric
#print axioms LambertDigits.Normality.Divergence.natTail_geometric
#check LambertDigits.Normality.Divergence.natTail_near_far_le
#print axioms LambertDigits.Normality.Divergence.natTail_near_far_le
#check LambertDigits.Normality.Divergence.inverse_power_geometric_le_sqrt
#print axioms LambertDigits.Normality.Divergence.inverse_power_geometric_le_sqrt
#check LambertDigits.Normality.Divergence.summable_linear_geometric
#print axioms LambertDigits.Normality.Divergence.summable_linear_geometric
#check LambertDigits.Normality.Divergence.amplified_linear_tail_le
#print axioms LambertDigits.Normality.Divergence.amplified_linear_tail_le
