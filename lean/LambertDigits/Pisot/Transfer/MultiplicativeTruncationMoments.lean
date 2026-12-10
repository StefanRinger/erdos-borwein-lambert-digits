import LambertDigits.Pisot.Transfer.ContractingTruncation
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FractionalTail

/-!
# Fractional moments of the one common forward cut

The power is taken before averaging over the actual finite source.  No
independence assumption is made.  The only far-field error is a fixed
summable polynomial-geometric tail.
-/

noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.Resonant
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

theorem abs_natTail_rpow_le {f : ℕ → ℝ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hf : Summable f)
    (hfp : Summable (fun j => |f j| ^ η)) (L : ℕ) :
    |natTail f L| ^ η ≤ natTail (fun j => |f j| ^ η) L := by
  have habs : Summable (fun j => |f j|) := by
    simpa only [Real.norm_eq_abs] using hf.norm
  have hfrac : Summable (fun j => (if L ≤ j then |f j| else 0) ^ η) := by
    simpa only [apply_ite (fun x : ℝ => x ^ η), Real.zero_rpow hη.ne'] using
      summable_natTail_terms hfp L
  apply (Real.rpow_le_rpow (abs_nonneg _) (abs_natTail_le hf L) hη.le).trans
  have hh := tsum_rpow_le_of_summable (fun j => if L ≤ j then |f j| else 0)
    (fun j => by split_ifs <;> positivity) hη hη1
    (summable_natTail_terms habs L) hfrac
  simpa only [natTail, apply_ite (fun x : ℝ => x ^ η), Real.zero_rpow hη.ne'] using hh

theorem weighted_abs_natTail_rpow_le {Ω : Type*} (S : LambertDigits.Averages.Sample Ω)
    (f : Ω → ℕ → ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hf : ∀ ω ∈ S.s, Summable (f ω))
    (hfp : ∀ ω ∈ S.s, Summable (fun j => |f ω j| ^ η)) (L : ℕ) :
    ∑ ω ∈ S.s, S.w ω * |natTail (f ω) L| ^ η ≤
      natTail (fun j => ∑ ω ∈ S.s, S.w ω * |f ω j| ^ η) L := by
  calc
    _ ≤ ∑ ω ∈ S.s, S.w ω * natTail (fun j => |f ω j| ^ η) L :=
      sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left
        (abs_natTail_rpow_le hη hη1 (hf ω hω) (hfp ω hω) L) (S.w_nonneg ω hω))
    _ = ∑ ω ∈ S.s, ∑' j : ℕ, S.w ω * (if L ≤ j then |f ω j| ^ η else 0) := by
      apply sum_congr rfl
      intro ω _
      exact (tsum_mul_left).symm
    _ = ∑' j : ℕ, ∑ ω ∈ S.s, S.w ω * (if L ≤ j then |f ω j| ^ η else 0) := by
      apply (Summable.tsum_finsetSum _).symm
      intro ω hω
      exact (summable_natTail_terms (hfp ω hω) L).mul_left (S.w ω)
    _ = _ := by
      apply tsum_congr
      intro j
      by_cases hj : L ≤ j <;> simp [hj]

theorem summable_shifted_polynomial_geometric (e : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hr : ‖r‖ < 1) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ e * r ^ j) := by
  have hbase : Summable (fun j : ℕ => (j : ℝ) ^ e * r ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one e hr
  have hshift : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ e * r ^ (j + 1)) :=
    (summable_nat_add_iff 1).mpr hbase
  have hs := hshift.mul_right r⁻¹
  apply hs.congr
  intro j
  push_cast
  rw [pow_succ]
  field_simp

theorem amplified_polynomial_tail_le (e : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {k K : ℕ} (hK : 2 * k ≤ K) :
    (r⁻¹) ^ k * natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * r ^ j) K ≤
      natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * (Real.sqrt r) ^ j) K := by
  have hrnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hr0] using hr1
  have hq0 : 0 < Real.sqrt r := Real.sqrt_pos.2 hr0
  have hqnorm : ‖Real.sqrt r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq0.le]
    simpa using Real.sqrt_lt_sqrt hr0.le hr1
  rw [← natTail_mul_left]
  apply (summable_natTail_terms
    ((summable_shifted_polynomial_geometric e hr0 hrnorm).mul_left _) K).tsum_le_tsum _
    (summable_natTail_terms (summable_shifted_polynomial_geometric e hq0 hqnorm) K)
  intro j
  by_cases hj : K ≤ j
  · simp only [if_pos hj]
    calc
      _ = ((j : ℝ) + 1) ^ e * ((r⁻¹) ^ k * r ^ j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (inverse_power_geometric_le_sqrt hr0 hr1.le (hK.trans hj)) (by positivity)
  · simp [if_neg hj]

theorem amplified_near_far_polynomial_tail_le {G : ℕ → ℝ} {β A C : ℝ}
    (hβ : 1 < β) (hA : 0 ≤ A) (hC : 0 ≤ C) (e : ℕ) (hG : Summable G)
    {K ell k : ℕ} (hk : k ≤ ell) (hK : 2 * ell ≤ K) (H : ℕ)
    (hnear : ∀ j : ℕ, j < K → G j ≤ A * (β⁻¹) ^ (j + 1))
    (hfar : ∀ j : ℕ, K ≤ j → G j ≤ C * ((j : ℝ) + 1) ^ e * (β⁻¹) ^ (j + 1)) :
    β ^ k * natTail G (ell + H) ≤
      A * (β⁻¹) ^ (H + 1) / (1 - β⁻¹) +
      (C * β⁻¹) * natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * (Real.sqrt (β⁻¹)) ^ j) K := by
  have hβ0 : 0 < β := by linarith
  have hr0 : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hr1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hrnorm : ‖β⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  have htail := natTail_near_far_le hG
    ((summable_shifted_polynomial_geometric e hr0 hrnorm).mul_left (C * β⁻¹)) hrnorm hr0.le
    (mul_nonneg hA hr0.le) (fun j => by positivity)
    (fun j hj => by simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hnear j hj)
    (fun j hj => by simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hfar j hj)
    (L := ell + H)
  rw [natTail_mul_left] at htail
  calc
    _ ≤ β ^ k * ((A * β⁻¹) * ((β⁻¹) ^ (ell + H) / (1 - β⁻¹)) +
        (C * β⁻¹) * natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * (β⁻¹) ^ j) K) :=
      mul_le_mul_of_nonneg_left htail (pow_nonneg hβ0.le _)
    _ = β ^ k * ((A * β⁻¹) * ((β⁻¹) ^ (ell + H) / (1 - β⁻¹))) +
        (C * β⁻¹) * (β ^ k * natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * (β⁻¹) ^ j) K) := by ring
    _ ≤ _ := add_le_add (amplified_near_geometric_le hβ hA hk H)
      (mul_le_mul_of_nonneg_left (by
        simpa only [inv_inv] using amplified_polynomial_tail_le e hr0 hr1
          ((Nat.mul_le_mul_left 2 hk).trans hK)) (by positivity))

/-- A generic polynomial coefficient bound makes every shifted fractional
geometric coefficient series summable. -/
theorem summable_fractional_shifted_series {β η C : ℝ} {e : ℕ}
    (hβ : 1 < β) (hη : 0 < η) {u : ℕ → ℤ}
    (hbound : ∀ n : ℕ, 0 < n → |(u n : ℝ)| ^ η ≤ C * (n : ℝ) ^ e) (m : ℕ) :
    Summable (fun j : ℕ => |(u (m + j + 1) : ℝ) / β ^ (j + 1)| ^ η) := by
  have hβ0 : 0 < β := by linarith
  have hγ : 1 < β ^ η := Real.one_lt_rpow hβ hη
  have hγ0 : 0 < β ^ η := Real.rpow_pos_of_pos hβ0 _
  have hr : ‖(β ^ η)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγ0)]
    exact inv_lt_one_of_one_lt₀ hγ
  have hs := ((summable_nat_add_iff (m + 1)).mpr
    ((summable_pow_mul_geometric_of_norm_lt_one e hr).mul_left C)).mul_right ((β ^ η) ^ m)
  refine hs.of_norm_bounded (fun j => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [abs_div, abs_of_pos (pow_pos hβ0 _), div_nat_pow_rpow (abs_nonneg _) hβ0.le]
  calc
    _ ≤ (C * (m + j + 1 : ℕ) ^ e) / (β ^ η) ^ (j + 1) :=
      div_le_div_of_nonneg_right (hbound _ (by omega)) (pow_nonneg hγ0.le _)
    _ = _ := by
      rw [show j + (m + 1) = m + j + 1 by omega, inv_pow,
        show m + j + 1 = m + (j + 1) by omega, pow_add (β ^ η) m (j + 1)]
      field_simp [hγ0.ne']

/-- The expanding half of the original common cut, with a fractional
moment on the same source and with the exact outer shift retained. -/
theorem common_forward_fractional_moment_le {Ω : Type*} (S : LambertDigits.Averages.Sample Ω)
    {β α η C A : ℝ} {e : ℕ} (hβ : 1 < β) (hη : 0 < η) (hη1 : η ≤ 1)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) α)
    (hbound : ∀ n : ℕ, 0 < n → |(u n : ℝ)| ^ η ≤ C * (n : ℝ) ^ e)
    (m : Ω → ℕ) {K ell k : ℕ} (hm : ∀ ω ∈ S.s, m ω ≤ K)
    (hmoment : ∀ j : ℕ, j < K →
      ∑ ω ∈ S.s, S.w ω * |(u (m ω + j + 1) : ℝ)| ^ η ≤ A)
    (hk : k ≤ ell) (hK : 2 * ell ≤ K) (H : ℕ) :
    ∑ ω ∈ S.s, S.w ω *
      (β ^ k * |bilateralForwardScalar β u (m ω) - bilateralForwardCut β u (m ω) (ell + H)|) ^ η ≤
      A * ((β ^ η)⁻¹) ^ (H + 1) / (1 - (β ^ η)⁻¹) +
      ((2 : ℝ) ^ e * C * (β ^ η)⁻¹) *
        natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e * (Real.sqrt ((β ^ η)⁻¹)) ^ j) K := by
  have hβ0 : 0 < β := by linarith
  have hγ : 1 < β ^ η := Real.one_lt_rpow hβ hη
  have hγ0 : 0 < β ^ η := Real.rpow_pos_of_pos hβ0 _
  let F : Ω → ℕ → ℝ := fun ω j => (u (m ω + j + 1) : ℝ) / β ^ (j + 1)
  let G : ℕ → ℝ := fun j => ∑ ω ∈ S.s, S.w ω * |F ω j| ^ η
  have hF (ω : Ω) : Summable (F ω) :=
    summable_bilateralForwardScalar_of_hasSum hβ0.ne' u hs (m ω)
  have hFp (ω : Ω) : Summable (fun j => |F ω j| ^ η) :=
    summable_fractional_shifted_series hβ hη hbound (m ω)
  have hG : Summable G := by
    apply summable_sum
    intro ω _
    exact (hFp ω).mul_left (S.w ω)
  have hGform (j : ℕ) : G j =
      (∑ ω ∈ S.s, S.w ω * |(u (m ω + j + 1) : ℝ)| ^ η) * ((β ^ η)⁻¹) ^ (j + 1) := by
    unfold G
    rw [sum_mul]
    apply sum_congr rfl
    intro ω _
    dsimp [F]
    rw [abs_div, abs_of_pos (pow_pos hβ0 _), div_nat_pow_rpow (abs_nonneg _) hβ0.le,
      div_eq_mul_inv, inv_pow]
    ring
  have hnear (j : ℕ) (hj : j < K) : G j ≤ A * ((β ^ η)⁻¹) ^ (j + 1) := by
    rw [hGform]
    exact mul_le_mul_of_nonneg_right (hmoment j hj) (by positivity)
  have hfar (j : ℕ) (hj : K ≤ j) :
      G j ≤ ((2 : ℝ) ^ e * C) * ((j : ℝ) + 1) ^ e * ((β ^ η)⁻¹) ^ (j + 1) := by
    have hMj : (∑ ω ∈ S.s, S.w ω * |(u (m ω + j + 1) : ℝ)| ^ η) ≤
        (2 : ℝ) ^ e * C * ((j : ℝ) + 1) ^ e := by
      calc
        _ ≤ ∑ ω ∈ S.s, S.w ω * ((2 : ℝ) ^ e * C * ((j : ℝ) + 1) ^ e) := by
          apply sum_le_sum
          intro ω hω
          apply mul_le_mul_of_nonneg_left _ (S.w_nonneg ω hω)
          calc
            _ ≤ C * (m ω + j + 1 : ℕ) ^ e := hbound _ (by omega)
            _ ≤ C * (2 * ((j : ℝ) + 1)) ^ e := by
              apply mul_le_mul_of_nonneg_left _ hC
              apply pow_le_pow_left₀ (by positivity)
              have hmj : (m ω : ℝ) ≤ j := by exact_mod_cast (hm ω hω).trans hj
              push_cast
              linarith
            _ = _ := by rw [mul_pow]; ring
        _ = _ := by rw [← sum_mul, S.sum_w, one_mul]
    rw [hGform]
    exact mul_le_mul_of_nonneg_right hMj (by positivity)
  have habs := weighted_abs_natTail_rpow_le S F hη hη1
    (fun ω _ => hF ω) (fun ω _ => hFp ω) (ell + H)
  have hstart : (∑ ω ∈ S.s, S.w ω *
      (β ^ k * |bilateralForwardScalar β u (m ω) - bilateralForwardCut β u (m ω) (ell + H)|) ^ η) ≤
      (β ^ η) ^ k * natTail G (ell + H) := by
    calc
      _ = (β ^ η) ^ k * ∑ ω ∈ S.s, S.w ω * |natTail (F ω) (ell + H)| ^ η := by
        rw [mul_sum]
        apply sum_congr rfl
        intro ω _
        rw [bilateralForwardScalar_sub_cut hβ0.ne' u hs,
          Real.mul_rpow (pow_nonneg hβ0.le _) (abs_nonneg _)]
        rw [← Real.rpow_natCast_mul hβ0.le k η, mul_comm (k : ℝ) η,
          Real.rpow_mul_natCast hβ0.le η k]
        dsimp [F]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left habs (pow_nonneg hγ0.le _)
  exact hstart.trans (amplified_near_far_polynomial_tail_le hγ hA
    (mul_nonneg (by positivity) hC) e hG hk hK H hnear hfar)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.common_forward_fractional_moment_le
