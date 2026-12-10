import LambertDigits.Thin.SparseSummation
import LambertDigits.Thin.SparseErrorSum
import LambertDigits.Thin.SparseSample

/-! # The finite right-hand-side sum is bounded by the concrete error majorant -/

noncomputable section
open Finset
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Thin

theorem sparseSigmaOne_le (S : Set ℕ) (C_S : ℝ) (hC_S : 0 ≤ C_S)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount S V : ℝ) ≤ C_S * V ^ ((1 : ℝ) / 10))
    {A : Finset ℕ} {b z : ℕ} (hb : 1 ≤ b) (hz : 1 ≤ z)
    (hAS : ∀ a ∈ A, a ∈ S) (hpos : ∀ a ∈ A, 0 < a)
    (hmin : ∀ a ∈ A, b ≤ a) :
    sparseSigmaOne A b z ≤
      dyadicConstant * C_S * (b.divisors.card : ℝ) *
        (b : ℝ) ^ ((1 : ℝ) / 10) * (z : ℝ) ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * (b : ℝ) * z)) ^ 2 := by
  let F := (A.erase b).filter (fun a => IsZRough z (a / Nat.gcd a b))
  have hF (a : ℕ) (ha : a ∈ F) : a ∈ A ∧ a ≠ b ∧ IsZRough z (a / Nat.gcd a b) := by
    obtain ⟨hae, har⟩ := Finset.mem_filter.mp ha
    obtain ⟨hab, haA⟩ := Finset.mem_erase.mp hae
    exact ⟨haA, hab, har⟩
  have hquot (a : ℕ) (ha : a ∈ F) : (z : ℝ) ≤ ((a / Nat.gcd a b : ℕ) : ℝ) := by
    obtain ⟨haA, hab, har⟩ := hF a ha
    have hnotdvd : ¬ a ∣ b := by
      intro hd
      exact hab (Nat.le_antisymm (Nat.le_of_dvd hb hd) (hmin a haA))
    exact_mod_cast (sparse_first_quotient_gt (hpos a haA) hnotdvd har).le
  have hh := sparse_reciprocal_sum_le S C_S hC_S hcount hb
    (by exact_mod_cast hz : (1 : ℝ) ≤ z) F (fun a => Nat.gcd a b)
    (fun a ha => hAS a (hF a ha).1)
    (fun a _ => Nat.gcd_dvd_right a b) (fun a _ => Nat.gcd_dvd_left a b) hquot
  simpa only [sparseSigmaOne, F, Finset.sum_filter] using hh

theorem sparseSigmaTwo_le (S : Set ℕ) (C_S : ℝ) (hC_S : 0 ≤ C_S)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount S V : ℝ) ≤ C_S * V ^ ((1 : ℝ) / 10))
    {A : Finset ℕ} {b M z : ℕ} (hb : 1 ≤ b) (hz : 1 ≤ z)
    (hAS : ∀ a ∈ A, a ∈ S) (hpos : ∀ a ∈ A, 0 < a)
    (hnotdvd : ∀ a ∈ A, ¬ a ∣ M) :
    sparseSigmaTwo A b M z ≤
      dyadicConstant * C_S * (b.divisors.card : ℝ) *
        (b : ℝ) ^ ((1 : ℝ) / 10) * (z : ℝ) ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * (b : ℝ) * z)) ^ 2 := by
  let F := A.filter (fun a => IsZRough z (a / Nat.gcd a M))
  let D := fun a => Nat.gcd (Nat.gcd a b) M
  have hF (a : ℕ) (ha : a ∈ F) : a ∈ A ∧ IsZRough z (a / Nat.gcd a M) :=
    Finset.mem_filter.mp ha
  have hDb (a : ℕ) : D a ∣ b :=
    (Nat.gcd_dvd_left (Nat.gcd a b) M).trans (Nat.gcd_dvd_right a b)
  have hDa (a : ℕ) : D a ∣ a :=
    (Nat.gcd_dvd_left (Nat.gcd a b) M).trans (Nat.gcd_dvd_left a b)
  have hquot (a : ℕ) (ha : a ∈ F) : (z : ℝ) ≤ ((a / D a : ℕ) : ℝ) := by
    exact_mod_cast (sparse_second_quotient_gt (hpos a (hF a ha).1)
      (hnotdvd a (hF a ha).1) (hF a ha).2).le
  have hh := sparse_weighted_sum_le S C_S hC_S hcount hb
    (by exact_mod_cast hz : (1 : ℝ) ≤ z) z F D
    (fun a ha => hAS a (hF a ha).1) (fun a _ => hDb a) (fun a _ => hDa a) hquot
  simpa only [sparseSigmaTwo, F, D, Finset.sum_filter] using hh

theorem finite_card_le_supportCount {S : Set ℕ} {A : Finset ℕ} {U : ℕ}
    (hA : ∀ a ∈ A, 0 < a ∧ a ∈ S ∧ a ≤ U) :
    A.card ≤ supportCount S (U : ℝ) := by
  unfold supportCount
  rw [Nat.floor_natCast]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨hapos, haS, haU⟩ := hA a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hapos, haU⟩, haS⟩

/-- The concrete summation assembly at the actual K parameters.
A may be any subset of the remainder-support prefix up to 2X, so the
theorem applies directly to the finite union of events. -/
theorem sparseRhsSum_le_errorMajorant (B q : ℕ) (c : ℕ → ℤ) (C_S : ℝ)
    (hinf : Set.Infinite {a : ℕ | c a ≠ 0}) (hC_S : 0 ≤ C_S)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount {a : ℕ | c a ≠ 0} V : ℝ) ≤ C_S * V ^ ((1 : ℝ) / 10))
    (K : ℕ) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a ∈ residualSupport c (supportLcm c K))
    (hcut : ∀ a ∈ A, a ≤ 2 * residualUpperPosition c K) :
    sparseRhsSum A (residualMinimum c K) (supportLcm c K)
      (sparseSmallPrimeCutoff (residualMinimum c K))
      (sparseSampleLength (residualMinimum c K) (supportLcm c K)
        (smallPrimeProduct (sparseSmallPrimeCutoff (residualMinimum c K))))
      (residualUpperPosition c K) (residualFirstLength B q c K) (residualSecondLength B q c K) ≤
        sparseErrorMajorant B q c C_S K := by
  let S : Set ℕ := {a | c a ≠ 0}
  let b := residualMinimum c K
  let M := supportLcm c K
  let z := sparseSmallPrimeCutoff b
  let P := smallPrimeProduct z
  let T := sparseSampleLength b M P
  let X := residualUpperPosition c K
  let L₁ := residualFirstLength B q c K
  let L₂ := residualSecondLength B q c K
  let L : ℝ := (residualWindowLength B q c K : ℝ)
  let R := residualScale c K
  let H : ℝ := dyadicConstant * C_S * (b : ℝ) ^ (-(9 : ℝ) / 10) *
    (Real.logb 2 (4 * (b : ℝ))) ^ 2
  let Q : ℝ := dyadicConstant * C_S * (b.divisors.card : ℝ) *
    (b : ℝ) ^ ((1 : ℝ) / 10) * (z : ℝ) ^ (-(9 : ℝ) / 10) *
    (Real.logb 2 (4 * (b : ℝ) * z)) ^ 2
  have hb : 1 ≤ b := residualMinimum_pos hinf K
  have hM : 1 ≤ M := supportLcm_pos c K
  have hP : 1 ≤ P := smallPrimeProduct_pos z
  have hz : 1 ≤ z := (sparseSmallPrimeCutoff_bounds hb).1
  have hpos (a : ℕ) (ha : a ∈ A) : 0 < a := (hA a ha).1
  have hAS (a : ℕ) (ha : a ∈ A) : a ∈ S := (hA a ha).2.1
  have hmin (a : ℕ) (ha : a ∈ A) : b ≤ a := residualMinimum_le (hA a ha)
  have hnd (a : ℕ) (ha : a ∈ A) : ¬ a ∣ M := (hA a ha).2.2
  have hmain : (∑ a ∈ A, (smallPrimeWeight z a) ^ 2 / a) ≤ H :=
    sparse_weight_square_sum_le S C_S hC_S hcount (by exact_mod_cast hb) z A
      (fun a ha => ⟨hAS a ha, by exact_mod_cast hmin a ha⟩)
  have hSigma1 : sparseSigmaOne A b z ≤ Q :=
    sparseSigmaOne_le S C_S hC_S hcount hb hz hAS hpos hmin
  have hSigma2 : sparseSigmaTwo A b M z ≤ Q :=
    sparseSigmaTwo_le S C_S hC_S hcount hb hz hAS hpos hnd
  have hcard : (A.card : ℝ) ≤ supportCount S (2 * (X : ℝ)) := by
    have hh := finite_card_le_supportCount (S := S) (U := 2 * X)
      (fun a ha => ⟨hpos a ha, hAS a ha, hcut a ha⟩)
    have hhR : (A.card : ℝ) ≤ supportCount S ((2 * X : ℕ) : ℝ) := Nat.cast_le.mpr hh
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hhR
  have hend : (A.card : ℝ) / T ≤ C_S * (R : ℝ) ^ (-(17 : ℝ) / 10) := by
    have hh := sparse_endpoint_count_le S C_S hcount hb hM hP
    exact (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg T)).trans hh
  have hL : (L₁ : ℝ) + L₂ = L := by
    dsimp only [L₁, L₂, L]
    rw [residualWindowLength_eq, Nat.cast_add]
  have hfinite := sparseRhsSum_le_finite A b M z T X L₁ L₂ hpos
  rw [hL] at hfinite
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have hend' : (2 * L + 2) * A.card / T ≤
      (2 * L + 2) * (C_S * (R : ℝ) ^ (-(17 : ℝ) / 10)) := by
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hend (by positivity : 0 ≤ 2 * L + 2)
  change sparseRhsSum A b M z T X L₁ L₂ ≤ _
  calc
    _ ≤ 2 * L * (∑ a ∈ A, (smallPrimeWeight z a) ^ 2 / a) +
        sparseSigmaOne A b z + sparseSigmaTwo A b M z + (2 * L + 2) * A.card / T := hfinite
    _ ≤ 2 * L * H + Q + Q + (2 * L + 2) * (C_S * (R : ℝ) ^ (-(17 : ℝ) / 10)) :=
      add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hmain (by positivity)) hSigma1) hSigma2) hend'
    _ = _ := by
      dsimp only [H, Q, L, R, b, z, sparseErrorMajorant]
      ring

end LambertDigits.Thin

#print axioms LambertDigits.Thin.sparseRhsSum_le_errorMajorant
