import LambertDigits.Primes.ShortSums.MomentHoelder

/-! Hölder conditioning on a common residue class. -/
noncomputable section
open Finset MeasureTheory Complex
open scoped BigOperators
namespace LambertDigits.Primes.ShortSums

local instance (D : Type*) [Fintype D] : IsProbabilityMeasure (torusHaar D) :=
  torusHaar_probability D

/-- Finite Hölder in the exact natural-power form needed for residues. -/
theorem norm_sum_pow_le_card {ι : Type*} [Fintype ι] (g : ι → ℂ)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖∑ i : ι, g i‖ ^ n ≤ (Fintype.card ι : ℝ) ^ (n - 1) * ∑ i : ι, ‖g i‖ ^ n := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (Finset.univ : Finset ι) (f := fun i => ‖g i‖)
    (show (1 : ℝ) ≤ n by exact_mod_cast hn) (fun i _ => norm_nonneg _)
  have he : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  simp only [Finset.card_univ, he, Real.rpow_natCast] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) n).trans h

/-- Weighted finite Hölder followed by integration on the normalized torus. -/
theorem integral_weighted_sum_pow_le {ι D : Type*} [Fintype ι] [Fintype D]
    (F : C(UnitAddTorus D, ℂ)) (g : ι → C(UnitAddTorus D, ℂ))
    {n : ℕ} (hn : 1 ≤ n) :
    (∫ α : UnitAddTorus D, ‖F α‖ ^ (2 : ℕ) * ‖∑ i : ι, g i α‖ ^ n ∂torusHaar D) ≤
      (Fintype.card ι : ℝ) ^ (n - 1) *
        ∑ i : ι, ∫ α : UnitAddTorus D, ‖F α‖ ^ (2 : ℕ) * ‖g i α‖ ^ n ∂torusHaar D := by
  have hint (i : ι) : Integrable
      (fun α : UnitAddTorus D => ‖F α‖ ^ (2 : ℕ) * ‖g i α‖ ^ n) (torusHaar D) :=
    ((F.continuous.norm.pow _).mul ((g i).continuous.norm.pow _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hleft : Integrable
      (fun α : UnitAddTorus D => ‖F α‖ ^ (2 : ℕ) * ‖∑ i : ι, g i α‖ ^ n) (torusHaar D) := by
    have hc : Continuous (fun α : UnitAddTorus D => ∑ i : ι, g i α) :=
      continuous_finsetSum _ (fun i _ => (g i).continuous)
    exact ((F.continuous.norm.pow _).mul (hc.norm.pow _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hright : Integrable (fun α : UnitAddTorus D =>
      (Fintype.card ι : ℝ) ^ (n - 1) *
        ∑ i : ι, ‖F α‖ ^ (2 : ℕ) * ‖g i α‖ ^ n) (torusHaar D) :=
    (integrable_finsetSum _ (fun i _ => hint i)).const_mul _
  calc
    _ ≤ ∫ α : UnitAddTorus D,
        (Fintype.card ι : ℝ) ^ (n - 1) *
          ∑ i : ι, ‖F α‖ ^ (2 : ℕ) * ‖g i α‖ ^ n ∂torusHaar D := by
      apply integral_mono hleft hright
      intro α
      have hh := mul_le_mul_of_nonneg_left (norm_sum_pow_le_card (fun i => g i α) hn)
        (sq_nonneg ‖F α‖)
      simpa only [Finset.mul_sum, mul_left_comm] using hh
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hint i)]

/-- One residue class carries the weighted moment up to the factor q^n. -/
theorem exists_integral_residue_bound {ι D : Type*}
    [Fintype ι] [Nonempty ι] [Fintype D]
    (F : C(UnitAddTorus D, ℂ)) (g : ι → C(UnitAddTorus D, ℂ))
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ i : ι,
      (∫ α : UnitAddTorus D, ‖F α‖ ^ (2 : ℕ) * ‖∑ j : ι, g j α‖ ^ n ∂torusHaar D) ≤
        (Fintype.card ι : ℝ) ^ n *
          ∫ α : UnitAddTorus D, ‖F α‖ ^ (2 : ℕ) * ‖g i α‖ ^ n ∂torusHaar D := by
  classical
  let E (i : ι) := ∫ α : UnitAddTorus D, ‖F α‖ ^ (2 : ℕ) * ‖g i α‖ ^ n ∂torusHaar D
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι) E Finset.univ_nonempty
  refine ⟨i, (integral_weighted_sum_pow_le F g hn).trans ?_⟩
  have hs : (∑ j : ι, E j) ≤ (Fintype.card ι : ℝ) * E i := by
    calc
      _ ≤ ∑ _j : ι, E i := Finset.sum_le_sum (fun j hj => hmax j hj)
      _ = _ := by simp
  calc
    _ ≤ (Fintype.card ι : ℝ) ^ (n - 1) * ((Fintype.card ι : ℝ) * E i) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]

#print axioms norm_sum_pow_le_card
#print axioms exists_integral_residue_bound
end LambertDigits.Primes.ShortSums
