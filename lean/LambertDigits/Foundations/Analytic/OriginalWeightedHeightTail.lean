import LambertDigits.Foundations.Analytic.OriginalHeightFibers

/-! Absolute source tails, grouped by the exact original height gap. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-weighted-tail (Equation 3.13), nonnegativity of the
actual original-height mass. -/
theorem originalHeightMassNonneg (r : ℕ) (H : ℤ) :
    0 ≤ originalHeightMass d r H := by
  apply tsum_nonneg
  intro n
  split_ifs <;> positivity

/-- Paper: eq:res-weighted-tail (Equation 3.13), summability of the
actual height-gap masses against every contracting geometric weight. -/
theorem originalWeightedHeightMassSummable {r : ℕ} (hr : 1 ≤ r)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    Summable (fun j : ℕ => q^j * originalHeightMass d r ((m : ℤ)+j)) := by
  obtain ⟨C,hC⟩ := originalSourceHeightBound d r
  obtain ⟨K,hK,hpref⟩ := originalWeightPrefixBound d hr
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have hg := summable_geometric_of_norm_lt_one hnorm
  have hj := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have hmajor : Summable (fun j : ℕ => q^j * (K * (2*m+2*j+C : ℝ))) := by
    convert (hg.mul_left (K*(2*m+C))).add (hj.mul_left (2*K)) using 1
    ext j
    ring
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg hq0 _)
    (originalHeightMassNonneg d r _)) (fun j => ?_) hmajor
  have hb := originalHeightBlockMass d hC hpref {m} m j (by simp)
  simp only [sum_singleton, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hb
  exact mul_le_mul_of_nonneg_left hb (pow_nonneg hq0 _)

/-- Paper: eq:res-weighted-tail (Equation 3.13), the literal tail
of original sources is exactly the sum of its genuine height-gap fibers. -/
theorem originalWeightedTailByHeight {r : ℕ} (hr : 1 ≤ r)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m R : ℕ) :
    (∑' n : ℕ, if 0 < n ∧ (m : ℤ) + R < d.height r n then
      |originalSourceWeight d r n| * q ^ (d.height r n - m).toNat else 0) =
    ∑' j : ℕ, if R < j then q^j * originalHeightMass d r ((m : ℤ)+j) else 0 := by
  let f : ℕ → ℕ → ℝ := fun j n =>
    if R < j ∧ 0 < n ∧ d.height r n = (m : ℤ)+j then
      q^j * |originalSourceWeight d r n| else 0
  have hf0 : ∀ j n, 0 ≤ f j n := by
    intro j n
    dsimp only [f]
    split_ifs <;> positivity
  have hrow (j : ℕ) : (∑' n, f j n) =
      if R < j then q^j * originalHeightMass d r ((m : ℤ)+j) else 0 := by
    by_cases hj : R < j
    · simp only [f, hj, true_and, originalHeightMass]
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      split_ifs <;> simp
    · simp [f,hj]
  have hsrow : ∀ j, Summable (f j) := by
    obtain ⟨C,hC⟩ := originalSourceHeightBound d r
    intro j
    apply summable_of_ne_finset_zero (s := Ioc 0 (2*m+2*j+C))
    intro n hn
    have he : ¬(R < j ∧ 0 < n ∧ d.height r n = (m : ℤ)+j) := by
      intro hh
      have hb := hC n
      apply hn
      apply mem_Ioc.mpr
      constructor
      · exact hh.2.1
      · omega
    simp [f,he]
  have hsouter : Summable (fun j => ∑' n, f j n) := by
    have hs := (originalWeightedHeightMassSummable d hr hq0 hq1 m).indicator {j | R < j}
    apply hs.congr
    intro j
    rw [hrow]
    by_cases hj : R < j
    · rw [Set.indicator_of_mem (s := {j : ℕ | R < j}) hj, if_pos hj]
    · rw [Set.indicator_of_notMem (s := {j : ℕ | R < j}) hj, if_neg hj]
  have hsf : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg (fun p => hf0 p.1 p.2)).mpr ⟨hsrow,hsouter⟩
  have hcol (n : ℕ) : (∑' j, f j n) =
      if 0 < n ∧ (m : ℤ)+R < d.height r n then
        |originalSourceWeight d r n| * q^(d.height r n-m).toNat else 0 := by
    by_cases hn : 0 < n ∧ (m : ℤ)+R < d.height r n
    · let j := (d.height r n-m).toNat
      have hjz : (j : ℤ) = d.height r n-m := Int.toNat_of_nonneg (by omega)
      have hj : R < j := by omega
      have heq : d.height r n = (m : ℤ)+j := by omega
      rw [tsum_eq_single j]
      · change (if R < j ∧ 0 < n ∧ d.height r n = (m : ℤ)+j then
            q^j * |originalSourceWeight d r n| else 0) = _
        rw [if_pos ⟨hj,hn.1,heq⟩, if_pos hn]
        exact mul_comm _ _
      · intro b hbj
        have he : ¬(R < b ∧ 0 < n ∧ d.height r n = (m : ℤ)+b) := by omega
        simp [f,he]
    · have he (j : ℕ) : ¬(R < j ∧ 0 < n ∧ d.height r n = (m : ℤ)+j) := by
        intro hh
        apply hn
        exact ⟨hh.2.1,by omega⟩
      simp [hn,f,he]
  calc
    _ = ∑' n, ∑' j, f j n := tsum_congr (fun n => (hcol n).symm)
    _ = ∑' j, ∑' n, f j n := hsf.tsum_comm
    _ = _ := tsum_congr hrow

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.originalHeightMassNonneg
#print axioms LambertDigits.Foundations.Analytic.originalWeightedHeightMassSummable
#print axioms LambertDigits.Foundations.Analytic.originalWeightedTailByHeight
