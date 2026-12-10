import LambertDigits.Thin.DisksChoice

/-! # From the joint good event to the actual digit sequence

The exclusions are translated back into natural-number divisibility
relations. The full remainder from Lemma is then exactly the
controlled geometric remainder series beyond I.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

/-- Every selected integer parameter corresponds to a positive natural
number not divisible by p. -/
theorem nonMultipleSample_toNat {p T : ℕ} {t : ℤ}
    (ht : t ∈ nonMultipleSample p T) :
    0 < t.toNat ∧ t.toNat ≤ T ∧ ¬ p ∣ t.toNat ∧ 0 ≤ t := by
  obtain ⟨htI, hpt⟩ := mem_filter.mp ht
  obtain ⟨ht1, htT⟩ := mem_Icc.mp htI
  have ht0 : 0 ≤ t := by omega
  refine ⟨by omega, by omega, ?_, ht0⟩
  intro hd
  apply hpt
  have hh : (p : ℤ) ∣ (t.toNat : ℤ) := by exact_mod_cast hd
  simpa only [Int.toNat_of_nonneg ht0] using hh

/-- The excluded finite support event implies complete exclusion
of every new support divisor greater than H. -/
theorem not_mem_sliceLargeBad_cutoff {c : ℕ → ℤ} {p N I M T H : ℕ} {t : ℤ}
    (ht : t ∈ nonMultipleSample p T)
    (hgood : t ∉ sliceLargeBad c p N I M T H)
    {i : ℕ} (hi : i ∈ Icc (1 : ℕ) I) :
    ∀ a : ℕ, H < a → a ∣ N + i + t.toNat * M → c a = 0 := by
  intro a ha had
  by_contra hca
  obtain ⟨htn, htT, _, ht0⟩ := nonMultipleSample_toNat ht
  have hi1 := (mem_Icc.mp hi).1
  have hn : 0 < N + i + t.toNat * M := by omega
  have haend : a ≤ N + i + T * M :=
    (Nat.le_of_dvd hn had).trans (by nlinarith)
  have hadZ : (a : ℤ) ∣ ((N + i : ℕ) : ℤ) + t * M := by
    have hh : (a : ℤ) ∣ ((N + i + t.toNat * M : ℕ) : ℤ) := by exact_mod_cast had
    rwa [progression_value_cast (N + i) M ht0] at hh
  apply hgood
  exact mem_filter.mpr ⟨ht, i, hi,
    a, mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha, haend⟩, hca⟩, hadZ⟩

/-- Excluding the p-event protects every position outside the center. -/
theorem not_mem_slicePBad_offcenter {p v N i₀ I M T : ℕ} {t : ℤ}
    (ht : t ∈ nonMultipleSample p T)
    (hgood : t ∉ slicePBad p v N i₀ I M T)
    {i : ℕ} (hi : i ∈ Icc (1 : ℕ) I) (hii₀ : i ≠ i₀) :
    ¬ p ^ v ∣ N + i + t.toNat * M := by
  intro hd
  obtain ⟨_, _, _, ht0⟩ := nonMultipleSample_toNat ht
  have hiZ : (i : ℤ) ∈ Icc (1 : ℤ) (I : ℤ) := by
    exact mem_Icc.mpr ⟨by exact_mod_cast (mem_Icc.mp hi).1,
      by exact_mod_cast (mem_Icc.mp hi).2⟩
  have hne : (i : ℤ) ≠ (i₀ : ℤ) := by exact_mod_cast hii₀
  have hdZ : ((p ^ v : ℕ) : ℤ) ∣ (N : ℤ) + i + t * M := by
    have hh : ((p ^ v : ℕ) : ℤ) ∣ ((N + i + t.toNat * M : ℕ) : ℤ) := by exact_mod_cast hd
    rw [progression_value_cast (N + i) M ht0, Nat.cast_add] at hh
    exact hh
  exact hgood (mem_filter.mpr ⟨ht, (i : ℤ), hiZ, hne, hdZ⟩)

/-- The slice sum has the required order of magnitude without any sign assumption. -/
theorem abs_sliceSum_le_mass_mul {c : ℕ → ℤ} (hc : IsThin c) (p v m : ℕ) :
    |(sliceSum c p v m : ℝ)| ≤ reciprocalCoeffMass c * m := by
  calc
    _ = |∑ a ∈ m.divisors.filter (fun a => a.factorization p = v), (c a : ℝ)| := by
      simp only [sliceSum, Int.cast_sum]
    _ ≤ ∑ a ∈ m.divisors.filter (fun a => a.factorization p = v), |(c a : ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ m.divisors, |(c a : ℝ)| :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    _ ≤ _ := sum_abs_divisors_le_mass_mul hc m

/-- Once every other window position agrees exactly, the comparison
lemma leaves precisely the controlled remainder outside the window. -/
theorem other_window_sum_eq_sliceTailError {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) {N M I i₀ : ℕ} (hi₀I : i₀ ≤ I) (t : ℤ)
    (heq : ∀ i ∈ Icc (1 : ℕ) I, i ≠ i₀ →
      LambertDigits.Pisot.Geometry.fullDivisorSum c (N + i) =
        LambertDigits.Pisot.Geometry.fullDivisorSum c (N + i + t.toNat * M)) :
    (∑' j : ℕ, if j + 1 = i₀ then 0 else
      |((LambertDigits.Pisot.Geometry.fullDivisorSum c (N + (j + 1)) -
        LambertDigits.Pisot.Geometry.fullDivisorSum c (N + t.toNat * M + (j + 1)) : ℤ) : ℝ)| /
          (B : ℝ) ^ (j + 1)) = sliceTailError B c N M I t := by
  let f : ℕ → ℝ := fun j => if j + 1 = i₀ then 0 else
    |((LambertDigits.Pisot.Geometry.fullDivisorSum c (N + (j + 1)) -
      LambertDigits.Pisot.Geometry.fullDivisorSum c (N + t.toNat * M + (j + 1)) : ℤ) : ℝ)| /
        (B : ℝ) ^ (j + 1)
  have hs : Summable f := by
    apply ((summable_abs_window_difference hB hc N (N + t.toNat * M)).indicator
      {j : ℕ | j + 1 ≠ i₀}).congr
    intro j
    by_cases hj : j + 1 = i₀ <;> simp [f, hj]
  have hz : ∑ j ∈ range I, f j = 0 := by
    apply sum_eq_zero
    intro j hj
    have hjI : j + 1 ∈ Icc (1 : ℕ) I := mem_Icc.mpr ⟨by omega, by
      have := mem_range.mp hj
      omega⟩
    by_cases hj0 : j + 1 = i₀
    · simp [f, hj0]
    · have hh := heq (j + 1) hjI hj0
      have hh' : LambertDigits.Pisot.Geometry.fullDivisorSum c (N + (j + 1)) =
          LambertDigits.Pisot.Geometry.fullDivisorSum c (N + t.toNat * M + (j + 1)) := by
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
      simp only [f, if_neg hj0, hh', sub_self, Int.cast_zero, abs_zero, zero_div]
  have hsplit := hs.sum_add_tsum_nat_add I
  rw [hz, zero_add] at hsplit
  change (∑' j : ℕ, f j) = _
  rw [← hsplit]
  apply tsum_congr
  intro j
  have hj0 : j + I + 1 ≠ i₀ := by omega
  simp only [f, if_neg hj0]
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end LambertDigits.Thin
