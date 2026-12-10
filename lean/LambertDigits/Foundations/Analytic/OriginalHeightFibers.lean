import LambertDigits.Foundations.Analytic.OriginalHeightWeightBounds

/-! Finite original-height fibers and their disjoint averaged mass. -/
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-weighted-tail (Equation 3.13), the actual absolute
original-source mass at one integer height. -/
def originalHeightMass (r : ℕ) (H : ℤ) : ℝ :=
  ∑' n : ℕ, if 0 < n ∧ d.height r n = H then |originalSourceWeight d r n| else 0

/-- Paper: eq:res-weighted-tail (Equation 3.13), an original height
fiber is exactly finite once its genuine source-height bound is used. -/
theorem originalHeightMassFinite {r N : ℕ} {H : ℤ}
    (hN : ∀ n : ℕ, 0 < n → d.height r n = H → n ≤ N) :
    originalHeightMass d r H =
      ∑ n ∈ Ioc 0 N, if d.height r n = H then |originalSourceWeight d r n| else 0 := by
  unfold originalHeightMass
  rw [tsum_eq_sum (s := Ioc 0 N) (fun n hn => ?_)]
  · apply sum_congr rfl
    intro n hn
    simp only [mem_Ioc] at hn
    simp [hn.1]
  · by_cases hf : 0 < n ∧ d.height r n = H
    · exact (hn (mem_Ioc.mpr ⟨hf.1, hN n hf.1 hf.2⟩)).elim
    · simp [hf]

/-- Paper: eq:res-weighted-tail (Equation 3.13), at fixed positive
gap each original source contributes to at most one height column. -/
theorem originalHeightBlockMass {r C : ℕ}
    (hC : ∀ n : ℕ, (n : ℤ) ≤ 2 * d.height r n + C)
    {K : ℝ} (hK : ∀ N : ℕ,
      (∑ n ∈ Ioc 0 N, |originalSourceWeight d r n|) ≤ K * N)
    (M : Finset ℕ) (L j : ℕ) (hM : ∀ m ∈ M, m ≤ L) :
    (∑ m ∈ M, originalHeightMass d r ((m : ℤ) + j)) ≤
      K * (2 * L + 2 * j + C : ℕ) := by
  let N := 2 * L + 2 * j + C
  have hfinite (m : ℕ) (hm : m ∈ M) :
      originalHeightMass d r ((m : ℤ) + j) =
        ∑ n ∈ Ioc 0 N, if d.height r n = (m : ℤ) + j then
          |originalSourceWeight d r n| else 0 := by
    apply originalHeightMassFinite
    intro n hn heq
    have hb := hC n
    have hmL := hM m hm
    dsimp only [N]
    omega
  calc
    _ = ∑ m ∈ M, ∑ n ∈ Ioc 0 N,
        if d.height r n = (m : ℤ) + j then |originalSourceWeight d r n| else 0 :=
      sum_congr rfl hfinite
    _ = ∑ n ∈ Ioc 0 N, ∑ m ∈ M,
        if d.height r n = (m : ℤ) + j then |originalSourceWeight d r n| else 0 :=
      sum_comm
    _ ≤ ∑ n ∈ Ioc 0 N, |originalSourceWeight d r n| := by
      apply sum_le_sum
      intro n hn
      by_cases hex : ∃ m ∈ M, d.height r n = (m : ℤ) + j
      · obtain ⟨m, hm, heq⟩ := hex
        rw [sum_eq_single m]
        · simp [heq]
        · intro b hb hbm
          have hh : ¬d.height r n = (b : ℤ) + j := by omega
          simp [hh]
        · exact fun h => (h hm).elim
      · have hall (m : ℕ) (hm : m ∈ M) : ¬d.height r n = (m : ℤ) + j := by
          intro h
          exact hex ⟨m, hm, h⟩
        simpa [sum_congr rfl (fun m hm => if_neg (hall m hm))] using
          abs_nonneg (originalSourceWeight d r n)
    _ ≤ _ := hK N

/-- Paper: eq:res-weighted-tail (Equation 3.13), the genuine height
mass averaged on every real window Y is O(Y+j), uniformly in j. -/
theorem originalHeightWindowMassBound {r : ℕ} (hr : 1 ≤ r) :
    ∃ A : ℝ, 0 < A ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ j : ℕ,
      (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        originalHeightMass d r ((m : ℤ) + j)) ≤ A * (Y + j) := by
  obtain ⟨C,hC⟩ := originalSourceHeightBound d r
  obtain ⟨K,hK,hpref⟩ := originalWeightPrefixBound d hr
  refine ⟨K * (C + 4), mul_pos hK (by positivity), ?_⟩
  intro Y hY j
  have h0 : 0 ≤ Y := by linarith
  have hraw := originalHeightBlockMass d hC hpref
    (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) ⌊2*Y⌋₊ j (fun m hm => (mem_Ioc.mp hm).2)
  have hfl : (⌊2*Y⌋₊ : ℝ) ≤ 2*Y := Nat.floor_le (by positivity)
  have hbound : ((2 * ⌊2*Y⌋₊ + 2 * j + C : ℕ) : ℝ) ≤ (C+4 : ℝ)*(Y+j) := by
    push_cast
    have hCY : (C : ℝ) ≤ C*Y := le_mul_of_one_le_right (Nat.cast_nonneg C) hY
    nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j,
      show (0 : ℝ) ≤ C from Nat.cast_nonneg C]
  exact hraw.trans (by nlinarith [mul_le_mul_of_nonneg_left hbound hK.le])

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.originalHeightMassFinite
#print axioms LambertDigits.Foundations.Analytic.originalHeightBlockMass
#print axioms LambertDigits.Foundations.Analytic.originalHeightWindowMassBound
