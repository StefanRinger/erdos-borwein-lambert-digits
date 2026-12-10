import LambertDigits.Certificates.E2LargePrimeSums
import LambertDigits.Certificates.E2FinePrimeConvolutionConnection

/-! Convert the two certified additive large-prime sums into the integer initial
vector for the subsequent small-prime fold. -/

namespace LambertDigits.Certificates

/-- Six sparse slots, with nonzero weights only at marks one and three. -/
def e2LargePrimeStart (D A B : ℕ) (j : Fin 6) : ℕ :=
  if j.val = 0 then D - A else if j.val = 1 then (D - A) * B / D else 0

theorem e2LargePrimeStart_le (D A B : ℕ) (hD : 0 < D) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 1 ≤ p) (hAD : A ≤ D)
    (hA : e2LargePrimeSquareSum S ≤ (A : ℚ) / D)
    (hB : (B : ℚ) / D ≤ e2LargePrimeThirdSum S) (j : Fin 6) :
    e2GridWeight D 5 (e2LargePrimeStart D A B) j ≤ e2LowerMarkMass S 64 (3 ^ j.val) := by
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hA1 : (A : ℚ) / D ≤ 1 := (div_le_one hD').mpr (by exact_mod_cast hAD)
  have hB0 : (0 : ℚ) ≤ (B : ℚ) / D := by positivity
  obtain ⟨h1, h3⟩ := e2LargePrime_linear_bounds_of_sum_bounds S hS
    ((A : ℚ) / D) ((B : ℚ) / D) hA hA1 hB0 hB
  have hsub : ((D - A : ℕ) : ℚ) / D = 1 - (A : ℚ) / D := by
    rw [Nat.cast_sub hAD, sub_div, div_self hD'.ne']
  have hround : (((D - A) * B / D : ℕ) : ℚ) / D ≤
      (1 - (A : ℚ) / D) * ((B : ℚ) / D) := by
    simpa [hsub] using e2GridRoundTwo_le D (D - A) 0 B 0 hD
  unfold e2GridWeight e2LargePrimeStart
  by_cases hj0 : j.val = 0
  · simp only [hj0, if_true, pow_zero]
    rw [hsub]
    exact h1
  · by_cases hj1 : j.val = 1
    · simp only [hj0, if_false, hj1, if_true, pow_one]
      exact hround.trans h3
    · simp only [hj0, hj1, if_false, Nat.cast_zero, zero_div]
      exact e2LowerMarkMass_nonneg S 64 (3 ^ j.val)

/-- Direct certificate endpoint: the initial sparse vector is below the exact
large-prime CRT histogram. -/
theorem e2LargePrimeStart_from_grid_sums (D : ℕ) (hD : 0 < D) (ps : List ℕ)
    (hnd : ps.Nodup) (hpos : ∀ p ∈ ps, 0 < p)
    (hcap : e2LargePrimeSquareGridSum D ps ≤ D) (j : Fin 6) :
    e2GridWeight D 5 (e2LargePrimeStart D
      (e2LargePrimeSquareGridSum D ps) (e2LargePrimeThirdGridSum D ps)) j ≤
      e2LowerMarkMass ps.toFinset 64 (3 ^ j.val) := by
  apply e2LargePrimeStart_le D _ _ hD ps.toFinset
  · intro p hp
    exact hpos p (List.mem_toFinset.mp hp)
  · exact hcap
  · exact e2LargePrimeSquareSum_le_grid D hD ps hnd hpos
  · exact e2LargePrimeThirdGridSum_le D hD ps hnd hpos

theorem e2LargePrimeStartLift_from_grid_sums (D C : ℕ) (hD : 0 < D) (ps : List ℕ)
    (hnd : ps.Nodup) (hpos : ∀ p ∈ ps, 0 < p)
    (hcap : e2LargePrimeSquareGridSum D ps ≤ D) (u : Fin (C + 1)) :
    e2GridWeight D C (e2LargePrimeLift C (e2LargePrimeStart D
      (e2LargePrimeSquareGridSum D ps) (e2LargePrimeThirdGridSum D ps))) u ≤
      e2LowerMarkMass ps.toFinset 64 u.val :=
  e2LargePrimeLift_le D C ps.toFinset _
    (e2LargePrimeStart_from_grid_sums D hD ps hnd hpos hcap) u

#print axioms e2LargePrimeStart_le
#print axioms e2LargePrimeStartLift_from_grid_sums

end LambertDigits.Certificates
