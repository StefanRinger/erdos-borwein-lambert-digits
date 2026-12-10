import LambertDigits.Transcendence.LinearForms.Parameter

/-!
# Node counting for analytic extrapolation

The divisions are natural-number divisions; the reserves hold without divisibility.
-/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

/-- Rounding down twice loses at most a factor of twelve. -/
theorem cw_odd_node_count_bounds (S T e : ℕ)
    (hS : 2 ≤ S) (he : 1 ≤ e) (hT : 2 * e ≤ T) :
    S * T ≤ 12 * ((e * S / 2) * (T / (2 * e))) ∧
      4 * ((e * S / 2) * (T / (2 * e))) ≤ S * T := by
  have he0 : 0 < e := by omega
  have he2 : 0 < 2 * e := by positivity
  have hρ : 2 ≤ e * S := by
    calc
      2 ≤ S := hS
      _ = 1 * S := by simp
      _ ≤ e * S := Nat.mul_le_mul_right S he
  have hh : 1 ≤ T / (2 * e) :=
    (Nat.le_div_iff_mul_le he2).mpr (by simpa using hT)
  have hklo : e * S ≤ 3 * (e * S / 2) := by omega
  have hkhi : 2 * (e * S / 2) ≤ e * S := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self (e * S) 2
  have hhlo : T ≤ 4 * e * (T / (2 * e)) := by
    have hdiv := Nat.lt_mul_div_succ T he2
    have hnext : T / (2 * e) + 1 ≤ 2 * (T / (2 * e)) := by omega
    calc
      T ≤ 2 * e * (T / (2 * e) + 1) := Nat.le_of_lt hdiv
      _ ≤ 2 * e * (2 * (T / (2 * e))) := Nat.mul_le_mul_left _ hnext
      _ = 4 * e * (T / (2 * e)) := by ring
  have hhhi : 2 * e * (T / (2 * e)) ≤ T := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self T (2 * e)
  constructor
  · apply Nat.le_of_mul_le_mul_left (c := e) _ he0
    calc
      e * (S * T) = (e * S) * T := by ring
      _ ≤ (3 * (e * S / 2)) * (4 * e * (T / (2 * e))) :=
        Nat.mul_le_mul hklo hhlo
      _ = e * (12 * ((e * S / 2) * (T / (2 * e)))) := by ring
  · apply Nat.le_of_mul_le_mul_left (c := e) _ he0
    calc
      e * (4 * ((e * S / 2) * (T / (2 * e)))) =
          (2 * (e * S / 2)) * (2 * e * (T / (2 * e))) := by ring
      _ ≤ (e * S) * T := Nat.mul_le_mul hkhi hhhi
      _ = e * (S * T) := by ring

/-- The simple product parameter ST lies between Z and 2Z. -/
theorem cw_ST_scale_bounds (d ν : ℕ) (B : ℝ)
    (hν : 1 ≤ ν) (hB : 2 ≤ B) :
    cwScale ν 8 B ≤
        ((cwParameters d ν B).S : ℝ) * (cwParameters d ν B).T ∧
      ((cwParameters d ν B).S : ℝ) * (cwParameters d ν B).T ≤
        2 * cwScale ν 8 B := by
  obtain ⟨hl, hu⟩ := cw_S_bounds d ν B hν hB
  have ht : 0 ≤ (ν : ℝ) ^ 6 := by positivity
  constructor
  · calc
      cwScale ν 8 B = ((ν : ℝ) ^ 2 * (1 + Real.log B)) * (ν : ℝ) ^ 6 := by
        unfold cwScale
        ring
      _ ≤ ((cwParameters d ν B).S : ℝ) * (ν : ℝ) ^ 6 :=
        mul_le_mul_of_nonneg_right hl ht
      _ = _ := by simp only [cwParameters, Nat.cast_pow]
  · calc
      ((cwParameters d ν B).S : ℝ) * (cwParameters d ν B).T =
          ((cwParameters d ν B).S : ℝ) * (ν : ℝ) ^ 6 := by
        simp only [cwParameters, Nat.cast_pow]
      _ ≤ (2 * (ν : ℝ) ^ 2 * (1 + Real.log B)) * (ν : ℝ) ^ 6 :=
        mul_le_mul_of_nonneg_right hu ht
      _ = 2 * cwScale ν 8 B := by unfold cwScale; ring

/-- All interpolation parameters are admissible at every actual descent stage. -/
theorem cw_interpolation_node_admissible (d ν : ℕ) (B : ℝ) (J : ℕ)
    (hν : 2 ≤ ν) (hB : 2 ≤ B) (hJ : J < (cwParameters d ν B).last) :
    2 ≤ (cwParameters d ν B).S ∧
      2 ≤ 2 ^ J * (cwParameters d ν B).S ∧
      1 ≤ (cwParameters d ν B).T / 2 ^ (J + 1) ∧
      2 ^ (J + 1) < (cwParameters d ν B).T := by
  have hνr : (2 : ℝ) ≤ ν := by exact_mod_cast hν
  have hW := cw_weight_one_le hB
  have hSl := (cw_S_bounds d ν B (by omega) hB).1
  have hsqr : (4 : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hW
    (show 0 ≤ (ν : ℝ) ^ 2 by positivity)
  have hSreal : (2 : ℝ) ≤ (cwParameters d ν B).S := by nlinarith
  have hS : 2 ≤ (cwParameters d ν B).S := by exact_mod_cast hSreal
  have he : 1 ≤ (2 : ℕ) ^ J := Nat.one_le_pow J 2 (by decide)
  have hρ : 2 ≤ 2 ^ J * (cwParameters d ν B).S := by
    calc
      2 ≤ (cwParameters d ν B).S := hS
      _ = 1 * (cwParameters d ν B).S := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ he
  have hj : J + 1 ≤ (cwParameters d ν B).last := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj
  have hlast : 2 ^ (cwParameters d ν B).last < (cwParameters d ν B).T :=
    (cw_dyadic_window ν hν).1
  have hT := hpow.trans_lt hlast
  have hh : 1 ≤ (cwParameters d ν B).T / 2 ^ (J + 1) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using Nat.le_of_lt hT)
  exact ⟨hS, hρ, hh, hT⟩

/-- The number of all normalized Hermite jets lies between Z/12 and Z/2. -/
theorem cw_interpolation_node_bounds (d ν : ℕ) (B : ℝ) (J : ℕ)
    (hν : 2 ≤ ν) (hB : 2 ≤ B) (hJ : J < (cwParameters d ν B).last) :
    cwScale ν 8 B / 12 ≤
        (((2 ^ J * (cwParameters d ν B).S / 2) *
          ((cwParameters d ν B).T / 2 ^ (J + 1)) : ℕ) : ℝ) ∧
      (((2 ^ J * (cwParameters d ν B).S / 2) *
          ((cwParameters d ν B).T / 2 ^ (J + 1)) : ℕ) : ℝ) ≤
        cwScale ν 8 B / 2 := by
  obtain ⟨hS, _, _, hT⟩ := cw_interpolation_node_admissible d ν B J hν hB hJ
  have hp : 2 ^ (J + 1) = 2 * 2 ^ J := by rw [pow_succ]; omega
  have he : 1 ≤ (2 : ℕ) ^ J := Nat.one_le_pow J 2 (by decide)
  have hT' : 2 * 2 ^ J ≤ (cwParameters d ν B).T := by rw [← hp]; omega
  obtain ⟨hl, hu⟩ := cw_odd_node_count_bounds (cwParameters d ν B).S
    (cwParameters d ν B).T (2 ^ J) hS he hT'
  rw [← hp] at hl hu
  have hlr : ((cwParameters d ν B).S : ℝ) * (cwParameters d ν B).T ≤
      12 * (((2 ^ J * (cwParameters d ν B).S / 2) *
        ((cwParameters d ν B).T / 2 ^ (J + 1)) : ℕ) : ℝ) := by
    exact_mod_cast hl
  have hur : 4 * (((2 ^ J * (cwParameters d ν B).S / 2) *
        ((cwParameters d ν B).T / 2 ^ (J + 1)) : ℕ) : ℝ) ≤
      ((cwParameters d ν B).S : ℝ) * (cwParameters d ν B).T := by
    exact_mod_cast hu
  obtain ⟨hSTl, hSTu⟩ := cw_ST_scale_bounds d ν B (by omega) hB
  constructor <;> linarith

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cw_odd_node_count_bounds
#print axioms LambertDigits.Transcendence.LinearForms.cw_ST_scale_bounds
#print axioms LambertDigits.Transcendence.LinearForms.cw_interpolation_node_admissible
#print axioms LambertDigits.Transcendence.LinearForms.cw_interpolation_node_bounds
