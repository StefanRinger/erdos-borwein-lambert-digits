import LambertDigits.Rates.Parry.MatrixPowers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-! # Explicit exponential finite-matrix mixing -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace LambertDigits.Rates.Parry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The explicit mixing prefactor. -/
def mixingConstant (P : Matrix ι ι ℝ) (π : ι → ℝ) (m : ℕ) : ℝ :=
  1 / ((1 - minorizationConstant P π m) * stationaryMinimum π)

/-- The explicit geometric mixing rate. -/
def mixingRate (P : Matrix ι ι ℝ) (π : ι → ℝ) (m : ℕ) : ℝ :=
  (1 - minorizationConstant P π m) ^ (1 / (m : ℝ))

/-- Exact conversion of a natural-time power to the positive real root. -/
theorem root_rate_pow {q : ℝ} (hq : 0 ≤ q) (m n : ℕ) :
    (q ^ (1 / (m : ℝ))) ^ n = q ^ ((n : ℝ) / m) := by
  rw [← Real.rpow_mul_natCast hq]
  congr 1
  ring

/-- The discarded final block costs precisely the factor `1/q`. -/
theorem quotient_geometric_bound {q z : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hz : 0 < z)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    q ^ (n / m) / z ≤ (1 / (q * z)) * (q ^ (1 / (m : ℝ))) ^ n := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmod : ((n % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt n hm
  have hdecomp : (n : ℝ) = ((n / m : ℕ) : ℝ) * m + ((n % m : ℕ) : ℝ) := by
    exact_mod_cast (show n = n / m * m + n % m by simpa only [Nat.mul_comm] using (Nat.div_add_mod n m).symm)
  have hquot : (n : ℝ) / m ≤ ((n / m + 1 : ℕ) : ℝ) := by
    apply (div_le_iff₀ hmR).mpr
    push_cast
    nlinarith
  have hpower : q ^ (n / m + 1) ≤ (q ^ (1 / (m : ℝ))) ^ n := by
    rw [root_rate_pow hq0.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hquot
  rw [show (1 / (q * z)) * (q ^ (1 / (m : ℝ))) ^ n =
    (q ^ (1 / (m : ℝ))) ^ n / (q * z) by ring]
  apply (le_div_iff₀ (mul_pos hq0 hz)).mpr
  calc
    (q ^ (n / m) / z) * (q * z) = q ^ (n / m) * q := by
      field_simp [hz.ne']
      <;> ring
    _ ≤ _ := by simpa only [pow_succ] using hpower

/-- The corrected prefactor is at least one, including one-state chains. -/
theorem mixingConstant_ge_one {P : Matrix ι ι ℝ} {π : ι → ℝ} {m : ℕ}
    (hP : P ∈ rowStochastic ℝ ι) (hπpos : ∀ i, 0 < π i) (hπsum : ∑ i, π i = 1)
    (hpos : ∀ i j, 0 < (P ^ m) i j) : 1 ≤ mixingConstant P π m := by
  have hε := minorizationConstant_pos hπpos hpos
  have hεhalf := minorizationConstant_le_half hP hπpos hπsum m
  have hmin := stationaryMinimum_pos hπpos
  have hmin1 := stationaryMinimum_le_one (fun i => (hπpos i).le) hπsum
  have hq : 0 < 1 - minorizationConstant P π m := by linarith
  unfold mixingConstant
  apply (le_div_iff₀ (mul_pos hq hmin)).mpr
  have hh : (1 - minorizationConstant P π m) * stationaryMinimum π ≤ stationaryMinimum π :=
    mul_le_of_le_one_left hmin.le (by linarith)
  simpa only [one_mul] using hh.trans hmin1

/-- The corrected geometric rate lies strictly between zero and one. -/
theorem mixingRate_bounds {P : Matrix ι ι ℝ} {π : ι → ℝ} {m : ℕ}
    (hP : P ∈ rowStochastic ℝ ι) (hπpos : ∀ i, 0 < π i) (hπsum : ∑ i, π i = 1)
    (hm : 0 < m) (hpos : ∀ i j, 0 < (P ^ m) i j) :
    0 < mixingRate P π m ∧ mixingRate P π m < 1 := by
  have hε := minorizationConstant_pos hπpos hpos
  have hεhalf := minorizationConstant_le_half hP hπpos hπsum m
  have hq : 0 < 1 - minorizationConstant P π m := by linarith
  constructor
  · exact Real.rpow_pos_of_pos hq _
  · exact Real.rpow_lt_one hq.le (by linarith) (one_div_pos.mpr (by exact_mod_cast hm))

/-- every relative entry error decays at
the explicit geometric rate, with the explicit prefactor at least one. -/
theorem relative_entry_mixing {P : Matrix ι ι ℝ} {π : ι → ℝ} {m : ℕ}
    (hP : P ∈ rowStochastic ℝ ι) (hπpos : ∀ i, 0 < π i) (hπsum : ∑ i, π i = 1)
    (hstat : π ᵥ* P = π) (hm : 0 < m) (hpos : ∀ i j, 0 < (P ^ m) i j)
    (n : ℕ) (i j : ι) :
    |(P ^ n) i j / π j - 1| ≤ mixingConstant P π m * mixingRate P π m ^ n := by
  let ε := minorizationConstant P π m
  have hε : 0 < ε := minorizationConstant_pos hπpos hpos
  have hεhalf : ε ≤ 1 / 2 := minorizationConstant_le_half hP hπpos hπsum m
  have hq : 0 < 1 - ε := by linarith
  have hb := relative_entry_error_blocks hP hπpos hπsum hstat hε.le
    (by linarith : ε < 1) (minorizationConstant_minorizes hπpos hpos) (n / m) (n % m) i j
  have hdecomp : n / m * m + n % m = n := by simpa only [Nat.mul_comm] using Nat.div_add_mod n m
  rw [hdecomp] at hb
  apply hb.trans
  calc
    (1 - ε) ^ (n / m) / π j ≤ (1 - ε) ^ (n / m) / stationaryMinimum π :=
      div_le_div_of_nonneg_left (pow_nonneg hq.le _) (stationaryMinimum_pos hπpos)
        (stationaryMinimum_le π j)
    _ ≤ _ := quotient_geometric_bound hq (by linarith) (stationaryMinimum_pos hπpos) hm n

/-- Any primitive stochastic matrix with its positive stationary law
has explicit relative mixing constants of the corrected range. -/
theorem primitive_matrix_mixing {P : Matrix ι ι ℝ} {π : ι → ℝ}
    (hP : P ∈ rowStochastic ℝ ι) (hπpos : ∀ i, 0 < π i) (hπsum : ∑ i, π i = 1)
    (hstat : π ᵥ* P = π) (hprim : P.IsPrimitive) :
    ∃ C θ : ℝ, 1 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ n : ℕ, ∀ i j : ι, |(P ^ n) i j / π j - 1| ≤ C * θ ^ n := by
  obtain ⟨m, hm, hpos⟩ := hprim.exists_pos_pow
  exact ⟨mixingConstant P π m, mixingRate P π m,
    mixingConstant_ge_one hP hπpos hπsum hpos,
    (mixingRate_bounds hP hπpos hπsum hm hpos).1,
    (mixingRate_bounds hP hπpos hπsum hm hpos).2,
    relative_entry_mixing hP hπpos hπsum hstat hm hpos⟩

end LambertDigits.Rates.Parry

#print axioms LambertDigits.Rates.Parry.relative_entry_mixing
#print axioms LambertDigits.Rates.Parry.primitive_matrix_mixing
