import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.Indices
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The subwindow phase coefficients

The coefficient `b_r` in Lemma is a finite sum over corners. A corner
contributes precisely on its positive arithmetic sequence of shifts. Real powers
give an equivalent expression for the geometric weight and make the far-tail
factorization into positional polynomials explicit.
-/

open Finset

namespace LambertDigits.Averages

/-- The geometric weight of a shift in one corner.
-/
noncomputable def cornerPhaseWeight {D W ℓ : ℕ} (B : ℝ)
    (c : SubwindowCorner D W ℓ) (s : ℤ) (r : ℕ) : ℝ :=
  if cornerBase c s < (r : ℤ) ∧ (c.divisor : ℤ) ∣ (r : ℤ) - cornerBase c s then
    B ^ (((cornerBase c s : ℝ) - (r : ℝ)) / c.divisor)
  else 0

/-- The paper's coefficient `b_r` for an integer Fourier vector.
-/
noncomputable def subwindowPhaseCoefficient {D W ℓ : ℕ} (B : ℝ) (s : ℤ)
    (a : SubwindowCorner D W ℓ → ℤ) (r : ℕ) : ℝ :=
  ∑ c, (a c : ℝ) * cornerPhaseWeight B c s r

/-- The positional polynomial `C̃_d(a)` with base `B^ℓ`.
-/
def subwindowPhasePolynomial {D W ℓ : ℕ} (B : ℕ)
    (a : SubwindowCorner D W ℓ → ℤ) (d : Fin D) : ℤ :=
  ∑ t : Fin (subwindowBlockCount W ℓ (d.val + 1)), a ⟨d, t⟩ * ((B : ℤ) ^ ℓ) ^ t.val

/-- The positive residue-lift scaling of `C̃_d(a)` used in the tail formula
of Lemma.
-/
noncomputable def subwindowPhaseLeading {D W ℓ : ℕ} (B : ℕ) (s : ℤ)
    (a : SubwindowCorner D W ℓ → ℤ) (d : Fin D) : ℝ :=
  (B : ℝ) ^ (((s + residueLift (d.val + 1) s : ℤ) : ℝ) / (d.val + 1 : ℕ)) *
    (subwindowPhasePolynomial B a d : ℝ)

/-- The support condition for a corner is its exact positive shift sequence.
-/
theorem cornerPhaseWeight_support_iff {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ)
    (s : ℤ) (r : ℕ) :
    (cornerBase c s < (r : ℤ) ∧ (c.divisor : ℤ) ∣ (r : ℤ) - cornerBase c s) ↔
      ∃ j : ℕ, cornerShift c s j = r := by
  constructor
  · rintro ⟨hlt, k, hk⟩
    have hd : (0 : ℤ) < c.divisor := by exact_mod_cast c.divisor_pos
    have hkpos : 0 < k := by nlinarith
    have hkcast : ((k - 1).toNat + 1 : ℕ) = k := by
      rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (by omega)]
      ring
    refine ⟨(k - 1).toNat, ?_⟩
    dsimp only [cornerShift]
    rw [hkcast]
    linarith
  · rintro ⟨j, hj⟩
    rw [← hj]
    constructor
    · dsimp only [cornerShift]
      have hd : (0 : ℤ) < c.divisor := by exact_mod_cast c.divisor_pos
      have hjpos : (0 : ℤ) < (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
      exact lt_add_of_pos_right _ (mul_pos hd hjpos)
    · simp only [cornerShift, add_sub_cancel_left]
      exact dvd_mul_right _ _

/-- On the `j+1`-st corner shift, the real-power weight equals the original
geometric denominator exactly.
-/
theorem cornerPhaseWeight_cornerShift {D W ℓ : ℕ} {B : ℝ} (hB : 0 < B)
    (c : SubwindowCorner D W ℓ) (s : ℤ) (j : ℕ) :
    cornerPhaseWeight B c s (cornerShift c s j).toNat = 1 / B ^ (j + 1) := by
  have hshift : ((cornerShift c s j).toNat : ℤ) = cornerShift c s j :=
    Int.toNat_of_nonneg (by linarith [cornerShift_pos c s j])
  have hsupp := (cornerPhaseWeight_support_iff c s (cornerShift c s j).toNat).mpr
    ⟨j, hshift.symm⟩
  rw [cornerPhaseWeight, if_pos hsupp]
  have hcast : ((cornerShift c s j).toNat : ℝ) =
      (cornerBase c s : ℝ) + (c.divisor : ℝ) * (j + 1 : ℕ) := by
    exact_mod_cast hshift
  have hd : (c.divisor : ℝ) ≠ 0 := by exact_mod_cast c.divisor_pos.ne'
  have hexp : ((cornerBase c s : ℝ) - ((cornerShift c s j).toNat : ℝ)) / c.divisor =
      -((j + 1 : ℕ) : ℝ) := by rw [hcast]; field_simp; ring
  rw [hexp, Real.rpow_neg hB.le, Real.rpow_natCast, one_div]

/-- A corner's congruence condition is equivalent to `d | r+s`, independently
of its block index.
-/
theorem cornerBase_dvd_iff {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ) (s : ℤ) (r : ℕ) :
    (c.divisor : ℤ) ∣ (r : ℤ) - cornerBase c s ↔
      (c.divisor : ℤ) ∣ (r : ℤ) + s := by
  have hbase : (c.divisor : ℤ) ∣ s + cornerBase c s := by
    simpa only [cornerBase, add_assoc] using
      dvd_add (dvd_add_residueLift c.divisor s)
        (dvd_mul_right (c.divisor : ℤ) (ℓ * c.block : ℕ))
  constructor
  · intro h
    have hsum := dvd_add h hbase
    have heq : (r : ℤ) - cornerBase c s + (s + cornerBase c s) = (r : ℤ) + s := by
      ring
    rwa [heq] at hsum
  · intro h
    have hsub := dvd_sub h hbase
    have heq : (r : ℤ) + s - (s + cornerBase c s) = (r : ℤ) - cornerBase c s := by
      ring
    rwa [heq] at hsub

/-- The exact real-power factorization of one far corner weight.
-/
theorem cornerPhaseWeight_tail {D W ℓ : ℕ} {B : ℝ} (hB : 0 < B) (hℓ : 1 ≤ ℓ)
    (c : SubwindowCorner D W ℓ) (s : ℤ) (r : ℕ) (hr : W ≤ r) :
    cornerPhaseWeight B c s r =
      if (c.divisor : ℤ) ∣ (r : ℤ) + s then
        B ^ (-(((r : ℤ) + s : ℤ) : ℝ) / c.divisor) *
          B ^ (((s + residueLift c.divisor s : ℤ) : ℝ) / c.divisor) *
          (B ^ ℓ) ^ c.block
      else 0 := by
  have hbase : cornerBase c s < (r : ℤ) :=
    (cornerBase_lt_window hℓ c s).trans_le (by exact_mod_cast hr)
  simp only [cornerPhaseWeight, hbase, true_and, cornerBase_dvd_iff]
  split_ifs
  · rw [← Real.rpow_natCast, ← Real.rpow_natCast B ℓ, ← Real.rpow_mul hB.le,
      ← Real.rpow_add hB, ← Real.rpow_add hB]
    congr 1
    dsimp only [cornerBase]
    push_cast
    have hd : (c.divisor : ℝ) ≠ 0 := by exact_mod_cast c.divisor_pos.ne'
    field_simp [hd]
    ring
  · rfl

/-- Beyond the horizon, the coefficient is the finite divisor sum involving
exactly the positional polynomials from the resonance condition.
-/
theorem subwindowPhaseCoefficient_tail {D W ℓ : ℕ} {B : ℕ} (hB : 0 < B)
    (hℓ : 1 ≤ ℓ) (s : ℤ) (a : SubwindowCorner D W ℓ → ℤ) (r : ℕ) (hr : W ≤ r) :
    subwindowPhaseCoefficient (B : ℝ) s a r =
      ∑ d : Fin D, if (d.val + 1 : ℤ) ∣ (r : ℤ) + s then
        (B : ℝ) ^ (-(((r : ℤ) + s : ℤ) : ℝ) / (d.val + 1 : ℕ)) *
          subwindowPhaseLeading B s a d else 0 := by
  unfold subwindowPhaseCoefficient
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro d _
  simp only [cornerPhaseWeight_tail (B := (B : ℝ)) (by exact_mod_cast hB) hℓ _ s r hr,
    SubwindowCorner.divisor, SubwindowCorner.block, Nat.cast_add, Nat.cast_one]
  by_cases hd : (d.val : ℤ) + 1 ∣ (r : ℤ) + s
  · simp only [hd, if_true, subwindowPhaseLeading, subwindowPhasePolynomial, Int.cast_sum,
      Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro t _
    ring
  · simp [hd]

end LambertDigits.Averages
