import LambertDigits.Thin.SparseSecondArithmetic

/-! # The third and fourth individual probabilities in Lemma

The σ bound is first proved for fixed N and then averaged over the first
sample. The error terms retain their finite cutoffs.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

/-- The third estimate, with a general valid upper endpoint X for N′+i.
In the paper it is used with X equal to twice the construction endpoint. -/
theorem sparseProbability_next_shift_divisibility_le {a b M z T X : ℕ}
    (ha : 0 < a) (hM : 0 < M) (hT : 0 < T) (i : ℤ)
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
      ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
        0 < sparseNextPosition M (smallPrimeProduct z)
          (sparseInitialPosition b M z w) σ t' + i ∧
        sparseNextPosition M (smallPrimeProduct z)
          (sparseInitialPosition b M z w) σ t' + i ≤ (X : ℤ)) :
    sparseProbability b M z T (fun _ N' => (a : ℤ) ∣ N' + i) ≤
      (if (Nat.gcd (Nat.gcd a b) M : ℤ) ∣ i then 1 else 0) *
        (Nat.gcd (Nat.gcd a b) M : ℝ) * (smallPrimeWeight z a) ^ 2 / a +
          (if a ≤ X then (1 : ℝ) / T else 0) := by
  let g := Nat.gcd a M
  let g₂ := Nat.gcd a (M * smallPrimeProduct z)
  let d := Nat.gcd g b
  let χ : ℝ := if (d : ℤ) ∣ i then 1 else 0
  let R : ℝ := χ * (d : ℝ) * smallPrimeWeight z g / g
  let ε : ℝ := if a ≤ X then (1 : ℝ) / T else 0
  have hg : 0 < g := Nat.gcd_pos_of_pos_left M ha
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hχ : 0 ≤ χ := by dsimp [χ]; split_ifs <;> norm_num
  have hψg : 0 ≤ smallPrimeWeight z g := zero_le_one.trans (one_le_smallPrimeWeight z g)
  have hψa : 0 ≤ smallPrimeWeight z a := zero_le_one.trans (one_le_smallPrimeWeight z a)
  have hR : 0 ≤ R := div_nonneg (mul_nonneg (mul_nonneg hχ (Nat.cast_nonneg d)) hψg) hgR.le
  have hinitial : sparseInitialProbability b M z T (fun N => (g : ℤ) ∣ N + i) ≤ R :=
    sparseInitial_common_divisor_proportion_le hM hT hg (Nat.gcd_dvd_right a M) i
  have hcompat : sparseCompatibilityMean b M z T g₂ i ≤ R * excessCoordinateLoss a M z :=
    (sparseCompatibilityMean_le_initial ha hM i).trans
      (mul_le_mul_of_nonneg_right hinitial (excessCoordinateLoss_nonneg a M z))
  have hgain : (g₂ : ℝ) * excessCoordinateLoss a M z ≤ (g : ℝ) * smallPrimeWeight z a :=
    gcd_mul_coordinateLoss_le ha hM
  have hψ : smallPrimeWeight z g ≤ smallPrimeWeight z a :=
    smallPrimeWeight_mono_of_dvd (Nat.gcd_dvd_left a M)
  have hd : d = Nat.gcd (Nat.gcd a b) M := Nat.gcd_right_comm a M b
  calc
    _ ≤ sparseCompatibilityMean b M z T g₂ i * (g₂ : ℝ) / a + ε :=
      sparse_next_event_le_compatibility_mean ha hM hT i hcoords
    _ ≤ (R * excessCoordinateLoss a M z) * (g₂ : ℝ) / a + ε :=
      add_le_add
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcompat (Nat.cast_nonneg g₂)) haR.le) le_rfl
    _ = R * ((g₂ : ℝ) * excessCoordinateLoss a M z) / a + ε := by ring
    _ ≤ R * ((g : ℝ) * smallPrimeWeight z a) / a + ε :=
      add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgain hR) haR.le) le_rfl
    _ = χ * (d : ℝ) * smallPrimeWeight z g * smallPrimeWeight z a / a + ε := by
      dsimp only [R]
      field_simp
    _ ≤ χ * (d : ℝ) * smallPrimeWeight z a * smallPrimeWeight z a / a + ε :=
      add_le_add
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hψ (mul_nonneg hχ (Nat.cast_nonneg d))) hψa)
          haR.le) le_rfl
    _ = _ := by
      dsimp only [χ, ε]
      rw [hd]
      ring

private theorem finiteMean_eq_zero_of_values {α : Type*} (s : Finset α)
    (f : α → ℝ) (hf : ∀ x ∈ s, f x = 0) : finiteMean s f = 0 := by
  unfold finiteMean
  rw [sum_eq_zero hf, zero_div]

/-- For a rough quotient, the fourth estimate has no additional small-prime
loss from the conditional sigma choice. -/
theorem sparseProbability_next_divisibility_le_of_rough {a b M z T X : ℕ}
    (ha : 0 < a) (hM : 0 < M) (hT : 0 < T)
    (hrough : IsZRough z (a / Nat.gcd a M))
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
      ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
        0 < sparseNextPosition M (smallPrimeProduct z)
          (sparseInitialPosition b M z w) σ t' ∧
        sparseNextPosition M (smallPrimeProduct z)
          (sparseInitialPosition b M z w) σ t' ≤ (X : ℤ)) :
    sparseProbability b M z T (fun _ N' => (a : ℤ) ∣ N') ≤
      (Nat.gcd (Nat.gcd a b) M : ℝ) * smallPrimeWeight z a / a +
        (if a ≤ X then (1 : ℝ) / T else 0) := by
  let g := Nat.gcd a M
  let d := Nat.gcd g b
  let ε : ℝ := if a ≤ X then (1 : ℝ) / T else 0
  have hg : 0 < g := Nat.gcd_pos_of_pos_left M ha
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hg₂ : Nat.gcd a (M * smallPrimeProduct z) = g :=
    gcd_mul_smallPrimeProduct_of_rough ha hM hrough
  have hlast := sparse_next_event_le_compatibility_mean ha hM hT (0 : ℤ)
    (fun w hw σ hσ t' ht' => by simpa only [add_zero] using hcoords w hw σ hσ t' ht')
  simp only [add_zero, hg₂] at hlast
  rw [sparseCompatibilityMean_of_dvd hM (Nat.gcd_dvd_right a M)] at hlast
  have hinitial := sparseInitial_common_divisor_proportion_le (b := b) (z := z)
    hM hT hg (Nat.gcd_dvd_right a M) (0 : ℤ)
  simp only [dvd_zero, if_true, one_mul] at hinitial
  have hψ : smallPrimeWeight z g ≤ smallPrimeWeight z a :=
    smallPrimeWeight_mono_of_dvd (Nat.gcd_dvd_left a M)
  have hd : d = Nat.gcd (Nat.gcd a b) M := Nat.gcd_right_comm a M b
  calc
    _ ≤ sparseInitialProbability b M z T (fun N => (g : ℤ) ∣ N + 0) * (g : ℝ) / a + ε := hlast
    _ ≤ ((d : ℝ) * smallPrimeWeight z g / g) * (g : ℝ) / a + ε :=
      add_le_add
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hinitial hgR.le) haR.le) le_rfl
    _ = (d : ℝ) * smallPrimeWeight z g / a + ε := by field_simp
    _ ≤ (d : ℝ) * smallPrimeWeight z a / a + ε :=
      add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hψ (Nat.cast_nonneg d)) haR.le) le_rfl
    _ = _ := by rw [hd]

/-- The fourth single-element estimate, with its full roughness indicator. -/
theorem sparseProbability_next_divisibility_le {a b M z T X : ℕ}
    (ha : 0 < a) (hM : 0 < M) (hT : 0 < T)
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
      ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
        0 < sparseNextPosition M (smallPrimeProduct z)
          (sparseInitialPosition b M z w) σ t' ∧
        sparseNextPosition M (smallPrimeProduct z)
          (sparseInitialPosition b M z w) σ t' ≤ (X : ℤ)) :
    sparseProbability b M z T (fun _ N' => (a : ℤ) ∣ N') ≤
      (if IsZRough z (a / Nat.gcd a M) then 1 else 0) *
        ((Nat.gcd (Nat.gcd a b) M : ℝ) * smallPrimeWeight z a / a +
          (if a ≤ X then (1 : ℝ) / T else 0)) := by
  by_cases hrough : IsZRough z (a / Nat.gcd a M)
  · rw [if_pos hrough, one_mul]
    exact sparseProbability_next_divisibility_le_of_rough ha hM hT hrough hcoords
  · rw [if_neg hrough, zero_mul]
    apply le_of_eq
    apply finiteMean_eq_zero_of_values
    intro w hw
    apply finiteMean_eq_zero_of_values
    intro σ hσ
    apply finiteMean_eq_zero_of_values
    intro t' ht'
    dsimp only
    apply if_neg
    intro hdiv
    exact hrough (rough_div_gcd_of_dvd_sparseNextPosition ha hM hσ hdiv)

end LambertDigits.Thin

#print axioms LambertDigits.Thin.sparseProbability_next_shift_divisibility_le
#print axioms LambertDigits.Thin.sparseProbability_next_divisibility_le
