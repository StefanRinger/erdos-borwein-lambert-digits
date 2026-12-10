import LambertDigits.Foundations.Canonical.Pisot_Geometry.ApproximationAssembly
import LambertDigits.Pisot.Parry.Digits

/-! # The actual greedy orbit and the Pisot stable past

The existing trace identity is combined with the proved greedy digit series.
The stable remainder is uniformly bounded, and deleting all but the last
`L` digits has an exponentially small error. This module does not import
any general-matrix spectral theory or assume a normality equivalence.
-/

noncomputable section

open Filter Finset MeasureTheory LambertDigits.Pisot.Geometry
open scoped Topology Matrix

namespace LambertDigits.Pisot.Parry

/-- Every finite real linear combination of the stable kernels stays in
the same hyperplane. -/
theorem linearForm_stable_sum_eq_zero {β : ℝ} (hβ : IsPisot β)
    (ℓ : (Fin (pisotDegree β) → ℝ) →ₗ[ℝ] ℝ)
    (hℓ : ∀ m : ℕ, ℓ (pisotStableSums hβ m) = 0)
    (t : Finset ℕ) (c : ℕ → ℝ) :
    ℓ (∑ j ∈ t, c j • pisotStableSums hβ j) = 0 := by
  simp only [map_sum, map_smul, hℓ, smul_zero, sum_const_zero]

/-- The existing summable kernel gives a uniform norm bound for every
finite stable combination with uniformly bounded coefficients. -/
theorem norm_stable_sum_le {β : ℝ} (hβ : IsPisot β)
    (t : Finset ℕ) (c : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ j ∈ t, |c j| ≤ M) :
    ‖∑ j ∈ t, c j • pisotStableSums hβ j‖ ≤
      M * ∑' j : ℕ, ‖pisotStableSums hβ j‖ := by
  calc
    _ ≤ ∑ j ∈ t, ‖c j • pisotStableSums hβ j‖ := norm_sum_le _ _
    _ = ∑ j ∈ t, |c j| * ‖pisotStableSums hβ j‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j ∈ t, M * ‖pisotStableSums hβ j‖ := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (hc j hj) (norm_nonneg _)
    _ = M * ∑ j ∈ t, ‖pisotStableSums hβ j‖ := by rw [mul_sum]
    _ ≤ M * ∑' j : ℕ, ‖pisotStableSums hβ j‖ :=
      mul_le_mul_of_nonneg_left
        ((pisotStableSums_norm_summable hβ).sum_le_tsum t
          (fun j _ => norm_nonneg _)) hM

/-- One exponential tail bound works for every finite digit window. This
uses the already proved exponential decay of the actual stable kernels. -/
theorem exists_uniform_stable_tail_bound {β : ℝ} (hβ : IsPisot β) :
    ∃ C : ℝ, 0 < C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ (t : Finset ℕ) (c : ℕ → ℝ) (M : ℝ) (L : ℕ),
        0 ≤ M → (∀ j ∈ t, |c j| ≤ M) →
          ‖∑ j ∈ t, c j • pisotStableSums hβ (L + j)‖ ≤ M * C * ρ ^ L := by
  obtain ⟨C₀, hC₀, ρ, hρ, hρ₁, hdecay⟩ := pisotStableSums_exponential_decay hβ
  refine ⟨C₀ / (1 - ρ), div_pos hC₀ (sub_pos.mpr hρ₁),
    ρ, hρ, hρ₁, ?_⟩
  intro t c M L hM hc
  have hA : 0 ≤ M * C₀ * ρ ^ L := by positivity
  calc
    _ ≤ ∑ j ∈ t, ‖c j • pisotStableSums hβ (L + j)‖ := norm_sum_le _ _
    _ = ∑ j ∈ t, |c j| * ‖pisotStableSums hβ (L + j)‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j ∈ t, (M * C₀ * ρ ^ L) * ρ ^ j := by
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ M * (C₀ * ρ ^ (L + j)) :=
          mul_le_mul (hc j hj) (hdecay (L + j)) (norm_nonneg _) hM
        _ = _ := by rw [pow_add]; ring
    _ = (M * C₀ * ρ ^ L) * ∑ j ∈ t, ρ ^ j := by rw [mul_sum]
    _ ≤ (M * C₀ * ρ ^ L) * ∑' j : ℕ, ρ ^ j :=
      mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hρ.le hρ₁).sum_le_tsum t
          (fun j _ => pow_nonneg hρ.le j)) hA
    _ = M * (C₀ / (1 - ρ)) * ρ ^ L := by
      rw [tsum_geometric_of_lt_one hρ.le hρ₁]
      simp only [div_eq_mul_inv]
      ring

/-- The actual bounded stable correction, with the project's zero-based
greedy digits. It is the finite past term of the existing trace identity. -/
def greedyStablePast {β : ℝ} (hβ : IsPisot β) (x : ℝ) (n : ℕ) :
    Fin (pisotDegree β) → ℝ :=
  -∑ j ∈ Finset.range n,
    (greedyDigit β x (n - j - 1) : ℝ) • pisotStableSums hβ j

/-- The bridge between greedy iteration and ordinary powers is a theorem
about the existing trace identity and the actual digit series. -/
theorem torusPowerOrbit_eq_greedyStablePast {β x : ℝ} (hβ : IsPisot β)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    torusPowerOrbit β x (pisotDegree β) n =
      torusQuotient (((betaMap β)^[n] x) • powerVector (pisotDegree β) β +
        greedyStablePast hβ x n) := by
  let d : ℕ → ℤ := fun m => (greedyDigit β x (m - 1) : ℤ)
  have hs : HasSum (fun m : ℕ => (d (m + 1) : ℝ) / β ^ (m + 1)) x := by
    simpa [d] using hasSum_greedyDigit hβ.1 hx
  have ht : (∑' j : ℕ, ((d (n + j + 1) : ℝ) / β ^ (j + 1)) •
      powerVector (pisotDegree β) β) =
        ((betaMap β)^[n] x) • powerVector (pisotDegree β) β := by
    simpa [d] using
      ((hasSum_greedyDigit_shift hβ.1 hx n).smul_const
        (powerVector (pisotDegree β) β)).tsum_eq
  rw [pisot_bilateral_identity_of_hasSum hβ d hs n, ht]
  simp only [d, Int.cast_natCast, greedyStablePast, sub_eq_add_neg]
  rfl

theorem linearForm_greedyStablePast_eq_zero {β : ℝ} (hβ : IsPisot β)
    (ℓ : (Fin (pisotDegree β) → ℝ) →ₗ[ℝ] ℝ)
    (hℓ : ∀ m : ℕ, ℓ (pisotStableSums hβ m) = 0) (x : ℝ) (n : ℕ) :
    ℓ (greedyStablePast hβ x n) = 0 := by
  rw [greedyStablePast, map_neg, linearForm_stable_sum_eq_zero hβ ℓ hℓ, neg_zero]

theorem norm_greedyStablePast_le {β x : ℝ} (hβ : IsPisot β)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ‖greedyStablePast hβ x n‖ ≤
      (⌊β⌋₊ : ℝ) * ∑' j : ℕ, ‖pisotStableSums hβ j‖ := by
  rw [greedyStablePast, norm_neg]
  apply norm_stable_sum_le hβ _ _ (Nat.cast_nonneg _)
  intro j _
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast greedyDigit_le_floor (le_trans zero_le_one hβ.1.le) hx (n - j - 1)

/-- Erasing the original part of the past gives an exponentially small error,
uniformly over every genuine greedy expansion and every observation time. -/
theorem exists_greedyStablePast_window_bound {β : ℝ} (hβ : IsPisot β) :
    ∃ C : ℝ, 0 < C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → ∀ n L : ℕ, L ≤ n →
        ‖greedyStablePast hβ x n -
          (-∑ j ∈ Finset.range L,
            (greedyDigit β x (n - j - 1) : ℝ) • pisotStableSums hβ j)‖ ≤
          C * ρ ^ L := by
  obtain ⟨C, hC, ρ, hρ, hρ₁, htail⟩ := exists_uniform_stable_tail_bound hβ
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ.1
  refine ⟨β * C, mul_pos hβ0 hC, ρ, hρ, hρ₁, ?_⟩
  intro x hx n L hLn
  let f : ℕ → Fin (pisotDegree β) → ℝ := fun j =>
    (greedyDigit β x (n - j - 1) : ℝ) • pisotStableSums hβ j
  have hsum : (∑ j ∈ Finset.range n, f j) =
      (∑ j ∈ Finset.range L, f j) + ∑ j ∈ Finset.range (n - L), f (L + j) := by
    have he : n = L + (n - L) := (Nat.add_sub_of_le hLn).symm
    conv_lhs => rw [he]
    rw [Finset.sum_range_add]
  have heq : greedyStablePast hβ x n - (-∑ j ∈ Finset.range L, f j) =
      -∑ j ∈ Finset.range (n - L), f (L + j) := by
    change -(∑ j ∈ Finset.range n, f j) - _ = _
    rw [hsum]
    abel
  change ‖greedyStablePast hβ x n - (-∑ j ∈ Finset.range L, f j)‖ ≤ _
  rw [heq, norm_neg]
  apply htail (Finset.range (n - L))
    (fun j => (greedyDigit β x (n - (L + j) - 1) : ℝ)) β L hβ0.le
  intro j _
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have hd : (greedyDigit β x (n - (L + j) - 1) : ℝ) ≤ (⌊β⌋₊ : ℝ) := by
    exact_mod_cast greedyDigit_le_floor hβ0.le hx (n - (L + j) - 1)
  exact hd.trans (Nat.floor_le hβ0.le)

/-- The short past obtained from the shifted starting point uses exactly
the last `L` digits of the original expansion. -/
theorem greedyStablePast_shift {β : ℝ} (hβ : IsPisot β) (x : ℝ)
    (n L : ℕ) (hLn : L ≤ n) :
    greedyStablePast hβ ((betaMap β)^[n - L] x) L =
      -∑ j ∈ Finset.range L,
        (greedyDigit β x (n - j - 1) : ℝ) • pisotStableSums hβ j := by
  unfold greedyStablePast
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [greedyDigit_iterate]
  have hjL := Finset.mem_range.mp hj
  have he : L - j - 1 + (n - L) = n - j - 1 := by omega
  rw [he]

/-- A convenient M3 approximation: after an `L`-step shift only the
continuous map `y ↦ π (β^L y u)` remains, with a uniform exponentially
small error. It avoids any regularity claim about finite digit windows. -/
theorem exists_greedyPower_window_approx {β : ℝ} (hβ : IsPisot β) :
    ∃ C : ℝ, 0 < C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → ∀ n L : ℕ, L ≤ n →
        dist (torusPowerOrbit β x (pisotDegree β) n)
          (torusPowerOrbit β ((betaMap β)^[n - L] x) (pisotDegree β) L) ≤
          C * ρ ^ L := by
  obtain ⟨C, hC, ρ, hρ, hρ₁, hwindow⟩ := exists_greedyStablePast_window_bound hβ
  refine ⟨C, hC, ρ, hρ, hρ₁, ?_⟩
  intro x hx n L hLn
  have hy := betaMap_iterate_mem_Icc β hx (n - L)
  have hiter : (betaMap β)^[L] ((betaMap β)^[n - L] x) = (betaMap β)^[n] x := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hLn]
  rw [torusPowerOrbit_eq_greedyStablePast hβ hx n,
    torusPowerOrbit_eq_greedyStablePast hβ hy L, hiter,
    greedyStablePast_shift hβ x n L hLn]
  calc
    _ ≤ ‖(((betaMap β)^[n] x) • powerVector (pisotDegree β) β +
        greedyStablePast hβ x n) -
        (((betaMap β)^[n] x) • powerVector (pisotDegree β) β +
          (-∑ j ∈ Finset.range L,
            (greedyDigit β x (n - j - 1) : ℝ) • pisotStableSums hβ j))‖ :=
      torusClass_dist_le_norm _ _
    _ = ‖greedyStablePast hβ x n -
        (-∑ j ∈ Finset.range L,
          (greedyDigit β x (n - j - 1) : ℝ) • pisotStableSums hβ j)‖ := by
      congr 1
      abel
    _ ≤ C * ρ ^ L := hwindow x hx n L hLn

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.linearForm_stable_sum_eq_zero
#print axioms LambertDigits.Pisot.Parry.norm_stable_sum_le
#print axioms LambertDigits.Pisot.Parry.exists_uniform_stable_tail_bound
#print axioms LambertDigits.Pisot.Parry.torusPowerOrbit_eq_greedyStablePast
#print axioms LambertDigits.Pisot.Parry.exists_greedyPower_window_approx
