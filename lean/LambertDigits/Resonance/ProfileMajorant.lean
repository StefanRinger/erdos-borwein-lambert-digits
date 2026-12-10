import LambertDigits.Resonance.ProfileCounts

/-! # A multiplicative majorant preserving the active set -/

noncomputable section
open Filter Finset
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice
open LambertDigits.Normality.Divergence
open LambertDigits.Profiles.Adaptive

variable {a : ℕ}

/-- Weight only active primes. Inactive primes of valuation one retain local factor one. -/
def doubled (d : MStarDataDiv a) : MStarDataDiv (2 * a) where
  two_le_a := by have := d.two_le_a; omega
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  P₀ := d.P₀
  P₀_prime := d.P₀_prime
  P₀_disjoint := d.P₀_disjoint
  G := fun p v => (if p ∈ d.P₀ then 2 ^ v else 1) * d.G p v
  H := d.H
  G_zero := by
    intro p hp hS
    simp [d.G_zero p hp hS]
  G_one_active := by
    intro p hp
    simp [hp, d.G_one_active p hp]
  G_one_inactive := by
    intro p hp hS hP
    simp [hP, d.G_one_inactive p hp hS hP]
  H_zero := d.H_zero
  K := 2 * d.K
  two_le_K := by linarith [d.two_le_K]
  C := d.C
  one_le_C := d.one_le_C
  G_growth := by
    intro p hp hS v
    rw [Nat.cast_mul, mul_pow]
    refine mul_le_mul ?_ (d.G_growth p hp hS v) (Nat.cast_nonneg _) (by positivity)
    by_cases hP : p ∈ d.P₀
    · simp [hP]
    · simp only [ite_eq_right hP, Nat.cast_one]
      exact one_le_pow₀ (by norm_num)
  H_growth := by
    intro p hp v
    refine (d.H_growth p hp v).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · exact pow_le_pow_left₀ (by linarith [d.two_le_K]) (by linarith [d.two_le_K]) _
    · linarith [d.one_le_C p hp]
  κ₀ := d.κ₀
  κ₀_pos := d.κ₀_pos
  active_divergence := d.active_divergence

theorem doubled_coeff (d : MStarDataDiv a) (n : ℕ) :
    ((doubled d).coeff n : ℝ) = (2 : ℝ) ^ totalCount d.P₀ n * (d.coeff n : ℝ) := by
  have hfilter : (n.factorization.support \ d.S₀).filter (fun p => p ∈ d.P₀) =
      n.primeFactors.filter (fun p => p ∈ d.P₀) := by
    ext p
    rw [Nat.support_factorization]
    rw [mem_filter, mem_filter]
    exact ⟨fun h => ⟨(Finset.mem_sdiff.mp h.1).1, h.2⟩,
      fun h => ⟨Finset.mem_sdiff.mpr ⟨h.1, d.P₀_disjoint p h.2⟩, h.2⟩⟩
  simp only [MStarDataDiv.coeff, doubled, Int.cast_mul, Int.cast_prod,
    Int.cast_natCast, Nat.cast_mul, apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one]
  rw [prod_mul_distrib, ← prod_filter, prod_pow_eq_pow_sum, hfilter, totalCount]
  ring

/-- A pointwise bound by a genuine member of the multiplicative class. -/
def DominatedBy {b : ℕ} (d : MStarDataDiv b) (u : ℕ → ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → |(u n : ℝ)| ≤ C * |(d.coeff n : ℝ)|

theorem dominated_of_count (d : MStarDataDiv a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    {Q : Set ℕ} (hQ : Q ⊆ d.P₀) {f : ℕ → ℕ} (hf : IsCountOn Q f)
    {ψ : ℕ → ℤ} {N : ℕ} {b Γ : ℝ} {s : ℕ → ℝ} (hψ : ProfileClass ψ N b Γ s) :
    DominatedBy (doubled d) (fun n => ψ (f n) * g n) := by
  obtain ⟨C, hC, hbound⟩ := hψ.exponentialGrowth
  refine ⟨C, hC, ?_⟩
  intro n hn
  dsimp only
  rw [hg n hn, doubled_coeff, Int.cast_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ totalCount d.P₀ n), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (hbound (f n)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hf.le_totalCount hQ n)) hC.le)

end LambertDigits.Resonance.Lattice
