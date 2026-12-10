import LambertDigits.MultiValue.Model.Class
import LambertDigits.Normality.Divergence.ZeroSupportFormula

/-! # Natural support density for several active values

The support argument uses only the fact that
the first ordinary local values are nonzero. We replace those first
active values by two and apply the existing support theorem to this
one-value datum. Every local zero set is preserved, including all
exceptional factors and every higher prime power.
-/

noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators

namespace LambertDigits.MultiValue.Model

/-- support proportions depend only on zero sets on
positive indices.
-/
theorem supportProportion_congr_nonzero {g h : ℕ → ℤ}
    (hgh : ∀ n : ℕ, 0 < n → (g n ≠ 0 ↔ h n ≠ 0)) (N : ℕ) :
    LambertDigits.Resonance.ZeroBlocks.supportProportion g N = LambertDigits.Resonance.ZeroBlocks.supportProportion h N := by
  classical
  have hf : (Ioc 0 N).filter (fun n => g n ≠ 0) =
      (Ioc 0 N).filter (fun n => h n ≠ 0) := by
    apply filter_congr
    intro n hn
    exact hgh n (mem_Ioc.mp hn).1
  simp only [LambertDigits.Resonance.ZeroBlocks.supportProportion, hf]

/-- the representation-independent support density is
unchanged when the zero set on positive indices is unchanged.
-/
theorem supportDensity_congr_nonzero {g h : ℕ → ℤ}
    (hgh : ∀ n : ℕ, 0 < n → (g n ≠ 0 ↔ h n ≠ 0)) :
    LambertDigits.Resonance.ZeroBlocks.supportDensity g = LambertDigits.Resonance.ZeroBlocks.supportDensity h := by
  unfold LambertDigits.Resonance.ZeroBlocks.supportDensity
  congr 1
  funext N
  exact supportProportion_congr_nonzero hgh N

namespace MultiValueData

variable {r : ℕ} {a : Fin r → ℕ} (d : MultiValueData a)

/-- replace just the first active local values by two.
This changes their magnitudes but preserves every local zero set.
-/
def supportG (p v : ℕ) : ℕ :=
  if v = 1 ∧ p ∈ d.P₀ then 2 else d.G p v

/-- the ordinary local zero set is preserved exactly.
-/
theorem supportG_ne_zero_iff (p v : ℕ) :
    d.supportG p v ≠ 0 ↔ d.G p v ≠ 0 := by
  by_cases h : v = 1 ∧ p ∈ d.P₀
  · obtain ⟨rfl, b, hb⟩ := h
    have ha : a b ≠ 0 := by have := d.two_le_value b; omega
    simp [supportG, show p ∈ d.P₀ from ⟨b, hb⟩, d.G_one_active b p hb, ha]
  · simp [supportG, h]

/-- a one-value datum with exactly the same support.
Its reciprocal mass, exceptional data and growth witnesses are unchanged.
-/
def supportModel : LambertDigits.Normality.Divergence.MStarDataDiv 2 where
  two_le_a := le_rfl
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  P₀ := d.P₀
  P₀_prime := d.P₀_prime
  P₀_disjoint := d.P₀_disjoint
  G := d.supportG
  H := d.H
  G_zero := by
    intro p hp hS
    simpa [supportG] using d.G_zero p hp hS
  G_one_active := by
    intro p hp
    simp [supportG, hp]
  G_one_inactive := by
    intro p hp hS hP
    simpa [supportG, hP] using d.G_one_inactive p hp hS hP
  H_zero := d.H_zero
  K := d.K
  two_le_K := d.two_le_K
  C := d.C
  one_le_C := d.one_le_C
  G_growth := by
    intro p hp hS v
    by_cases h : v = 1 ∧ p ∈ d.P₀
    · obtain ⟨rfl, hP⟩ := h
      simpa [supportG, hP] using d.two_le_K
    · simpa [supportG, h] using d.G_growth p hp hS v
  H_growth := d.H_growth
  κ₀ := 1
  κ₀_pos := zero_lt_one
  active_divergence := d.active_divergence

/-- the combined local zero sets, including exceptional
factors, are identical to those of the support model.
-/
theorem supportModel_localFactor_ne_zero_iff (p v : ℕ) :
    d.supportModel.localFactor p v ≠ 0 ↔ d.localFactor p v ≠ 0 := by
  by_cases hp : p ∈ d.S₀
  · simp [LambertDigits.Normality.Divergence.MStarDataDiv.localFactor, localFactor, supportModel, hp]
  · simpa [LambertDigits.Normality.Divergence.MStarDataDiv.localFactor, localFactor,
      supportModel, hp] using d.supportG_ne_zero_iff p v

/-- the support model preserves the coefficient zero set
at every index, so no support density is imposed as a hypothesis.
-/
theorem supportModel_coeff_ne_zero_iff (n : ℕ) :
    d.supportModel.coeff n ≠ 0 ↔ d.coeff n ≠ 0 := by
  change
    (∏ p ∈ d.S₀, d.H p (n.factorization p)) *
        (∏ p ∈ n.factorization.support \ d.S₀,
          (d.supportG p (n.factorization p) : ℤ)) ≠ 0 ↔
      (∏ p ∈ d.S₀, d.H p (n.factorization p)) *
        (∏ p ∈ n.factorization.support \ d.S₀,
          (d.G p (n.factorization p) : ℤ)) ≠ 0
  simp only [mul_ne_zero_iff, Finset.prod_ne_zero_iff, ne_eq, Nat.cast_eq_zero]
  simp only [← ne_eq, supportG_ne_zero_iff]

/-- the literal local factor of the support Euler product.
-/
def localSupportFactor (p : ℕ) : ℝ :=
  (1 - (p : ℝ)⁻¹) *
    ∑' v : ℕ, if d.localFactor p v ≠ 0 then ((p : ℝ)⁻¹) ^ v else 0

/-- the support Euler product over rational primes.
-/
def eulerSupportDensity : ℝ :=
  ∏' p : Nat.Primes, d.localSupportFactor (p : ℕ)

/-- the support model preserves each literal Euler factor.
-/
@[simp] theorem supportModel_localSupportFactor (p : ℕ) :
    LambertDigits.Normality.Divergence.localSupportFactor d.supportModel p = d.localSupportFactor p := by
  simp only [LambertDigits.Normality.Divergence.localSupportFactor, localSupportFactor,
    supportModel_localFactor_ne_zero_iff]

/-- the support model preserves the complete Euler product.
-/
@[simp] theorem supportModel_eulerSupportDensity :
    LambertDigits.Normality.Divergence.eulerSupportDensity d.supportModel = d.eulerSupportDensity := by
  simp only [LambertDigits.Normality.Divergence.eulerSupportDensity, eulerSupportDensity,
    supportModel_localSupportFactor]

/-- the local support factor is strictly positive.
-/
theorem localSupportFactor_pos {p : ℕ} (hp : Nat.Prime p) :
    0 < d.localSupportFactor p := by
  rw [← d.supportModel_localSupportFactor p]
  exact LambertDigits.Normality.Divergence.localSupportFactor_pos d.supportModel hp

/-- the local support factor is at most one.
-/
theorem localSupportFactor_le_one {p : ℕ} (hp : Nat.Prime p) :
    d.localSupportFactor p ≤ 1 := by
  rw [← d.supportModel_localSupportFactor p]
  exact LambertDigits.Normality.Divergence.localSupportFactor_le_one d.supportModel hp

/-- the literal support Euler product converges.
-/
theorem supportEuler_hasProd :
    HasProd (fun p : Nat.Primes => d.localSupportFactor (p : ℕ))
      d.eulerSupportDensity := by
  have h := (LambertDigits.Normality.Divergence.supportEuler_hasProd d.supportModel).multipliable.hasProd
  simpa only [eulerSupportDensity, supportModel_localSupportFactor] using h

/-- the support Euler product is strictly positive.
-/
theorem eulerSupportDensity_pos : 0 < d.eulerSupportDensity := by
  rw [← d.supportModel_eulerSupportDensity]
  exact LambertDigits.Normality.Divergence.eulerSupportDensity_pos d.supportModel

/-- the support Euler product is at most one.
-/
theorem eulerSupportDensity_le_one : d.eulerSupportDensity ≤ 1 := by
  rw [← d.supportModel_eulerSupportDensity]
  exact LambertDigits.Normality.Divergence.eulerSupportDensity_le_one d.supportModel

end MultiValueData

/-- Support assertion: the genuine
support density equals the Euler product of the original local factors.
-/
theorem supportDensity_eq_euler {r : ℕ} {a : Fin r → ℕ} {g : ℕ → ℤ}
    (d : MultiValueData a) (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    LambertDigits.Resonance.ZeroBlocks.supportDensity g = d.eulerSupportDensity := by
  calc
    LambertDigits.Resonance.ZeroBlocks.supportDensity g =
        LambertDigits.Resonance.ZeroBlocks.supportDensity d.supportModel.coeff := by
      apply supportDensity_congr_nonzero
      intro n hn
      rw [hg n hn]
      exact (d.supportModel_coeff_ne_zero_iff n).symm
    _ = LambertDigits.Normality.Divergence.eulerSupportDensity d.supportModel :=
      LambertDigits.Normality.Divergence.supportDensity_eq_euler d.supportModel (fun _ _ => rfl)
    _ = d.eulerSupportDensity := d.supportModel_eulerSupportDensity

/-- Support assertion: the support has
a natural density, not merely a lower natural density.
-/
theorem supportProportion_tendsto {r : ℕ} {a : Fin r → ℕ} {g : ℕ → ℤ}
    (hg : IsMultiValue a g) :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.supportProportion g) atTop
      (𝓝 (LambertDigits.Resonance.ZeroBlocks.supportDensity g)) := by
  obtain ⟨d, hd⟩ := hg
  have he : ∀ n : ℕ, 0 < n → (g n ≠ 0 ↔ d.supportModel.coeff n ≠ 0) := by
    intro n hn
    rw [hd n hn]
    exact (d.supportModel_coeff_ne_zero_iff n).symm
  have hp : LambertDigits.Resonance.ZeroBlocks.supportProportion g =
      LambertDigits.Resonance.ZeroBlocks.supportProportion d.supportModel.coeff :=
    funext (supportProportion_congr_nonzero he)
  rw [hp, supportDensity_congr_nonzero he]
  exact LambertDigits.Normality.Divergence.supportProportion_tendsto_of_isMStar
    ⟨d.supportModel, fun _ _ => rfl⟩

/-- Support assertion: every multi-value
coefficient sequence has strictly positive natural support density.
-/
theorem supportDensity_pos {r : ℕ} {a : Fin r → ℕ} {g : ℕ → ℤ}
    (hg : IsMultiValue a g) : 0 < LambertDigits.Resonance.ZeroBlocks.supportDensity g := by
  obtain ⟨d, hd⟩ := hg
  rw [supportDensity_eq_euler d hd]
  exact d.eulerSupportDensity_pos

/-- full support gives support density one. This includes
the ideal-divisor coefficients used later.
-/
theorem supportDensity_eq_one_of_nonzero {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n ≠ 0) :
    LambertDigits.Resonance.ZeroBlocks.supportDensity g = 1 :=
  LambertDigits.Resonance.ZeroBlocks.supportDensity_eq_one_of_nonzero hg

end LambertDigits.MultiValue.Model
