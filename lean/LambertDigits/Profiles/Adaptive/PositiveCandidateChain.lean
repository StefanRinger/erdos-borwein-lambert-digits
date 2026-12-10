import LambertDigits.Profiles.Adaptive.PositiveCandidateSource
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Arithmetic

/-! Selective profile-independent rough-candidate source bounds. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveCandidates
open LambertDigits.Foundations.Entropy
/-- Paper: prop:positive (Proposition F.32), actual cofactor roughness at the complete residue source.
-/
def framePrimes (D : ℕ) : Finset ℕ := (range (D+1)).filter Nat.Prime

/-- Paper: prop:positive (Proposition F.32), actual cofactor roughness at the complete residue source.
-/
theorem framePrimesPrime (D : ℕ) : ∀ p ∈ framePrimes D, p.Prime :=
  fun _ hp => (mem_filter.mp hp).2

/-- Paper: prop:positive (Proposition F.32), actual cofactor roughness at the complete residue source.
-/
theorem frameModulusDivD {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D) :
    frameworkModulus D/d = (LambertDigits.Arithmetic.Model.divisorModulus D/d)*(∏ p ∈ framePrimes D, p) := by
  obtain ⟨k, hk⟩ := LambertDigits.Arithmetic.Model.dvd_divisor_modulus (mem_Icc.mpr ⟨hd,hdD⟩)
  change (LambertDigits.Arithmetic.Model.divisorModulus D*(∏ p ∈ framePrimes D, p))/d = _
  rw [hk, Nat.mul_div_cancel_left _ hd, Nat.mul_assoc, Nat.mul_div_cancel_left _ hd]

/-- Paper: prop:positive (Proposition F.32), actual cofactor roughness at the complete residue source.
-/
theorem primeProductDvdFrameQuotient {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D) :
    (∏ p ∈ framePrimes D, p) ∣ frameworkModulus D/d := by
  rw [frameModulusDivD hd hdD]
  exact dvd_mul_left _ _

/-- Paper: prop:positive (Proposition F.32), actual cofactor roughness at the complete residue source.
-/
theorem frameQuotientPositive {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D) :
    0 < frameworkModulus D/d := by
  have hdQ : d ∣ frameworkModulus D :=
    dvd_mul_of_dvd_left (LambertDigits.Arithmetic.Model.dvd_divisor_modulus (mem_Icc.mpr ⟨hd,hdD⟩)) _
  exact Nat.div_pos (Nat.le_of_dvd (framework_modulus_pos D) hdQ) hd

/-- Paper: prop:positive (Proposition F.32), actual cofactor roughness at the complete residue source.
-/
theorem frameQuotientVariance {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D) (K : ℕ) :
    (∑ n ∈ range (frameworkModulus D/d),
      ((Roughness.roughProgressionCount (framePrimes D) (range K) 1 n : ℝ)-
        K*Roughness.rho (framePrimes D))^2)/(frameworkModulus D/d : ℕ) ≤
      K*Roughness.rho (framePrimes D) :=
  Roughness.chain_variance (frameQuotientPositive hd hdD) (framePrimes D)
    (framePrimesPrime D) (primeProductDvdFrameQuotient hd hdD) K

/-- Paper: prop:positive (Proposition F.32), actual cofactor roughness at the complete residue source.
-/
theorem actualSourceVariance {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (origin K : ℕ) :
    (∑ s ∈ range (frameworkModulus D),
      ((Roughness.roughProgressionCount (framePrimes D) (range K) 1
        (ceilingIndex d s+origin) : ℝ)-
        K*Roughness.rho (framePrimes D))^2)/(frameworkModulus D : ℝ) ≤
      K*Roughness.rho (framePrimes D) := by
  have hdQ : d ∣ frameworkModulus D :=
    dvd_mul_of_dvd_left (LambertDigits.Arithmetic.Model.dvd_divisor_modulus (mem_Icc.mpr ⟨hd,hdD⟩)) _
  have hmul : d*(frameworkModulus D/d) = frameworkModulus D := Nat.mul_div_cancel' hdQ
  simpa only [hmul] using roughCeilingVariance hd (frameQuotientPositive hd hdD)
    (framePrimes D) (framePrimesPrime D)
    (primeProductDvdFrameQuotient hd hdD) origin K

/-- Paper: prop:positive (Proposition F.32), actual cofactor roughness at the complete residue source.
-/
def cofactorChainCount (D d K origin s : ℕ) : ℕ :=
  Roughness.roughProgressionCount (framePrimes D) (range K) 1
    (ceilingIndex d s+origin)

/-- Paper: prop:positive (Proposition F.32), actual cofactor roughness at the complete residue source.
-/
theorem actualChainMean {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (origin K : ℕ) :
    (∑ s ∈ range (frameworkModulus D), (cofactorChainCount D d K origin s : ℝ))/
      (frameworkModulus D : ℝ) = (K : ℝ)*Roughness.rho (framePrimes D) := by
  have hdQ : d ∣ frameworkModulus D :=
    dvd_mul_of_dvd_left (LambertDigits.Arithmetic.Model.dvd_divisor_modulus (mem_Icc.mpr ⟨hd,hdD⟩)) _
  have hmul : d*(frameworkModulus D/d) = frameworkModulus D := Nat.mul_div_cancel' hdQ
  have hpq (p : ℕ) (hp : p ∈ framePrimes D) : p ∣ frameworkModulus D/d :=
    (dvd_prod_of_mem (fun p : ℕ => p) hp).trans (primeProductDvdFrameQuotient hd hdD)
  have hlaw := meanRoughCeilingLaw hd (frameQuotientPositive hd hdD)
    (framePrimes D) (range K) hpq origin (fun k => (k : ℝ))
  calc
    _ = (∑ n ∈ range (frameworkModulus D/d),
        (Roughness.roughProgressionCount (framePrimes D) (range K) 1 n : ℝ))/
        (frameworkModulus D/d : ℕ) := by simpa only [hmul, cofactorChainCount] using hlaw
    _ = _ := Roughness.chain_expectation (frameQuotientPositive hd hdD)
      (framePrimes D) (framePrimesPrime D)
      (primeProductDvdFrameQuotient hd hdD) K

/-- Paper: prop:positive (Proposition F.32), actual cofactor roughness at the complete residue source.
-/
theorem actualChainEmptyBound {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (origin : ℕ) {K : ℕ} (hK : 0 < K) :
    (((range (frameworkModulus D)).filter fun s => cofactorChainCount D d K origin s = 0).card : ℝ)/
      (frameworkModulus D : ℝ) ≤ 1/((K : ℝ)*Roughness.rho (framePrimes D)) := by
  let X : ℕ → ℝ := fun s => cofactorChainCount D d K origin s
  let m : ℝ := K*Roughness.rho (framePrimes D)
  have hm : 0 < m := mul_pos (by exact_mod_cast hK)
    (Roughness.rho_pos (framePrimes D) (framePrimesPrime D))
  have hvar : (∑ s ∈ range (frameworkModulus D), (X s-m)^2)/(frameworkModulus D : ℝ) ≤ m :=
    actualSourceVariance hd hdD origin K
  have hh := Roughness.empirical_lower_tail_bound
    (framework_modulus_pos D) X m m m hm hvar
  have hf : (range (frameworkModulus D)).filter (fun s => X s ≤ m-m) =
      (range (frameworkModulus D)).filter (fun s => cofactorChainCount D d K origin s = 0) := by
    ext s
    simp only [mem_filter, sub_self, X, Nat.cast_nonpos, Nat.le_zero]
  rw [hf] at hh
  calc
    _ ≤ m/m^2 := hh
    _ = 1/m := by field_simp [hm.ne']
    _ = _ := rfl

/-- Paper: prop:positive (Proposition F.32), actual cofactor roughness at the complete residue source.
-/
theorem frameRoughIff (D x : ℕ) :
    Roughness.roughAt (framePrimes D) x ↔ isRough D x := by
  constructor
  · intro h p hp hpD
    exact h p (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)
  · intro h p hp
    obtain ⟨hpD,hpP⟩ := mem_filter.mp hp
    exact h p hpP (by have := mem_range.mp hpD; omega)

end LambertDigits.Profiles.Adaptive.PositiveCandidates

#print axioms LambertDigits.Profiles.Adaptive.PositiveCandidates.actualChainEmptyBound
