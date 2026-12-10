import LambertDigits.NumberFields.Binary.Law.ResonanceArithmetic

/-! Elementary active-prime counting identities for the proxy Fourier tests. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

@[simp] theorem activeOmega_zero : d.activeOmega 0 = 0 := by simp [activeOmega]
@[simp] theorem activeOmega_one : d.activeOmega 1 = 0 := by simp [activeOmega]

theorem activeOmega_add_coprime {m n : ℕ} (hcop : m.Coprime n) :
    d.activeOmega (m * n) = d.activeOmega m + d.activeOmega n := by
  unfold activeOmega
  rw [hcop.primeFactors_mul, filter_union, sum_union]
  exact hcop.disjoint_primeFactors.mono (filter_subset _ _) (filter_subset _ _)

theorem activeOmega_prime {p : ℕ} (hp : p.Prime) :
    d.activeOmega p = if p ∈ d.factors.P₀ then d.factors.primeMultiplier p else 0 := by
  simp [activeOmega, hp.primeFactors, Finset.sum_filter]

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

#print axioms LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.activeOmega_add_coprime
#print axioms LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.activeOmega_prime
