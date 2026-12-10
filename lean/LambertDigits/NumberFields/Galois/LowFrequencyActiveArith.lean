import LambertDigits.NumberFields.Galois.ResonanceArithmetic

/-! Elementary active-prime counting identities for the proxy Fourier tests. -/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

@[simp] theorem activeOmega_zero : d.activeOmega 0 = 0 := by simp [activeOmega]
@[simp] theorem activeOmega_one : d.activeOmega 1 = 0 := by simp [activeOmega]

theorem activeOmega_add_coprime {m n : ℕ} (hcop : m.Coprime n) :
    d.activeOmega (m * n) = d.activeOmega m + d.activeOmega n := by
  unfold activeOmega
  rw [hcop.primeFactors_mul, filter_union, card_union_of_disjoint]
  exact hcop.disjoint_primeFactors.mono (filter_subset _ _) (filter_subset _ _)

theorem activeOmega_prime {p : ℕ} (hp : p.Prime) :
    d.activeOmega p = if p ∈ d.factors.P₀ then 1 else 0 := by
  unfold activeOmega
  rw [hp.primeFactors]
  by_cases h : p ∈ d.factors.P₀
  · rw [if_pos h]
    have he : ({p} : Finset ℕ).filter (fun q => q ∈ d.factors.P₀) = {p} := by
      ext q
      simp only [mem_filter, mem_singleton]
      constructor
      · exact fun hq => hq.1
      · rintro rfl
        exact ⟨rfl, h⟩
    rw [he, card_singleton]
  · have he : ({p} : Finset ℕ).filter (fun q => q ∈ d.factors.P₀) = ∅ := by
      ext q
      simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and]
      rintro rfl
      exact h
    rw [if_neg h, he, card_empty]

end LambertDigits.NumberFields.Galois.PartiallyActiveData

#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.activeOmega_add_coprime
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.activeOmega_prime
