/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ComplexResidueTrace

/-! # Arbitrary integer starts for the fixed numerical graph laws -/
noncomputable section
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical
namespace LambertDigits.Correlation.Construction.ComplexGraph

/-- Paper: as:graph (Lemma E.9), every integer origin has a nonnegative representative
with exactly the same selected prime residues. -/
theorem exists_nat_same_prime_residues (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a : ℤ) :
    ∃ b : ℕ, ∀ p ∈ P, (b : ZMod p) = (a : ZMod p) := by
  let M := ∏ p ∈ P, p
  have hM : 0 < M := prod_pos (fun p hp => (hP p hp).pos)
  have hnonneg : 0 ≤ a % (M : ℤ) := Int.emod_nonneg a (by exact_mod_cast hM.ne')
  refine ⟨(a % (M : ℤ)).toNat, ?_⟩
  intro p hp
  have hmod : a % (M : ℤ) ≡ a [ZMOD (M : ℤ)] := Int.mod_modEq _ _
  have hdiv : (p : ℤ) ∣ (M : ℤ) := by
    exact_mod_cast (Finset.dvd_prod_of_mem (fun p : ℕ => p) hp : p ∣ M)
  have hh := Int.ModEq.of_dvd hdiv hmod
  rw [← ZMod.intCast_eq_intCast_iff] at hh
  have hb := congrArg (fun z : ℤ => (z : ZMod p)) (Int.toNat_of_nonneg hnonneg)
  have hb' : ((a % (M : ℤ)).toNat : ZMod p) = (a % (M : ℤ) : ℤ) := by
    simpa only [Int.cast_natCast] using hb
  exact hb'.trans hh

/-- Paper: as:graph (Lemma E.9), the same representative works at every affine translate. -/
theorem exists_nat_same_prime_residues_affine (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (a : ℤ) :
    ∃ b : ℕ, ∀ (l x : ℕ) (p : ℕ), p ∈ P →
      ((b + l * x : ℕ) : ZMod p) = ((a + (l : ℤ) * (x : ℤ) : ℤ) : ZMod p) := by
  obtain ⟨b, hb⟩ := exists_nat_same_prime_residues P hP a
  refine ⟨b, ?_⟩
  intro l x p hp
  simp only [Nat.cast_add, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, hb p hp]

/-- Paper: as:graph (Lemma E.9), residue-periodic real observables have identical averages
on an arbitrary integer-start interval and a suitable natural-start interval. -/
theorem exists_nat_affine_average_eq (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (f : ℤ → ℝ)
    (hf : ∀ n m, (∀ p ∈ P, (n : ZMod p) = (m : ZMod p)) → f n = f m)
    (a : ℤ) (l : ℕ) :
    ∃ b : ℕ, ∀ N : ℕ,
      uniformAverage (fun x : Fin N => f (a + (l : ℤ) * (x.val : ℤ))) =
        uniformAverage (fun x : Fin N => f ((b + l * x.val : ℕ) : ℤ)) := by
  obtain ⟨b, hb⟩ := exists_nat_same_prime_residues_affine P hP a
  refine ⟨b, ?_⟩
  intro N
  congr 1
  funext x
  apply hf
  intro p hp
  simpa only [Int.cast_natCast] using (hb l x.val p hp).symm

#check @exists_nat_affine_average_eq
#print axioms exists_nat_affine_average_eq

#check @exists_nat_same_prime_residues
#print axioms exists_nat_same_prime_residues
#check @exists_nat_same_prime_residues_affine
#print axioms exists_nat_same_prime_residues_affine
end LambertDigits.Correlation.Construction.ComplexGraph
