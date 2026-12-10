import LambertDigits.NumberFields.Ideals.IdealClassDensity
import LambertDigits.MultiValue.Model.ActiveValues

/-! # Exact active values after finitely many local exceptions

The finite exceptional-prime adapter retains every coefficient and every
ramified local value. It makes the arithmetic labels agree with the
actual root-action value set, while all positive class masses persist.
-/

noncomputable section
open Filter Finset LambertDigits.Applications.Classical
open scoped Classical BigOperators NumberField Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace LambertDigits.NumberFields.Ideals

variable (K : Type*) [Field K] [NumberField K]

/-- The actual prime count is a root-action fixed-point count outside
the fixed field's finite local exceptional set. -/
theorem idealNormCount_eq_rootFixedCount_of_not_mem (p : Nat.Primes)
    (hp : (p : ℕ) ∉ localFrobeniusExceptions K) :
    ∃ σ : FieldGaloisGroup K,
      idealNormCount K p = rootFixedCount (fieldPolynomial K) σ := by
  let L := FieldSplittingField K
  letI : Algebra K L := fieldExtensionAlgebra K
  letI : IsScalarTower ℚ K L := fieldExtensionTower K
  let Q : IdealPrimesAbove L p :=
    idealPrimeEnumeration L p ⟨0, idealPrimeNumber_pos L p.property⟩
  let σ : L ≃ₐ[ℚ] L := primeFrobenius L p.property Q
  exact ⟨σ, (idealNormCount_prime_eq_fixedEmbeddings_primeFrobenius
    K L p.property hp Q).trans (field_rootFixedCount_eq_fixedEmbeddings K σ).symm⟩

/-- Only genuine primes are added to the exceptional local factors. -/
def idealValueExceptions : Finset ℕ := (localFrobeniusExceptions K).filter Nat.Prime

theorem idealValueExceptions_prime {p : ℕ} (hp : p ∈ idealValueExceptions K) : p.Prime :=
  (mem_filter.mp hp).2

/-- The actual coefficient datum with the finite local exceptions absorbed. -/
def idealAllowedData : LambertDigits.MultiValue.Model.MultiValueData (idealPrimeValue K) :=
  (idealMultiValueData K).addExceptions (idealValueExceptions K)
    (fun _ hp => idealValueExceptions_prime K hp)

/-- The finite exception adjustment preserves the actual ideal-divisor sequence. -/
theorem idealAllowedData_coeff {n : ℕ} (hn : 0 < n) :
    (idealAllowedData K).coeff n = idealDivisorCoefficients K n := by
  rw [idealAllowedData, LambertDigits.MultiValue.Model.MultiValueData.addExceptions_coeff]
  exact idealMultiValueData_coeff K hn

/-- every genuinely used arithmetic label is
one of the actual active root-action values.
-/
theorem idealAllowedData_used_values (b : Fin (Module.finrank ℚ K))
    (hb : ((idealAllowedData K).P b).Nonempty) : idealPrimeValue K b ∈ valueSet K := by
  obtain ⟨p, hp, hpF⟩ := hb
  change p.Prime ∧ p ∉ idealRamifiedPrimes K ∧ idealNormCount K p = b.val + 1 at hp
  have hpExc : p ∉ localFrobeniusExceptions K := by
    intro h
    apply hpF
    exact mem_filter.mpr ⟨h, hp.1⟩
  obtain ⟨σ, hσ⟩ := idealNormCount_eq_rootFixedCount_of_not_mem K ⟨p, hp.1⟩ hpExc
  apply mem_activeRootValues.mpr
  refine ⟨σ, ?_, ?_⟩
  · rw [← hσ, hp.2.2]
    omega
  · rw [← hσ, hp.2.2]
    unfold idealPrimeValue
    omega

/-- Every actually occurring root value keeps positive relative mass
after the finite exception adjustment. -/
theorem idealAllowedData_massShare (b : Fin (Module.finrank ℚ K))
    (hb : idealPrimeValue K b ∈ valueSet K) :
    (idealAllowedData K).HasPositiveMassShare b := by
  apply (idealAllowedData K).hasPositiveMassShare_of_primeAbelBound b
    ((idealClassDensity_pos_iff K b).mpr hb)
  exact primeAbelBound_remove_finite (idealPrimeClass K b) (idealValueExceptions K)
    (idealClassDensity K b) (idealPrimeClass_abelBound K b)

/-- the complete value set has genuine positive
mass classes for one coefficient-preserving arithmetic datum.
-/
theorem idealAllowedData_valueSet_shares {v : ℕ} (hv : v ∈ valueSet K) :
    ∃ b : Fin (Module.finrank ℚ K), idealPrimeValue K b = v ∧
      (idealAllowedData K).HasPositiveMassShare b := by
  obtain ⟨b, hb⟩ := exists_idealPrimeValue_eq K hv
  exact ⟨b, hb, idealAllowedData_massShare K b (hb.symm ▸ hv)⟩

#print axioms idealAllowedData_used_values
#print axioms idealAllowedData_valueSet_shares
end LambertDigits.NumberFields.Ideals
