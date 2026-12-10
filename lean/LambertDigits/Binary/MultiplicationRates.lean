import LambertDigits.Binary.MultiplicationDensities
import LambertDigits.Binary.ProxyWindowData

/-!
# Actual density and phase transport for multiplied finite labels

The source substitution changes the total label density by exactly 1/r.
The extra omega correction changes the binary offset by a multiple of t,
so all auxiliary labels decoding to one original label have precisely the
same Poisson support congruence. No limiting distribution is used here.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary.MultiplicationMarks
open FiniteEncoding

theorem multipliedClassDecoder_witness
    {sites S₀ T : Finset ℕ} {r t k K : ℕ} (ht : 0 < t)
    (β : AuxiliaryLabel T K t) (v : RestoredLabel sites S₀ k r t)
    (hdec : multipliedClassDecoder sites S₀ T k K r t ht β = some v) :
    ∃ n : ℕ, 0 < n ∧ auxiliarySourceLabel T K t ht (r * n) = β ∧
      restoredSourceLabel sites S₀ k r t ht n = v := by
  unfold multipliedClassDecoder at hdec
  split_ifs at hdec with h
  exact ⟨Classical.choose h, (Classical.choose_spec h).1,
    (Classical.choose_spec h).2, Option.some.inj hdec⟩

theorem multipliedClassDecoder_phase
    {sites S₀ T : Finset ℕ} {r t k K : ℕ} (ht : 0 < t)
    (β : AuxiliaryLabel T K t)
    (γ : FiniteValuationConfig sites S₀ k × Fin (phasePeriod r t))
    (κ : Fin (LambertDigits.Digits.Laws.omega r + 1))
    (hdec : multipliedClassDecoder sites S₀ T k K r t ht β = some (γ, κ)) :
    Int.ModEq (t : ℤ) (β.2.val : ℤ) ((r : ℤ) * γ.2.val) := by
  obtain ⟨n, hn, hβ, hv⟩ := multipliedClassDecoder_witness ht β (γ, κ) hdec
  have hβval : (r * n) % t = β.2.val :=
    congrArg (fun z : AuxiliaryLabel T K t => z.2.val) hβ
  have hγval : n % phasePeriod r t = γ.2.val :=
    congrArg (fun z : RestoredLabel sites S₀ k r t => z.1.2.val) hv
  have hβmod : Nat.ModEq t (r * n) β.2.val := by
    change (r * n) % t = β.2.val % t
    rw [Nat.mod_eq_of_lt β.2.isLt]
    exact hβval
  have hγmod : Nat.ModEq (phasePeriod r t) n γ.2.val := by
    change n % phasePeriod r t = γ.2.val % phasePeriod r t
    rw [Nat.mod_eq_of_lt γ.2.isLt]
    exact hγval
  have hβZ := Int.natCast_modEq_iff.mpr hβmod
  push_cast at hβZ
  exact hβZ.symm.trans (phasePeriod_modEq_scaled hγmod)

/-- The original rational-slope support condition is exactly the binary
condition after the finite correction of the offset. -/
theorem multipliedClassDecoder_phase_iff
    {sites S₀ T : Finset ℕ} {r t k K : ℕ} (ht : 0 < t)
    (β : AuxiliaryLabel T K t)
    (γ : FiniteValuationConfig sites S₀ k × Fin (phasePeriod r t))
    (κ : Fin (LambertDigits.Digits.Laws.omega r + 1))
    (hdec : multipliedClassDecoder sites S₀ T k K r t ht β = some (γ, κ))
    (ψ : ℕ) (j : ℤ) (ρ : Fin r) :
    Int.ModEq (t : ℤ)
      ((r : ℤ) * ψ + ((r : ℤ) * j - ρ.val - (t : ℤ) * κ.val)) β.2.val ↔
    Int.ModEq (t : ℤ) ((ρ.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + j))
      (-(r : ℤ) * γ.2.val) := by
  have hβ := multipliedClassDecoder_phase ht β γ κ hdec
  have hshift : Int.ModEq (t : ℤ)
      ((r : ℤ) * ψ + ((r : ℤ) * j - ρ.val - (t : ℤ) * κ.val))
      ((r : ℤ) * ((ψ : ℤ) + j) - ρ.val) := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨(κ.val : ℤ), by ring⟩
  constructor
  · intro h
    have hh := ((hshift.symm.trans h).trans hβ).neg
    convert hh using 1 <;> ring
  · intro h
    have hh : Int.ModEq (t : ℤ) ((r : ℤ) * ((ψ : ℤ) + j) - ρ.val)
        ((r : ℤ) * γ.2.val) := by
      convert h.neg using 1 <;> ring
    exact (hshift.trans hh).trans hβ.symm

theorem auxiliarySourceLabel_density_eq {a : ℕ} (d : GeneralLocalData a)
    (T : Finset ℕ) (hsub : d.S₀ ⊆ T) (hprime : ∀ p ∈ T, Nat.Prime p)
    (K t : ℕ) (ht : 0 < t) (β : AuxiliaryLabel T K t) :
    positiveLabelFrequency (auxiliarySourceLabel T K t ht) (fun z => z = β)
      (t * valuationPeriod T K) =
      finiteProxyDensity (d.enlargeExceptional T hsub hprime) T K t β := by
  rcases β with ⟨β, ξ⟩
  simp only [positiveLabelFrequency, auxiliarySourceLabel, finiteProxyDensity,
    finiteValuationLabel, Prod.mk.injEq, Fin.ext_iff,
    GeneralLocalData.enlargeExceptional_S₀]

theorem restoredSourceLabel_density_eq {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k r t : ℕ) (ht : 0 < t)
    (γ : FiniteProxyLabel d sites k (phasePeriod r t)) :
    positiveLabelFrequency (fun n => (restoredSourceLabel sites d.S₀ k r t ht n).1)
      (fun z => z = γ) (phasePeriod r t * valuationPeriod sites k) =
      finiteProxyDensity d sites k (phasePeriod r t) γ := by
  rcases γ with ⟨γ, ξ⟩
  simp only [positiveLabelFrequency, restoredSourceLabel, finiteProxyDensity,
    finiteValuationLabel, Prod.mk.injEq, Fin.ext_iff]

/-- The density identity is stated in exactly the finite proxy rates used
by the hitting-law endpoint. -/
theorem multiplied_finiteProxyDensity_sum {a : ℕ} (d : GeneralLocalData a)
    {sites T : Finset ℕ} {r t k K : ℕ}
    (hr : 0 < r) (ht : 0 < t) (hS : d.S₀ ⊆ T)
    (hsub : sites ⊆ T) (hrsub : r.factorization.support ⊆ T)
    (hprime : ∀ p ∈ T, Nat.Prime p) (hK : k + exponentBudget r ≤ K)
    (γ : FiniteProxyLabel d sites k (phasePeriod r t)) :
    (∑ β ∈ univ.filter (decodedOriginalClass sites d.S₀ T k K r t ht γ),
      finiteProxyDensity (d.enlargeExceptional T hS hprime) T K t β) =
      finiteProxyDensity d sites k (phasePeriod r t) γ / (r : ℝ) := by
  have hh := multipliedClassDecoder_density_sum hr ht hsub hrsub hprime hK γ
  simpa only [auxiliarySourceLabel_density_eq d T hS hprime K t ht,
    restoredSourceLabel_density_eq d sites k r t ht] using hh

#print axioms multipliedClassDecoder_phase_iff
#print axioms multiplied_finiteProxyDensity_sum

end LambertDigits.Binary.MultiplicationMarks
