import LambertDigits.Binary.FiniteTypes

/-!
# Exact masses of the finite source phases

The finite label densities are the pushforward of the actual full-type
masses. Their residue marginal is therefore exactly uniform. This gives
the intensity bounds needed for each binary labelled landing count.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology NNReal

namespace LambertDigits.Binary
set_option backward.isDefEq.respectTransparency false
open FiniteEncoding

theorem finiteProxyDensity_config_sum {a : ℕ} (d : GeneralLocalData a)
    {sites : Finset ℕ} (k : ℕ) {q : ℕ} (hq : 0 < q)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (ξ : Fin q) :
    (∑ cfg : FiniteValuationConfig sites d.S₀ k,
      finiteProxyDensity d sites k q (cfg, ξ)) = 1 / (q : ℝ) := by
  have hs (cfg : FiniteValuationConfig sites d.S₀ k) :
      Summable (fun T : LocalType =>
        if typeFiniteLabel d sites k hq T = (cfg, ξ) then typeDensity d q T else 0) := by
    apply (typeDensity_predicate_summable d hq
      (fun T => typeFiniteLabel d sites k hq T = (cfg, ξ))).congr
    intro T
    by_cases h : typeFiniteLabel d sites k hq T = (cfg, ξ) <;> simp only [h, if_true, if_false]
  have hpoint (T : LocalType) :
      (∑ cfg : FiniteValuationConfig sites d.S₀ k,
        if typeFiniteLabel d sites k hq T = (cfg, ξ) then typeDensity d q T else 0) =
      if T.2 = ξ.val then typeDensity d q T else 0 := by
    by_cases hπ : typeDensity d q T = 0
    · simp [hπ]
    have hsec : (typeFiniteLabel d sites k hq T).2 = ξ ↔ T.2 = ξ.val := by
      rw [Fin.ext_iff, typeFiniteLabel_residue_of_density_ne_zero d sites k hq T hπ]
    have hp (cfg : FiniteValuationConfig sites d.S₀ k) :
        typeFiniteLabel d sites k hq T = (cfg, ξ) ↔
          (typeFiniteLabel d sites k hq T).1 = cfg ∧ (typeFiniteLabel d sites k hq T).2 = ξ := by
      constructor
      · intro h
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · rintro ⟨h₁, h₂⟩
        exact Prod.ext h₁ h₂
    simp only [hp, hsec]
    by_cases hξ : T.2 = ξ.val <;> simp [hξ]
  simp_rw [finiteProxyDensity_eq_tsum_typeFiniteLabel d k hq hprime]
  rw [← Summable.tsum_finsetSum (s := univ) (fun cfg _ => hs cfg)]
  simp_rw [hpoint]
  exact typeDensity_residue_tsum d ξ.isLt

theorem finiteProxyDensity_le_inv_phase {a : ℕ} (d : GeneralLocalData a)
    {sites : Finset ℕ} (k : ℕ) {q : ℕ} (hq : 0 < q)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (γ : FiniteProxyLabel d sites k q) :
    finiteProxyDensity d sites k q γ ≤ 1 / (q : ℝ) := by
  have hh := single_le_sum
    (fun cfg (_ : cfg ∈ (univ : Finset (FiniteValuationConfig sites d.S₀ k))) =>
      finiteProxyDensity_nonneg d sites k q (cfg, γ.2)) (mem_univ γ.1)
  rw [finiteProxyDensity_config_sum d k hq hprime γ.2] at hh
  exact hh

theorem finiteProxyDensity_scaled_bounds {a : ℕ} (d : GeneralLocalData a)
    {sites : Finset ℕ} (k : ℕ) {q : ℕ} (hq : 0 < q)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (γ : FiniteProxyLabel d sites k q) :
    0 ≤ (q : ℝ) * finiteProxyDensity d sites k q γ ∧
      (q : ℝ) * finiteProxyDensity d sites k q γ ≤ 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  constructor
  · exact mul_nonneg hqR.le (finiteProxyDensity_nonneg d sites k q γ)
  · have hh := mul_le_mul_of_nonneg_left
      (finiteProxyDensity_le_inv_phase d k hq hprime γ) hqR.le
    simpa only [one_div, mul_inv_cancel₀ hqR.ne'] using hh

theorem finiteProxyDensity_sum {a : ℕ} (d : GeneralLocalData a)
    {sites : Finset ℕ} (k : ℕ) {q : ℕ} (hq : 0 < q)
    (hprime : ∀ p ∈ sites, Nat.Prime p) :
    (∑ γ : FiniteProxyLabel d sites k q, finiteProxyDensity d sites k q γ) = 1 := by
  change (∑ γ : FiniteValuationConfig sites d.S₀ k × Fin q,
    finiteProxyDensity d sites k q (γ.1, γ.2)) = 1
  rw [Fintype.sum_prod_type_right]
  simp_rw [finiteProxyDensity_config_sum d k hq hprime]
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [hqR]

/-- Selecting one source phase and applying its conditional normalisation
leaves total intensity exactly one, for every integer target phase. -/
theorem finiteProxyDensity_phase_intensity_sum {a : ℕ} (d : GeneralLocalData a)
    {sites : Finset ℕ} (k : ℕ) {q : ℕ} (hq : 0 < q)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (ζ : ℤ) :
    (∑ γ : FiniteProxyLabel d sites k q,
      if Int.ModEq (q : ℤ) ζ γ.2.val then
        (q : ℝ) * finiteProxyDensity d sites k q γ else 0) = 1 := by
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hmod0 : 0 ≤ ζ % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
  have hmodlt : ζ % (q : ℤ) < q := Int.emod_lt_of_pos _ hqZ
  let ξ : Fin q := ⟨(ζ % (q : ℤ)).toNat, by omega⟩
  have hξ : (ξ.val : ℤ) = ζ % (q : ℤ) := Int.toNat_of_nonneg hmod0
  have hcnd (η : Fin q) : Int.ModEq (q : ℤ) ζ η.val ↔ η = ξ := by
    have hη0 : (0 : ℤ) ≤ η.val := Nat.cast_nonneg _
    have hηlt : (η.val : ℤ) < q := by exact_mod_cast η.isLt
    constructor
    · intro hh
      have hm : ζ % (q : ℤ) = (η.val : ℤ) := by
        simpa only [Int.ModEq, Int.emod_eq_of_lt hη0 hηlt] using hh
      apply Fin.ext
      exact_mod_cast hm.symm.trans hξ.symm
    · intro hh
      subst η
      change ζ % (q : ℤ) = (ξ.val : ℤ) % q
      rw [hξ, Int.emod_emod]
  simp only [hcnd]
  change (∑ γ : FiniteValuationConfig sites d.S₀ k × Fin q,
    if γ.2 = ξ then (q : ℝ) * finiteProxyDensity d sites k q (γ.1, γ.2) else 0) = 1
  rw [Fintype.sum_prod_type_right]
  simp only [sum_ite_irrel, sum_const_zero, ← mul_sum]
  rw [sum_eq_single ξ]
  · rw [if_pos rfl, finiteProxyDensity_config_sum d k hq hprime ξ]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
  · intro η hη hne
    exact if_neg hne
  · simp

#print axioms finiteProxyDensity_config_sum
#print axioms finiteProxyDensity_scaled_bounds
#print axioms finiteProxyDensity_sum
#print axioms finiteProxyDensity_phase_intensity_sum

end LambertDigits.Binary
