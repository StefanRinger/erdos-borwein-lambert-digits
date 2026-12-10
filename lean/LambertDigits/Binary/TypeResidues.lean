import LambertDigits.Binary.TypeAggregation

/-!
# Residue marginals of the actual type distribution

The residue component is a literal source residue. Consequently its marginal
is the uniform law on the source modulus; impossible residue labels have mass zero.
-/

noncomputable section

open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Binary

theorem residuePredicateDensity_eq {q ξ : ℕ} (hξ : ξ < q) :
    LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity (fun n => n % q = ξ) q = 1 / (q : ℝ) := by
  classical
  have hset : (range q).filter (fun n => n % q = ξ) = {ξ} := by
    ext n
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hn, heq⟩
      simpa only [Nat.mod_eq_of_lt hn] using heq
    · intro hn
      subst n
      exact ⟨hξ, Nat.mod_eq_of_lt hξ⟩
  unfold LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity
  convert congrArg (fun F : Finset ℕ => (F.card : ℝ) / q) hset using 1 <;>
    (try simp only [card_singleton, Nat.cast_one]) <;> congr

theorem typePredicateDensity_residue {a : ℕ} (d : GeneralLocalData a)
    {q ξ : ℕ} (hξ : ξ < q) :
    typePredicateDensity d q (fun T => T.2 = ξ) = 1 / (q : ℝ) := by
  have hq : 0 < q := by omega
  have hlim := LambertDigits.Resonance.ZeroBlocks.predicateProportion_tendsto_of_periodic
    (fun n => n % q = ξ) hq (fun n => by rw [Nat.add_mod_right])
  rw [residuePredicateDensity_eq hξ] at hlim
  apply tendsto_nhds_unique (typePredicateProportion_tendsto d hq (fun T => T.2 = ξ))
  convert hlim using 1
  funext N
  unfold typePredicateProportion LambertDigits.Resonance.ZeroBlocks.predicateProportion
  congr

/-- The type masses with a prescribed source residue sum to `1/q`. -/
theorem typeDensity_residue_tsum {a : ℕ} (d : GeneralLocalData a)
    {q ξ : ℕ} (hξ : ξ < q) :
    (∑' T : LocalType, if T.2 = ξ then typeDensity d q T else 0) = 1 / (q : ℝ) := by
  have hh := typePredicateDensity_eq_tsum d (by omega : 0 < q) (fun T => T.2 = ξ)
  rw [typePredicateDensity_residue d hξ] at hh
  convert hh.symm using 1 <;> congr
  funext T
  by_cases hT : T.2 = ξ <;> simp [hT]

/-- Positive-density types have a genuine residue in the range of the modulus. -/
theorem typeDensity_ne_zero_residue_lt {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) {T : LocalType} (hT : typeDensity d q T ≠ 0) : T.2 < q := by
  have hpos : 0 < typeDensity d q T :=
    lt_of_le_of_ne (typeDensity_nonneg d q T) (Ne.symm hT)
  obtain ⟨n, hn, heq⟩ := typeDensity_pos_exists_source d hq hpos
  rw [← heq]
  exact Nat.mod_lt n hq

theorem typeDensity_eq_zero_of_residue_ge {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) (T : LocalType) (hT : q ≤ T.2) : typeDensity d q T = 0 := by
  by_contra hne
  exact (not_lt_of_ge hT) (typeDensity_ne_zero_residue_lt d hq hne)

#print axioms typeDensity_residue_tsum
#print axioms typeDensity_eq_zero_of_residue_ge

end LambertDigits.Binary
