import LambertDigits.Binary.ProxyWindowData
import LambertDigits.Binary.TypeAggregation
import LambertDigits.Binary.TypeResidues
import LambertDigits.Binary.TruncatedData

/-!
# The finite source labels as literal functions of the full type

The ordinary neutral category identifies valuations zero and one, exactly
as the full source type does. The finite residue is defined for every
ambient type by reduction modulo q; positive-density types already lie in
that range. Densities and cutoff weights are identified with the existing
finite-source definitions, rather than introduced as new hypotheses.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Binary
open FiniteEncoding

def typeFiniteConfig {a : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ)
    (k : ℕ) (T : LocalType) : FiniteValuationConfig sites d.S₀ k :=
  fun p => valuationCategory d.S₀ k p.val (T.1 p.val)

def typeFiniteLabel {a : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ)
    (k : ℕ) {q : ℕ} (hq : 0 < q) (T : LocalType) : FiniteProxyLabel d sites k q :=
  (typeFiniteConfig d sites k T, ⟨T.2 % q, Nat.mod_lt _ hq⟩)

theorem valuationCategory_sourceType {a : ℕ} (d : GeneralLocalData a)
    (k q n p : ℕ) :
    valuationCategory d.S₀ k p ((sourceType d q n).1 p) =
      valuationCategory d.S₀ k p (n.factorization p) := by
  rw [sourceType_apply]
  by_cases hk : p ∈ d.S₀ ∨ 2 ≤ n.factorization p
  · rw [if_pos hk]
  · rw [if_neg hk]
    have hpS : p ∉ d.S₀ := fun hp => hk (Or.inl hp)
    have hsub : n.factorization p - 1 = 0 := by
      have hn : ¬ 2 ≤ n.factorization p := fun hn => hk (Or.inr hn)
      omega
    apply Fin.ext
    simp only [valuationCategory, hpS, if_false, Nat.zero_sub, hsub]

theorem typeFiniteConfig_source {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k q n : ℕ) :
    typeFiniteConfig d sites k (sourceType d q n) = finiteValuationConfig sites d.S₀ k n := by
  funext p
  exact valuationCategory_sourceType d k q n p.val

@[simp] theorem typeFiniteLabel_residue {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k : ℕ) {q : ℕ} (hq : 0 < q) (T : LocalType) :
    (typeFiniteLabel d sites k hq T).2.val = T.2 % q := rfl

theorem typeFiniteLabel_residue_of_density_ne_zero {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k : ℕ) {q : ℕ} (hq : 0 < q) (T : LocalType)
    (hπ : typeDensity d q T ≠ 0) :
    (typeFiniteLabel d sites k hq T).2.val = T.2 :=
  Nat.mod_eq_of_lt (typeDensity_ne_zero_residue_lt d hq hπ)

theorem typeFiniteLabel_source_iff {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k : ℕ) {q : ℕ} (hq : 0 < q) (n : ℕ)
    (γ : FiniteProxyLabel d sites k q) :
    typeFiniteLabel d sites k hq (sourceType d q n) = γ ↔
      finiteValuationLabel sites d.S₀ k q n = (γ.1, γ.2.val) := by
  rcases γ with ⟨γ, ξ⟩
  simp only [typeFiniteLabel, Prod.mk.injEq, Fin.ext_iff]
  rw [typeFiniteConfig_source]
  simp only [sourceType, Nat.mod_mod, finiteValuationLabel, Prod.mk.injEq]

theorem typeFiniteLabel_source_holds {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k : ℕ) {q : ℕ} (hq : 0 < q) (n : ℕ)
    (γ : FiniteProxyLabel d sites k q) :
    typeFiniteLabel d sites k hq (sourceType d q n) = γ ↔
      finiteProxyLabelHolds d sites k q n γ := by
  rw [typeFiniteLabel_source_iff]
  simp only [finiteValuationLabel, finiteProxyLabelHolds, Prod.mk.injEq]

/-- The finite label density is exactly the pushforward of the actual
countable type densities. -/
theorem finiteProxyDensity_eq_tsum_typeFiniteLabel {a : ℕ} (d : GeneralLocalData a)
    {sites : Finset ℕ} (k : ℕ) {q : ℕ} (hq : 0 < q)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (γ : FiniteProxyLabel d sites k q) :
    finiteProxyDensity d sites k q γ =
      ∑' T : LocalType, if typeFiniteLabel d sites k hq T = γ then typeDensity d q T else 0 := by
  have hlim := tendsto_sourceType_aggregation d hq (typeFiniteLabel d sites k hq) γ
  have heq : LambertDigits.Resonance.ZeroBlocks.predicateProportion
      (fun n => typeFiniteLabel d sites k hq (sourceType d q n) = γ) =
      positiveLabelFrequency (finiteValuationLabel sites d.S₀ k q)
        (fun z => z = (γ.1, γ.2.val)) := by
    funext N
    have hset : (Ioc 0 N).filter
        (fun n => typeFiniteLabel d sites k hq (sourceType d q n) = γ) =
        (Ioc 0 N).filter (fun n => finiteValuationLabel sites d.S₀ k q n = (γ.1, γ.2.val)) := by
      apply filter_congr
      intro n hn
      exact typeFiniteLabel_source_iff d sites k hq n γ
    unfold LambertDigits.Resonance.ZeroBlocks.predicateProportion positiveLabelFrequency
    convert congrArg (fun F : Finset ℕ => (F.card : ℝ) / N) hset using 1 <;> congr
  rw [heq] at hlim
  convert tendsto_nhds_unique (finiteProxyDensity_frequency d k hq hprime γ) hlim using 1 <;> congr
  funext T
  by_cases hT : typeFiniteLabel d sites k hq T = γ <;> simp [hT]

/-- The finite decoder gives the literal cutoff type weight at every type
with nonzero density. Impossible ambient types need no artificial weight claim. -/
theorem typeWeight_cut_eq_finiteProxyWeight {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k : ℕ) {q : ℕ} (hq : 0 < q) (hS : d.S₀ ⊆ sites)
    (T : LocalType) (hπ : typeDensity d q T ≠ 0) :
    typeWeight (d.cut sites k) T = finiteProxyWeight d sites k q (typeFiniteLabel d sites k hq T) := by
  have hpos : 0 < typeDensity d q T :=
    lt_of_le_of_ne (typeDensity_nonneg d q T) (Ne.symm hπ)
  obtain ⟨n, hn, heq⟩ := typeDensity_pos_exists_source d hq hpos
  rw [← heq]
  change typeWeight (d.cut sites k) (sourceType d q n) =
    weightOnConfig d sites k (typeFiniteConfig d sites k (sourceType d q n))
  rw [typeWeight_cut_source d sites k q n hS, typeFiniteConfig_source, weightOnConfig_source]

#print axioms typeFiniteLabel_source_iff
#print axioms finiteProxyDensity_eq_tsum_typeFiniteLabel
#print axioms typeWeight_cut_eq_finiteProxyWeight

end LambertDigits.Binary
