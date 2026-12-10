import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperPrimeFamily
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PhasedSupplies

noncomputable section
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical BigOperators

/-- Paper: as:centering, an actual retained padding
divisor is coprime to every prime in every literal Paper column.
-/
theorem literalPaperPaddingCoprimeColumn (A W L:ℝ) (J M:ℕ)
    {q:ℕ} (hq:q∈boundedPaddingDivisors (truncatedPaddingSupply L) M)
    (j:Fin J) {p:ℕ} (hp:p∈paperCenteredPrimeBands A W J j) : q.Coprime p := by
  have hprime := paperCenteredPrimeBands_prime A W J j p hp
  apply (hprime.coprime_iff_not_dvd.mpr ?_).symm
  intro hpq
  have hqR : q∈retainedPrimeDivisors (truncatedPaddingSupply L) := (mem_filter.mp hq).1
  have hqpos := retainedPrimeDivisor_pos (truncatedPaddingSupply L)
    (fun p hp => truncatedPaddingSupply_prime hp) hqR
  have hpQ := retainedPrimeDivisor_factors (truncatedPaddingSupply L)
    (fun p hp => truncatedPaddingSupply_prime hp) hqR
      (hprime.mem_primeFactors hpq hqpos.ne')
  exact (disjoint_left.mp (paperPrimePools_disjoint A W L J))
    (paperCenteredPrimeBand_subset_pool A W J j hp) hpQ

/-- Paper: as:centering, the only local hypotheses are
the printed power/unit rules on the literal union P∪Q. Every selected
tuple, including a retained or full tuple, gives a positive unit dilation.
-/
theorem literalPaperTupleDilationData (L W : ℝ) (hL : 1≤L) (hW : 1≤W)
    (f:ℕ→ℂ)
    (hf : ∀p∈paperCenteredPrimePool (L^(199/200:ℝ)) W (primeSupplyCount W L) ∪
      truncatedPaddingSupply L, ‖f p‖=1 ∧ ∀k:ℕ,f (p^k)=f p^k)
    (ℓ:ℕ) (hℓ:0<ℓ) (hsmall:(ℓ:ℝ)≤L^(1/100:ℝ))
    (q M:ℕ) (hq:q∈boundedPaddingDivisors (truncatedPaddingSupply L) M)
    {ι:Type*} [Fintype ι] (k:ι→Fin (primeSupplyCount W L))
    (x:(i:ι)→paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L) (k i)) :
    0<q*∏i,(x i).val ∧ LocalUnitPowers f (q*∏i,(x i).val) ∧
      IsUnit ((q*∏i,(x i).val:ℕ):ZMod ℓ) := by
  let A := L^(199/200:ℝ)
  let J := primeSupplyCount W L
  let Q := truncatedPaddingSupply L
  let S := paperCenteredPrimePool A W J ∪ Q
  have hQ : ∀p∈Q,p.Prime := fun p hp => truncatedPaddingSupply_prime hp
  have hqR : q∈retainedPrimeDivisors Q := (mem_filter.mp hq).1
  have hqp : 0<q := retainedPrimeDivisor_pos Q hQ hqR
  have hxp : ∀i,(x i).val.Prime :=
    fun i => paperCenteredPrimeBands_prime A W J (k i) _ (x i).property
  have hprod : 0<∏i,(x i).val := prod_pos (fun i _ => (hxp i).pos)
  have hu : 0<q*∏i,(x i).val := Nat.mul_pos hqp hprod
  have hsub : (q*∏i,(x i).val).primeFactors⊆S := by
    rw [Nat.primeFactors_mul hqp.ne' hprod.ne']
    apply union_subset
    · intro p hp
      exact mem_union_right _ (retainedPrimeDivisor_factors Q hQ hqR hp)
    · apply phased_primeFactors_prod_subset (fun i => (x i).val) S hxp
      intro i
      exact mem_union_left _ (mem_primeTuplePool.mpr ⟨k i,(x i).property⟩)
  have hPone : ∀p∈paperCenteredPrimePool A W J,¬p∣(1:ℕ) := by
    intro p hp
    exact (primeTuplePool_prime (paperCenteredPrimeBands_prime A W J) hp).not_dvd_one
  have hcop : ∀p∈S,ℓ.Coprime p :=
    paperTraceFamily_coprime 1 W L (fun _ _ => True) hL hW hPone ℓ hℓ hsmall
  refine ⟨hu,(fun p hp => hf p (hsub hp)),?_⟩
  apply (ZMod.isUnit_iff_coprime _ ℓ).mpr
  apply Nat.coprime_of_dvd
  intro p hp hpu hpℓ
  exact (hp.coprime_iff_not_dvd.mp
    (hcop p (hsub (hp.mem_primeFactors hpu hu.ne'))).symm) hpℓ

/-- Paper: as:centering, the literal numerical full
tuple divisor inherits the same supply-local dilation data.
-/
theorem literalPaperDivisorDilationData (L W : ℝ) (hL:1≤L) (hW:1≤W)
    (f:ℕ→ℂ)
    (hf : ∀p∈paperCenteredPrimePool (L^(199/200:ℝ)) W (primeSupplyCount W L) ∪
      truncatedPaddingSupply L, ‖f p‖=1 ∧ ∀k:ℕ,f (p^k)=f p^k)
    (ℓ:ℕ) (hℓ:0<ℓ) (hsmall:(ℓ:ℝ)≤L^(1/100:ℝ))
    (d q M:ℕ)
    (hd:d∈primeTupleDivisors
      (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L)))
    (hq:q∈boundedPaddingDivisors (truncatedPaddingSupply L) M) :
    0<q*d ∧ LocalUnitPowers f (q*d) ∧ IsUnit ((q*d:ℕ):ZMod ℓ) := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hd
  exact literalPaperTupleDilationData L W hL hW f hf ℓ hℓ hsmall q M hq id x

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.literalPaperPaddingCoprimeColumn
#print axioms LambertDigits.Foundations.Analytic.literalPaperTupleDilationData
#print axioms LambertDigits.Foundations.Analytic.literalPaperDivisorDilationData
