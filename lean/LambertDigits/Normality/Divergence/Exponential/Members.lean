import LambertDigits.Normality.Divergence.Exponential.RoughSites

/-! The member test uses the actual decoded coefficient and preserves the
possibly signed exceptional factor coeff(1). The two failures are precisely
a large square divisor and the actual centered outside-active count. -/
noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical

namespace LambertDigits.Normality.Divergence.Exponential

namespace ModelData
variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

def PaperMember (Y s : ℕ) (w : C.Remainder Y s) (vbar : ℤ) (L0 : ℕ)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y))) : Prop :=
  RoughAt (C.D Y) (ceilIndex (r : ℕ) s+(j : ℕ)) ∧
    ∃ e : ℤ, C.coefficient Y s w r j = (d.coeff 1 : ℝ)*(a : ℝ)^e ∧
      |e-vbar| ≤ (L0 : ℤ)

/-- Paper: F:structure, the literal member test for the actual shared remainder.
-/
theorem paperMember_unshared {Y s : ℕ} {w : C.Remainder Y s} {vbar : ℤ} {L0 : ℕ}
    {r : C.Dilation Y} {j : ↥(Ioc 0 (C.J Y))}
    (hm : C.PaperMember Y s w vbar L0 r j)
    (r' : C.Dilation Y) (j' : ↥(Ioc 0 (C.J Y)))
    (hsite : C.site Y s r' j'=C.site Y s r j) : r'=r ∧ j'=j :=
  C.rough_site_unshared Y s r j hm.1 r' j' hsite

end ModelData

variable {a : ℕ}

/-- Paper: F:structure, the literal member test for the actual shared remainder.
-/
theorem exceptional_constant_ne_zero (d : MStarDataDiv a) : (d.coeff 1 : ℝ) ≠ 0 := by
  rw [d.coeff_one, Int.cast_prod]
  exact prod_ne_zero_iff.mpr (fun p hp => Int.cast_ne_zero.mpr (d.H_zero p hp))

/-- Paper: F:structure, the literal member test for the actual shared remainder.
-/
theorem small_factor_product_zero (d : MStarDataDiv a) (D : ℕ)
    (hS : ∀ p ∈ d.S₀, p ≤ D) :
    (∏ p ∈ D.primesLE, (d.localFactor p 0 : ℝ)) = (d.coeff 1 : ℝ) := by
  have hsub : d.S₀ ⊆ D.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨hS p hp, d.S₀_prime p hp⟩
  rw [d.coeff_one, Int.cast_prod]
  symm
  calc
    (∏ p ∈ d.S₀, (d.H p 0 : ℝ)) = ∏ p ∈ d.S₀, (d.localFactor p 0 : ℝ) := by
      apply prod_congr rfl
      intro p hp
      simp only [MStarDataDiv.localFactor, if_pos hp]
    _ = _ := prod_subset hsub (fun p hp hn => by
      simp only [MStarDataDiv.localFactor, if_neg hn,
        d.G_zero p (Nat.mem_primesLE.mp hp).2 hn, Nat.cast_one, Int.cast_one])

/-- Paper: F:structure, the literal member test for the actual shared remainder.
-/
theorem paperRepeatedPrimes_empty_of_no_square {D n : ℕ} (hn : 0 < n)
    (hQ : ∀ p : ℕ, p.Prime → D < p → ¬p^2 ∣ n) :
    paperRepeatedPrimes D n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hpL := (mem_filter.mp hp).1
  have hp2 := (mem_filter.mp hp).2
  have hpPrime := paperLargePrimes_prime hpL
  exact hQ p hpPrime (mem_filter.mp hpL).2
    ((hpPrime.pow_dvd_iff_le_factorization hn.ne').mpr hp2)

/-- Paper: F:structure, the literal member test for the actual shared remainder.
-/
theorem paperRestRecord_member_value (d : MStarDataDiv a) (P : Finset ℕ)
    {D r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    (hR : RoughAt D m)
    (hQ : ∀ p : ℕ, p.Prime → D < p → ¬p^2 ∣ r*m)
    (hS : ∀ p ∈ d.S₀, p ≤ D) :
    (paperRestRecord d D P (r*m)).value d r =
      (d.coeff 1 : ℝ)*(a : ℝ)^(paperRestRecord d D P (r*m)).outsideActiveCount := by
  have hz : (paperRestRecord d D P (r*m)).repeatedLarge = 0 := by
    simp only [paperRestRecord,
      paperRepeatedPrimes_empty_of_no_square (Nat.mul_pos hr hm) hQ,
      Finset.empty_val, Multiset.map_zero]
  have hsmall : (∏ p ∈ D.primesLE,
      (d.localFactor p ((paperRestRecord d D P (r*m)).smallValuation p-r.factorization p) : ℝ)) =
      (d.coeff 1 : ℝ) := by
    rw [← small_factor_product_zero d D hS]
    apply prod_congr rfl
    intro p hp
    rw [paperRestRecord_smallValuation d D P (r*m) p (Nat.mem_primesLE.mp hp).1,
      valuation_mul_sub_left hr hm,
      Nat.factorization_eq_zero_of_not_dvd
        (hR p (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hp).1)]
  unfold PaperRestRecord.value
  rw [hz, Multiset.map_zero, Multiset.prod_zero, mul_one, hsmall]
  ring

def paperMembershipBad (d : MStarDataDiv a) (D : ℕ) (P : Finset ℕ)
    (vbar : ℤ) (L0 n : ℕ) : Prop :=
  (∃ p : ℕ, p.Prime ∧ D < p ∧ p^2 ∣ n) ∨
    (L0 : ℤ) < |((paperRestRecord d D P n).outsideActiveCount : ℤ)-vbar|

namespace ModelData
variable {d : MStarDataDiv a} (C : ModelData d)

/-- Paper: F:structure, the literal member test for the actual shared remainder.
-/
theorem withPaperRemainder_member_of_good {B : ℕ}
    (h : C.PaperParameters B)
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y)
    (Y s n : ℕ)
    (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s)
    (hS : ∀ p ∈ d.S₀, p ≤ C.D Y)
    (vbar : ℤ) (L0 : ℕ) (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y)))
    (hR : RoughAt (C.D Y) (ceilIndex (r : ℕ) s+(j : ℕ)))
    (hgood : ¬paperMembershipBad d (C.D Y) (C.primes Y) vbar L0
      (n+(C.site Y s r j : ℕ))) :
    (C.withPaperRemainder pivot).PaperMember Y s
      ((C.withPaperRemainder pivot).remainder Y s n) vbar L0 r j := by
  have hQ : 0 < C.Q Y := by rw [h.Q_eq]; exact ActiveParameters.Q_pos d Y
  have hrQ : (r : ℕ) ∣ C.Q Y := by
    rw [h.Q_eq]
    apply ActiveParameters.dilation_dvd_Q d
    simpa only [h.D_eq] using r.2
  have hRactual := C.rough_ap_read_of_paperParameters h Y s n hn r j hR
  have hm : 0 < ceilIndex (r : ℕ) n+(j : ℕ) := by
    have hj := (mem_Ioc.mp j.2).1
    omega
  have hread := C.actual_read_numerator Y s n r j hrQ hn
  have hnosquare : ∀ p : ℕ, p.Prime → C.D Y < p →
      ¬p^2 ∣ (r : ℕ)*(ceilIndex (r : ℕ) n+(j : ℕ)) := by
    intro p hp hpD hdiv
    apply hgood
    exact Or.inl ⟨p, hp, hpD, hread ▸ hdiv⟩
  have hdev : |((paperRestRecord d (C.D Y) (C.primes Y)
      (n+(C.site Y s r j : ℕ))).outsideActiveCount : ℤ)-vbar| ≤ (L0 : ℤ) := by
    by_contra hh
    exact hgood (Or.inr (lt_of_not_ge hh))
  refine ⟨hR, ((paperRestRecord d (C.D Y) (C.primes Y)
    (n+(C.site Y s r j : ℕ))).outsideActiveCount : ℤ), ?_, hdev⟩
  change ((C.paperDecodeSite Y s ((C.paperProtocol Y s).encode n)
    (C.site Y s r j)).expand (C.Q Y) s (C.site Y s r j : ℕ)).value d (r : ℕ) = _
  rw [C.paperDecodeSite_encode Y s n hn r j,
    paperEcapRestRecord_expand d (C.primes Y) hQ hn, hread]
  simpa only [zpow_natCast] using paperRestRecord_member_value d (C.primes Y)
    (C.dilation_pos r) hm hRactual hnosquare hS

/-- Paper: F:structure, the literal member test for the actual shared remainder.
-/
theorem withPaperRemainder_nonmember_bad {B : ℕ}
    (h : C.PaperParameters B)
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y)
    (Y s n : ℕ)
    (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s)
    (hS : ∀ p ∈ d.S₀, p ≤ C.D Y)
    (vbar : ℤ) (L0 : ℕ) (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y)))
    (hR : RoughAt (C.D Y) (ceilIndex (r : ℕ) s+(j : ℕ)))
    (hnot : ¬(C.withPaperRemainder pivot).PaperMember Y s
      ((C.withPaperRemainder pivot).remainder Y s n) vbar L0 r j) :
    paperMembershipBad d (C.D Y) (C.primes Y) vbar L0 (n+(C.site Y s r j : ℕ)) := by
  by_contra hbad
  exact hnot (C.withPaperRemainder_member_of_good h pivot Y s n hn hS vbar L0 r j hR hbad)

end ModelData

end LambertDigits.Normality.Divergence.Exponential
