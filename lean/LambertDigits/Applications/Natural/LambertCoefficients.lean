import LambertDigits.Resonance.Natural.Examples
import LambertDigits.Resonance.Natural.PhaseDiagram

/-!
Paper: cor:qlog-dichotomy (Corollary 9.2).

# Local q-logarithm coefficients with the correct signs

Passing to the extended class preserves every exceptional local factor,
including its value at valuation zero. For the negative base, precisely
this value is minus one at the prime two. The final identity uses the
actual divisor count and the existing coefficient of the plus Lambert series.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Applications.Classical

/-- Paper: cor:qlog-dichotomy (Corollary 9.2). A sign-preserving star witness: only ordinary factors use natural absolute values. -/
def signedStarData {a : ℕ} (d : LambertDigits.Binary.GeneralLocalData a) :
    LambertDigits.Resonance.ZeroBlocks.MStarData a :=
  { d.absStar with
    H := d.H
    H_zero := d.H_zero
    H_growth := d.H_growth }

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
theorem signedStarData_allActive {a : ℕ} (d : LambertDigits.Binary.GeneralLocalData a) :
    LambertDigits.Binary.AllPrimesActive (signedStarData d) := by
  intro p hp hnot
  exact ⟨hp, hnot⟩

/-- Paper: cor:qlog-dichotomy (Corollary 9.2). Nonnegative ordinary factors make this adapter preserve the signed coefficient. -/
theorem signedStarData_coeff {a : ℕ} (d : LambertDigits.Binary.GeneralLocalData a)
    (hG : ∀ p v, 0 ≤ d.G p v) (n : ℕ) :
    (signedStarData d).coeff n = d.coeff n := by
  change
    (∏ p ∈ d.S₀, d.H p (n.factorization p)) *
      (∏ p ∈ n.factorization.support \ d.S₀,
        ((d.G p (n.factorization p)).natAbs : ℤ)) =
    (∏ p ∈ d.S₀, d.H p (n.factorization p)) *
      (∏ p ∈ n.factorization.support \ d.S₀, d.G p (n.factorization p))
  congr 1
  apply Finset.prod_congr rfl
  intro p _hp
  rw [Int.natCast_natAbs, abs_of_nonneg (hG p _)]

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
theorem generalData_isMAllActive_of_nonneg {a : ℕ} (d : LambertDigits.Binary.GeneralLocalData a)
    (hG : ∀ p v, 0 ≤ d.G p v) :
    LambertDigits.Binary.IsMAllActive a d.coeff := by
  refine ⟨signedStarData d, signedStarData_allActive d, ?_⟩
  intro n _hn
  exact (signedStarData_coeff d hG n).symm

/-- Paper: cor:qlog-dichotomy (Corollary 9.2). The positive-base plus-Lambert coefficients belong to the all-active extended class. -/
theorem qLogPlus_isMAllActive :
    LambertDigits.Binary.IsMAllActive 2 LambertDigits.Binary.plusLambertCoeff := by
  have hG : ∀ p v, 0 ≤ LambertDigits.Binary.plusLambertData.G p v := by
    intro p v
    change 0 ≤ (v : ℤ) + 1
    positivity
  unfold LambertDigits.Binary.plusLambertCoeff
  simpa only [pow_one] using
    generalData_isMAllActive_of_nonneg LambertDigits.Binary.plusLambertData hG

/-- Paper: cor:qlog-dichotomy (Corollary 9.2). At the exceptional prime two the valuation-zero sign changes for a negative base. -/
def qLogMinusData : LambertDigits.Binary.GeneralLocalData (2 ^ 1) :=
  { LambertDigits.Binary.plusLambertData with
    H := fun _ v => if v = 0 then (-1 : ℤ) else 1 - (v : ℤ)
    H_zero := by intro p hp; norm_num
    H_growth := by
      intro p hp v
      by_cases hv : v = 0
      · subst v
        norm_num [LambertDigits.Binary.plusLambertData]
      · simpa [LambertDigits.Binary.plusLambertData, hv] using
          LambertDigits.Binary.plusLambertData.H_growth p hp v }

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
def qLogMinusCoeff (n : ℕ) : ℤ := qLogMinusData.coeff n

/-- Paper: cor:qlog-dichotomy (Corollary 9.2). The exact negative-base coefficients have the same ordinary prime value two. -/
theorem qLogMinus_isMAllActive : LambertDigits.Binary.IsMAllActive 2 qLogMinusCoeff := by
  have hG : ∀ p v, 0 ≤ qLogMinusData.G p v := by
    intro p v
    change 0 ≤ (v : ℤ) + 1
    positivity
  unfold qLogMinusCoeff
  simpa only [pow_one] using
    generalData_isMAllActive_of_nonneg qLogMinusData hG

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
theorem qLogMinusCoeff_eq_local (n : ℕ) :
    qLogMinusCoeff n =
      (if n.factorization 2 = 0 then (-1 : ℤ)
       else 1 - (n.factorization 2 : ℤ)) * LambertDigits.Binary.oddDivisorProduct n := by
  simp [qLogMinusCoeff, LambertDigits.Binary.GeneralLocalData.coeff,
    qLogMinusData, LambertDigits.Binary.plusLambertData, LambertDigits.Binary.oddDivisorProduct,
    Finset.sdiff_singleton_eq_erase]

/-- Paper: cor:qlog-dichotomy (Corollary 9.2). Dividing an even integer by two leaves all other prime valuations unchanged. -/
theorem factorization_half_erase_two {n : ℕ} (hdiv : 2 ∣ n) :
    (n / 2).factorization.erase 2 = n.factorization.erase 2 := by
  have hf (p : ℕ) : (n / 2).factorization p =
      n.factorization p - (if p = 2 then 1 else 0) := by
    rw [Nat.factorization_div hdiv, Finsupp.tsub_apply, Nat.prime_two.factorization]
    simp [Finsupp.single_apply, eq_comm]
  ext p
  by_cases hp : p = 2
  · subst p
    simp
  · simp [Finsupp.erase_ne hp, hf p, hp]

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
theorem oddDivisorProduct_eq_erase_prod (n : ℕ) :
    LambertDigits.Binary.oddDivisorProduct n =
      (n.factorization.erase 2).prod (fun _ v => (v : ℤ) + 1) := by
  rw [LambertDigits.Binary.oddDivisorProduct, Finsupp.prod, Finsupp.support_erase]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Finsupp.erase_ne (Finset.mem_erase.mp hp).1]

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), reused local data or identity. -/
theorem oddDivisorProduct_half {n : ℕ} (hdiv : 2 ∣ n) :
    LambertDigits.Binary.oddDivisorProduct (n / 2) = LambertDigits.Binary.oddDivisorProduct n := by
  rw [oddDivisorProduct_eq_erase_prod (n / 2), oddDivisorProduct_eq_erase_prod n,
    factorization_half_erase_two hdiv]

/-- Paper: cor:qlog-dichotomy (Corollary 9.2). Literal coefficient identity for the negative-base plus-Lambert series. -/
theorem qLogMinusCoeff_eq_tau_even {n : ℕ} (hn : 0 < n) :
    qLogMinusCoeff n = -LambertDigits.Resonance.ZeroBlocks.tauCoefficients n +
      (if 2 ∣ n then LambertDigits.Resonance.ZeroBlocks.tauCoefficients (n / 2) +
        LambertDigits.Binary.plusLambertCoeff (n / 2) else 0) := by
  rw [qLogMinusCoeff_eq_local, LambertDigits.Binary.tauCoefficients_eq_two_factor hn]
  by_cases hdiv : 2 ∣ n
  · have hv : 1 ≤ n.factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hn)).mp hdiv
    have hv0 : n.factorization 2 ≠ 0 := by omega
    have hval : ((n / 2).factorization 2 : ℤ) = (n.factorization 2 : ℤ) - 1 := by
      rw [Nat.factorization_div hdiv, Finsupp.tsub_apply,
        Nat.prime_two.factorization_self, Nat.cast_sub hv, Nat.cast_one]
    rw [if_neg hv0, if_pos hdiv, LambertDigits.Binary.tauCoefficients_half_eq hn hdiv,
      LambertDigits.Binary.plusLambertCoeff_eq_local, oddDivisorProduct_half hdiv, hval]
    ring
  · have hv : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hdiv
    simp [hdiv, hv]

#print axioms signedStarData_coeff
#print axioms generalData_isMAllActive_of_nonneg
#print axioms qLogPlus_isMAllActive
#print axioms qLogMinus_isMAllActive
#print axioms qLogMinusCoeff_eq_local
#print axioms factorization_half_erase_two
#print axioms oddDivisorProduct_half
#print axioms qLogMinusCoeff_eq_tau_even

end LambertDigits.Applications.Classical
