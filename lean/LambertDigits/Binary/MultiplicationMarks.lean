import LambertDigits.Binary.FiniteEncoding
import LambertDigits.Binary.ProxyPhases
import Mathlib.Data.Nat.ModEq

/-!
# Arithmetic finite marks for the source substitution `N = r*n`

Multiplication by a fixed integer changes omega by a bounded finite local
mark. Retaining sufficiently many exceptional valuations of the multiplied
source determines the original finite configuration, the correction, and
the source phase. The auxiliary local datum only enlarges the exceptional
set and preserves every actual local factor. The restriction to sources
divisible by r is a separate finite label test: the stretched sequence
1_{r|N} g(N/r) is never asserted to be a GeneralLocalData datum.
These are arithmetic identities only; no progression hitting limit is
assumed or claimed in this module.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary.MultiplicationMarks
open FiniteEncoding

def exponentBudget (r : ℕ) : ℕ :=
  ∑ p ∈ r.factorization.support, r.factorization p

theorem factorization_le_exponentBudget (r p : ℕ) :
    r.factorization p ≤ exponentBudget r := by
  by_cases hp : r.factorization p = 0
  · simp [hp]
  · exact single_le_sum (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hp)

def omegaCorrection (r n : ℕ) : ℕ :=
  (r.factorization.support \ n.factorization.support).card

theorem omegaCorrection_le (r n : ℕ) :
    omegaCorrection r n ≤ LambertDigits.Digits.Laws.omega r := by
  rw [omega_eq_support_card]
  exact card_le_card sdiff_subset

theorem omega_mul_eq_add_correction {r n : ℕ} (hr : r ≠ 0) (hn : n ≠ 0) :
    LambertDigits.Digits.Laws.omega (r * n) = LambertDigits.Digits.Laws.omega n + omegaCorrection r n := by
  have hset : (r.primeFactors ∪ n.primeFactors) =
      (r.primeFactors \ n.primeFactors) ∪ n.primeFactors := by
    ext p
    simp only [mem_union, mem_sdiff]
    tauto
  simp only [omega_eq_support_card, omegaCorrection, Nat.support_factorization,
    Nat.primeFactors_mul hr hn]
  rw [hset, card_union_of_disjoint sdiff_disjoint]
  exact Nat.add_comm _ _

/-- The full rational-slope proxy cell is an ordinary binary proxy height
at the multiplied source, followed by a bounded finite local shift. -/
theorem raw_proxyHeight_mul_source {r n : ℕ} (hr : r ≠ 0) (hn : n ≠ 0) (t : ℕ) :
    (r : ℤ) * proxyHeight r t n - (proxySubcell r t n : ℤ) =
      proxyHeight 1 t (r * n) + (t : ℤ) * omegaCorrection r n := by
  have hraw := proxy_lattice_identity r t n
  have hω : (LambertDigits.Digits.Laws.omega (r * n) : ℤ) =
      (LambertDigits.Digits.Laws.omega n : ℤ) + omegaCorrection r n := by
    exact_mod_cast omega_mul_eq_add_correction hr hn
  have hheight : proxyHeight 1 t (r * n) =
      (r : ℤ) * n - (t : ℤ) *
        ((LambertDigits.Digits.Laws.omega n : ℤ) + omegaCorrection r n) := by
    simp only [proxyHeight, Nat.div_one, Nat.cast_mul, hω]
  rw [hheight]
  nlinarith

theorem multiplied_sourcePhase {r t n m : ℕ} (ht : 0 < t)
    (hphase : (r * n) % t = (r * m) % t) :
    n % phasePeriod r t = m % phasePeriod r t := by
  have hh : Nat.ModEq t (r * n) (r * m) := hphase
  simpa only [Nat.ModEq, phasePeriod, Nat.gcd_comm] using hh.cancel_left_div_gcd ht

theorem exceptional_config_coordinate {T : Finset ℕ} {K N M p : ℕ} (hp : p ∈ T)
    (hcfg : finiteValuationConfig T T K N = finiteValuationConfig T T K M) :
    min (N.factorization p) (K + 1) = min (M.factorization p) (K + 1) := by
  have hh := congrArg (fun f : FiniteValuationConfig T T K => (f ⟨p, hp⟩).val) hcfg
  simpa only [finiteValuationConfig, valuationCategory, hp, ↓reduceIte] using hh

/-- Sufficiently fine exceptional data of `r*n` determines the original
ordinary/exceptional configuration of `n`, including valuation zero. -/
theorem configuration_of_multiplied_configuration
    {sites S₀ T : Finset ℕ} {r n m k K : ℕ}
    (hr : r ≠ 0) (hn : n ≠ 0) (hm : m ≠ 0)
    (hsub : sites ⊆ T) (hK : k + exponentBudget r ≤ K)
    (hcfg : finiteValuationConfig T T K (r * n) =
      finiteValuationConfig T T K (r * m)) :
    finiteValuationConfig sites S₀ k n = finiteValuationConfig sites S₀ k m := by
  funext p
  apply Fin.ext
  have hh := exceptional_config_coordinate (hsub p.property) hcfg
  simp only [Nat.factorization_mul hr hn, Nat.factorization_mul hr hm,
    Finsupp.add_apply] at hh
  have hpbound := factorization_le_exponentBudget r p.val
  dsimp only [finiteValuationConfig, valuationCategory]
  split_ifs <;> omega

/-- The finite record also decides whether its source is a multiple of r. -/
theorem divides_iff_of_exceptional_configuration
    {T : Finset ℕ} {r N M K : ℕ}
    (hr : r ≠ 0) (hN : N ≠ 0) (hM : M ≠ 0)
    (hsub : r.factorization.support ⊆ T) (hK : exponentBudget r ≤ K)
    (hcfg : finiteValuationConfig T T K N = finiteValuationConfig T T K M) :
    r ∣ N ↔ r ∣ M := by
  rw [← Nat.factorization_le_iff_dvd hr hN, ← Nat.factorization_le_iff_dvd hr hM]
  change (∀ p, r.factorization p ≤ N.factorization p) ↔
    (∀ p, r.factorization p ≤ M.factorization p)
  have hcoord (p : ℕ) : r.factorization p ≤ N.factorization p ↔
      r.factorization p ≤ M.factorization p := by
    by_cases hp : r.factorization p = 0
    · simp only [hp, Nat.zero_le, iff_true]
    · have hh := exceptional_config_coordinate
        (hsub (Finsupp.mem_support_iff.mpr hp)) hcfg
      have hpbound := factorization_le_exponentBudget r p
      omega
  exact forall_congr' hcoord

theorem correction_of_multiplied_configuration
    {T : Finset ℕ} {r n m K : ℕ}
    (hr : r ≠ 0) (hn : n ≠ 0) (hm : m ≠ 0)
    (hsub : r.factorization.support ⊆ T) (hK : exponentBudget r ≤ K)
    (hcfg : finiteValuationConfig T T K (r * n) =
      finiteValuationConfig T T K (r * m)) :
    omegaCorrection r n = omegaCorrection r m := by
  apply congrArg Finset.card
  ext p
  by_cases hp : p ∈ r.factorization.support
  · have hh := exceptional_config_coordinate (hsub hp) hcfg
    simp only [Nat.factorization_mul hr hn, Nat.factorization_mul hr hm,
      Finsupp.add_apply] at hh
    have hpbound := factorization_le_exponentBudget r p
    have hz : n.factorization p = 0 ↔ m.factorization p = 0 := by omega
    simp only [mem_sdiff, hp, true_and, Finsupp.mem_support_iff, not_not, hz]
  · simp only [mem_sdiff, hp, false_and]

/-- Equality of two actual multiplied finite labels fixes every datum
needed for the original rational-slope marked point process. -/
theorem multiplied_label_determines_original
    {sites S₀ T : Finset ℕ} {r t n m k K : ℕ}
    (hr : r ≠ 0) (ht : 0 < t) (hn : n ≠ 0) (hm : m ≠ 0)
    (hsub : sites ⊆ T) (hrsub : r.factorization.support ⊆ T)
    (hK : k + exponentBudget r ≤ K)
    (hlabel : finiteValuationLabel T T K t (r * n) =
      finiteValuationLabel T T K t (r * m)) :
    finiteValuationLabel sites S₀ k (phasePeriod r t) n =
      finiteValuationLabel sites S₀ k (phasePeriod r t) m ∧
      omegaCorrection r n = omegaCorrection r m := by
  have hcfg := congrArg Prod.fst hlabel
  have hphase := congrArg Prod.snd hlabel
  refine ⟨Prod.ext
    (configuration_of_multiplied_configuration hr hn hm hsub hK hcfg)
    (multiplied_sourcePhase ht hphase), ?_⟩
  exact correction_of_multiplied_configuration hr hn hm hrsub (by omega) hcfg

#print axioms omega_mul_eq_add_correction
#print axioms raw_proxyHeight_mul_source
#print axioms multiplied_label_determines_original

end LambertDigits.Binary.MultiplicationMarks

namespace LambertDigits.Binary

/-- Promote any further finite set of primes to exceptional status. The
actual local factor is preserved at every prime and valuation; the new
exceptional slots use the original ordinary factor where appropriate. -/
def GeneralLocalData.enlargeExceptional {a : ℕ} (d : GeneralLocalData a)
    (T : Finset ℕ) (hsub : d.S₀ ⊆ T) (hprime : ∀ p ∈ T, Nat.Prime p) :
    GeneralLocalData a where
  two_le_a := d.two_le_a
  S₀ := T
  S₀_prime := hprime
  G := d.G
  H := d.localFactor
  G_zero := fun p hp hpT => d.G_zero p hp (fun h => hpT (hsub h))
  G_one := fun p hp hpT => d.G_one p hp (fun h => hpT (hsub h))
  H_zero := by
    intro p hpT
    by_cases hp : p ∈ d.S₀
    · simpa only [GeneralLocalData.localFactor, if_pos hp] using d.H_zero p hp
    · simp only [GeneralLocalData.localFactor, if_neg hp,
        d.G_zero p (hprime p hpT) hp]
      norm_num
  K := d.K
  two_le_K := d.two_le_K
  C := fun p => if p ∈ d.S₀ then d.C p else 1
  one_le_C := by
    intro p hpT
    split_ifs with hp
    · exact d.one_le_C p hp
    · exact le_rfl
  G_growth := fun p hp hpT => d.G_growth p hp (fun h => hpT (hsub h))
  H_growth := by
    intro p hpT v
    by_cases hp : p ∈ d.S₀
    · simpa only [GeneralLocalData.localFactor, if_pos hp] using d.H_growth p hp v
    · simpa only [GeneralLocalData.localFactor, if_neg hp, one_mul] using
        d.G_growth p (hprime p hpT) hp v

@[simp] theorem GeneralLocalData.enlargeExceptional_S₀ {a : ℕ} (d : GeneralLocalData a)
    (T : Finset ℕ) (hsub : d.S₀ ⊆ T) (hprime : ∀ p ∈ T, Nat.Prime p) :
    (d.enlargeExceptional T hsub hprime).S₀ = T := rfl

theorem GeneralLocalData.enlargeExceptional_localFactor {a : ℕ} (d : GeneralLocalData a)
    (T : Finset ℕ) (hsub : d.S₀ ⊆ T) (hprime : ∀ p ∈ T, Nat.Prime p) (p v : ℕ) :
    (d.enlargeExceptional T hsub hprime).localFactor p v = d.localFactor p v := by
  by_cases hpT : p ∈ T
  · change (if p ∈ T then d.localFactor p v else d.G p v) = d.localFactor p v
    rw [if_pos hpT]
  · have hp : p ∉ d.S₀ := fun h => hpT (hsub h)
    simp only [GeneralLocalData.localFactor, GeneralLocalData.enlargeExceptional,
      if_neg hpT, if_neg hp]

#print axioms GeneralLocalData.enlargeExceptional
#print axioms GeneralLocalData.enlargeExceptional_localFactor

end LambertDigits.Binary
