import LambertDigits.Thin.CRTCounting
import LambertDigits.Thin.SparseConstruction
import Mathlib.Data.Fintype.BigOperators

/-! # The conditional σ distribution in Lemma

N remains fixed in this module. Independence of the prime coordinates is
a finite product count proved from the Chinese remainder theorem.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

theorem piFinset_coordinate_filter_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} (A : ∀ i, Finset (κ i)) (E : ∀ i, κ i → Prop)
    [∀ i, DecidablePred (E i)] :
    ((Fintype.piFinset A).filter fun x => ∀ i, E i (x i)).card =
      ∏ i, ((A i).filter (E i)).card := by
  have he : (Fintype.piFinset A).filter (fun x => ∀ i, E i (x i)) =
      Fintype.piFinset (fun i => (A i).filter (E i)) := by
    ext x
    simp only [mem_filter, Fintype.mem_piFinset, forall_and]
  rw [he, Fintype.card_piFinset]

theorem piFinset_coordinate_proportion_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} (A : ∀ i, Finset (κ i)) (E : ∀ i, κ i → Prop)
    [∀ i, DecidablePred (E i)] :
    (((Fintype.piFinset A).filter fun x => ∀ i, E i (x i)).card : ℝ) /
      (Fintype.piFinset A).card =
      ∏ i, (((A i).filter (E i)).card : ℝ) / (A i).card := by
  rw [piFinset_coordinate_filter_card, Fintype.card_piFinset]
  push_cast
  rw [prod_div_distrib]

/-- Restricting selected independent coordinates to at most one allowed value. -/
theorem piFinset_restricted_proportion_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} (A : ∀ i, Finset (κ i)) (hA : ∀ i, (A i).Nonempty)
    (J : Finset ι) (E : ∀ i, κ i → Prop) [∀ i, DecidablePred (E i)]
    (hE : ∀ i ∈ J, ((A i).filter (E i)).card ≤ 1) :
    (((Fintype.piFinset A).filter fun x => ∀ i ∈ J, E i (x i)).card : ℝ) /
      (Fintype.piFinset A).card ≤ ∏ i ∈ J, (1 : ℝ) / (A i).card := by
  rw [piFinset_coordinate_proportion_eq A (fun i x => i ∈ J → E i x)]
  calc
    _ ≤ ∏ i, if i ∈ J then (1 : ℝ) / (A i).card else 1 := by
      apply prod_le_prod₀
      · intro i hi
        positivity
      · intro i hi
        by_cases hiJ : i ∈ J
        · simp only [hiJ, true_implies, if_true]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hE i hiJ)
            (Nat.cast_nonneg _)
        · have hc : ((A i).card : ℝ) ≠ 0 := by exact_mod_cast (hA i).card_ne_zero
          simp only [hiJ, false_implies, filter_true, if_false, div_self hc, le_refl]
    _ = _ := prod_ite_mem_eq J _

/-- A finite equivalence transports arbitrary coordinate sample sets exactly. -/
theorem equiv_pi_sample_card {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, DecidableEq (κ i)]
    (e : α ≃ (∀ i, κ i)) (A : ∀ i, Finset (κ i)) :
    (univ.filter fun x => ∀ i, e x i ∈ A i).card = (Fintype.piFinset A).card := by
  apply card_bij (fun x _ => e x)
  · intro x hx
    exact Fintype.mem_piFinset.mpr (mem_filter.mp hx).2
  · intro x hx y hy he
    exact e.injective he
  · intro x hx
    refine ⟨e.symm x, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply x⟩
    simpa only [e.apply_symm_apply] using Fintype.mem_piFinset.mp hx

/-- One extra power of p contributes exactly the residue modulus p after the
progression coefficient M is cancelled. -/
theorem gcd_next_primePower (M p : ℕ) (hM : 0 < M) (hp : p.Prime) :
    Nat.gcd (p ^ (M.factorization p + 1)) M = p ^ M.factorization p := by
  let k := M.factorization p
  let q := M / p ^ k
  have hMsplit : M = p ^ k * q := (Nat.mul_div_cancel' (Nat.ordProj_dvd M p)).symm
  have hcop : Nat.Coprime p q := Nat.coprime_ordCompl hp hM.ne'
  calc
    Nat.gcd (p ^ (M.factorization p + 1)) M = Nat.gcd (p ^ k * p) (p ^ k * q) := by
      change Nat.gcd (p ^ (k + 1)) M = _
      rw [pow_succ, hMsplit]
    _ = p ^ k * Nat.gcd p q := Nat.gcd_mul_left _ _ _
    _ = p ^ M.factorization p := by rw [hcop.gcd_eq_one, mul_one]

theorem next_primePower_quotient (M p : ℕ) (hM : 0 < M) (hp : p.Prime) :
    p ^ (M.factorization p + 1) / Nat.gcd (p ^ (M.factorization p + 1)) M = p := by
  rw [gcd_next_primePower M p hM hp, pow_succ]
  exact Nat.mul_div_right _ (pow_pos hp.pos _)

/-- At most one residue modulo p can be forbidden by the next-power condition. -/
theorem next_primePower_solution_unique {M p : ℕ} (hM : 0 < M) (hp : p.Prime)
    (n : ℤ) {s t : ℤ}
    (hs : (p : ℤ) ^ (M.factorization p + 1) ∣ n + (M : ℤ) * s)
    (ht : (p : ℤ) ^ (M.factorization p + 1) ∣ n + (M : ℤ) * t) :
    s ≡ t [ZMOD (p : ℤ)] := by
  have hs' : ((p ^ (M.factorization p + 1) : ℕ) : ℤ) ∣ n + s * M := by
    simpa only [Nat.cast_pow, mul_comm] using hs
  have ht' : ((p ^ (M.factorization p + 1) : ℕ) : ℤ) ∣ n + t * M := by
    simpa only [Nat.cast_pow, mul_comm] using ht
  have h := progression_solutions_modEq (pow_pos hp.pos _) hs' ht'
  rwa [next_primePower_quotient M p hM hp] at h

/-- The next-power divisibility test only depends on sigma modulo p. -/
theorem next_primePower_dvd_iff_of_modEq {M p : ℕ}
    (n : ℤ) {s t : ℤ} (hst : s ≡ t [ZMOD (p : ℤ)]) :
    ((p : ℤ) ^ (M.factorization p + 1) ∣ n + (M : ℤ) * s) ↔
      (p : ℤ) ^ (M.factorization p + 1) ∣ n + (M : ℤ) * t := by
  have hpow : p ^ (M.factorization p + 1) ∣ M * p := by
    rw [pow_succ]
    exact Nat.mul_dvd_mul (Nat.ordProj_dvd M p) (dvd_refl p)
  have hpowZ : (p : ℤ) ^ (M.factorization p + 1) ∣ (M : ℤ) * p := by
    exact_mod_cast hpow
  have hm : (M : ℤ) * s ≡ (M : ℤ) * t [ZMOD (M : ℤ) * p] := hst.mul_left'
  have hn := (hm.of_dvd hpowZ).add_left n
  constructor
  · intro hs
    exact Int.modEq_zero_iff_dvd.mp (hn.symm.trans hs.modEq_zero_int)
  · intro ht
    exact Int.modEq_zero_iff_dvd.mp (hn.trans ht.modEq_zero_int)

instance smallPrime_neZero {z : ℕ} (p : smallPrimes z) : NeZero (p : ℕ) :=
  ⟨(mem_smallPrimes.mp p.property).1.ne_zero⟩

instance smallPrimeProduct_neZero (z : ℕ) : NeZero (smallPrimeProduct z) :=
  ⟨(smallPrimeProduct_pos z).ne'⟩

def sigmaPrimeAllowed (M : ℕ) (N : ℤ) {z : ℕ} (p : smallPrimes z) :
    Finset (ZMod (p : ℕ)) :=
  univ.filter fun r =>
    (p.val : ℤ) ^ (M.factorization p.val) ∣ N →
      ¬ (p.val : ℤ) ^ (M.factorization p.val + 1) ∣ N + (M : ℤ) * r.val

theorem sigmaPrimeAllowed_card_ge {M z : ℕ} (hM : 0 < M) (N : ℤ)
    (p : smallPrimes z) : p.val - 1 ≤ (sigmaPrimeAllowed M N p).card := by
  let E : ZMod p.val → Prop := fun r =>
    (p.val : ℤ) ^ (M.factorization p.val) ∣ N ∧
      (p.val : ℤ) ^ (M.factorization p.val + 1) ∣ N + (M : ℤ) * r.val
  have hbad : (univ.filter E).card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr s hs
    have h := next_primePower_solution_unique hM (mem_smallPrimes.mp p.property).1 N
      (mem_filter.mp hr).2.2 (mem_filter.mp hs).2.2
    have he := (ZMod.intCast_eq_intCast_iff (r.val : ℤ) (s.val : ℤ) p.val).mpr h
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using he
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (ZMod p.val))) E
  have he : (univ.filter fun r => ¬ E r) = sigmaPrimeAllowed M N p := by
    ext r
    simp only [mem_filter, mem_univ, true_and, E, not_and, sigmaPrimeAllowed]
  rw [he, card_univ, ZMod.card] at hsum
  omega

theorem sigmaPrimeAllowed_nonempty {M z : ℕ} (hM : 0 < M) (N : ℤ)
    (p : smallPrimes z) : (sigmaPrimeAllowed M N p).Nonempty := by
  apply card_pos.mp
  have hp := (mem_smallPrimes.mp p.property).1.two_le
  have h := sigmaPrimeAllowed_card_ge hM N p
  omega

theorem smallPrimes_pairwise_coprime (z : ℕ) :
    Pairwise (fun p q : smallPrimes z => Nat.Coprime p.val q.val) := by
  intro p q hpq
  apply (Nat.coprime_primes (mem_smallPrimes.mp p.property).1
    (mem_smallPrimes.mp q.property).1).mpr
  intro he
  exact hpq (Subtype.ext he)

/-- The actual CRT equivalence for the prime factors appearing in P. -/
def smallPrimeCRT (z : ℕ) : ZMod (smallPrimeProduct z) ≃+*
    (∀ p : smallPrimes z, ZMod p.val) :=
  (ZMod.ringEquivCongr (show smallPrimeProduct z = ∏ p : smallPrimes z, p.val by
    exact (prod_coe_sort (smallPrimes z) (fun p : ℕ => p)).symm)).trans
      (ZMod.prodEquivPi (fun p : smallPrimes z => p.val) (smallPrimes_pairwise_coprime z))

@[simp] theorem smallPrimeCRT_intCast (z : ℕ) (n : ℤ) (p : smallPrimes z) :
    smallPrimeCRT z (n : ZMod (smallPrimeProduct z)) p = (n : ZMod p.val) := by
  rw [map_intCast]
  rfl

theorem sigmaPrimeAllowed_mem_iff (M : ℕ) (N : ℤ) {z : ℕ}
    (p : smallPrimes z) (σ : ℤ) :
    (σ : ZMod p.val) ∈ sigmaPrimeAllowed M N p ↔
      ((p.val : ℤ) ^ (M.factorization p.val) ∣ N →
        ¬ (p.val : ℤ) ^ (M.factorization p.val + 1) ∣ N + (M : ℤ) * σ) := by
  have hmod : (((σ : ZMod p.val).val : ℕ) : ℤ) ≡ σ [ZMOD (p.val : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [sigmaPrimeAllowed, mem_filter, mem_univ, true_and]
  rw [next_primePower_dvd_iff_of_modEq N hmod]

theorem allowedSigma_mem_iff (M z : ℕ) (N σ : ℤ) :
    σ ∈ allowedSigma M z N ↔
      σ ∈ Ico (0 : ℤ) (smallPrimeProduct z : ℤ) ∧
        ∀ p : smallPrimes z, (σ : ZMod p.val) ∈ sigmaPrimeAllowed M N p := by
  constructor
  · intro hσ
    obtain ⟨hI, h⟩ := mem_filter.mp hσ
    refine ⟨hI, ?_⟩
    intro p
    exact (sigmaPrimeAllowed_mem_iff M N p σ).mpr (h p.val p.property)
  · rintro ⟨hI, h⟩
    refine mem_filter.mpr ⟨hI, ?_⟩
    intro p hp
    exact (sigmaPrimeAllowed_mem_iff M N ⟨p, hp⟩ σ).mp (h ⟨p, hp⟩)

/-- Exact CRT factorization of the conditional sample size, for each fixed N. -/
theorem allowedSigma_card (M z : ℕ) (N : ℤ) :
    (allowedSigma M z N).card =
      ∏ p : smallPrimes z, (sigmaPrimeAllowed M N p).card := by
  have he : allowedSigma M z N =
      (Ico (0 : ℤ) (smallPrimeProduct z : ℤ)).filter fun (σ : ℤ) =>
        ∀ p : smallPrimes z,
          smallPrimeCRT z (σ : ZMod (smallPrimeProduct z)) p ∈ sigmaPrimeAllowed M N p := by
    ext σ
    simp only [allowedSigma_mem_iff, mem_filter, smallPrimeCRT_intCast]
  rw [he, int_Ico_cast_filter_card (Q := smallPrimeProduct z)
    (fun x => ∀ p : smallPrimes z, smallPrimeCRT z x p ∈ sigmaPrimeAllowed M N p)]
  have hc := equiv_pi_sample_card (smallPrimeCRT z).toEquiv (fun p => sigmaPrimeAllowed M N p)
  rw [Fintype.card_piFinset] at hc
  convert hc using 1 <;> congr

theorem allowedSigma_nonempty {M : ℕ} (hM : 0 < M) (z : ℕ) (N : ℤ) :
    (allowedSigma M z N).Nonempty := by
  apply card_pos.mp
  rw [allowedSigma_card]
  exact prod_pos (fun p _ => (sigmaPrimeAllowed_nonempty hM N p).card_pos)

/-- Exact counting of any further coordinate conditions inside the conditional
sigma sample. This is the formal conditional-independence calculation. -/
theorem allowedSigma_coordinate_filter_card (M z : ℕ) (N : ℤ)
    (E : ∀ p : smallPrimes z, ZMod p.val → Prop) [∀ p, DecidablePred (E p)] :
    ((allowedSigma M z N).filter fun σ =>
      ∀ p : smallPrimes z, E p (σ : ZMod p.val)).card =
      ∏ p : smallPrimes z, ((sigmaPrimeAllowed M N p).filter (E p)).card := by
  have he : (allowedSigma M z N).filter (fun σ =>
      ∀ p : smallPrimes z, E p (σ : ZMod p.val)) =
      (Ico (0 : ℤ) (smallPrimeProduct z : ℤ)).filter fun (σ : ℤ) =>
        ∀ p : smallPrimes z,
          smallPrimeCRT z (σ : ZMod (smallPrimeProduct z)) p ∈
            (sigmaPrimeAllowed M N p).filter (E p) := by
    ext σ
    simp only [mem_filter, allowedSigma_mem_iff, smallPrimeCRT_intCast, forall_and,
      and_assoc]
  rw [he, int_Ico_cast_filter_card (Q := smallPrimeProduct z)
    (fun x => ∀ p : smallPrimes z,
      smallPrimeCRT z x p ∈ (sigmaPrimeAllowed M N p).filter (E p))]
  have hc := equiv_pi_sample_card (smallPrimeCRT z).toEquiv
    (fun p => (sigmaPrimeAllowed M N p).filter (E p))
  rw [Fintype.card_piFinset] at hc
  convert hc using 1 <;> congr

theorem allowedSigma_coordinate_proportion_eq (M z : ℕ) (N : ℤ)
    (E : ∀ p : smallPrimes z, ZMod p.val → Prop) [∀ p, DecidablePred (E p)] :
    (((allowedSigma M z N).filter fun σ =>
      ∀ p : smallPrimes z, E p (σ : ZMod p.val)).card : ℝ) / (allowedSigma M z N).card =
      ∏ p : smallPrimes z,
        (((sigmaPrimeAllowed M N p).filter (E p)).card : ℝ) /
          (sigmaPrimeAllowed M N p).card := by
  rw [allowedSigma_coordinate_filter_card, allowedSigma_card]
  push_cast
  rw [prod_div_distrib]

/-- Each selected prime coordinate costs at most 1/(p-1), conditional on N. -/
theorem allowedSigma_restricted_proportion_le {M z : ℕ} (hM : 0 < M) (N : ℤ)
    (J : Finset (smallPrimes z)) (E : ∀ p : smallPrimes z, ZMod p.val → Prop)
    [∀ p, DecidablePred (E p)]
    (hE : ∀ p ∈ J, ((sigmaPrimeAllowed M N p).filter (E p)).card ≤ 1) :
    (((allowedSigma M z N).filter fun σ =>
      ∀ p ∈ J, E p (σ : ZMod p.val)).card : ℝ) / (allowedSigma M z N).card ≤
      ∏ p ∈ J, (1 : ℝ) / ((p.val : ℝ) - 1) := by
  have he := allowedSigma_coordinate_proportion_eq M z N (fun p r => p ∈ J → E p r)
  have hpi := piFinset_restricted_proportion_le (fun p => sigmaPrimeAllowed M N p)
    (sigmaPrimeAllowed_nonempty hM N) J E hE
  rw [piFinset_coordinate_proportion_eq (fun p => sigmaPrimeAllowed M N p)
    (fun p r => p ∈ J → E p r)] at hpi
  apply le_trans (he.trans_le hpi)
  apply prod_le_prod₀
  · intro p hp
    positivity
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p.val := by
      exact_mod_cast (mem_smallPrimes.mp p.property).1.two_le
    have hc := sigmaPrimeAllowed_card_ge hM N p
    have hcr : (p.val : ℝ) - 1 ≤ (sigmaPrimeAllowed M N p).card := by
      have hp1 : 1 ≤ p.val := (mem_smallPrimes.mp p.property).1.one_le
      have hc' : ((p.val - 1 : ℕ) : ℝ) ≤ (sigmaPrimeAllowed M N p).card := by
        exact_mod_cast hc
      rwa [Nat.cast_sub hp1, Nat.cast_one] at hc'
    exact one_div_le_one_div_of_le (by linarith) hcr

theorem sigma_next_primePower_filter_card_le_one {M z : ℕ} (hM : 0 < M)
    (n : ℤ) (p : smallPrimes z) (A : Finset (ZMod p.val)) :
    (A.filter fun r =>
      (p.val : ℤ) ^ (M.factorization p.val + 1) ∣ n + (M : ℤ) * r.val).card ≤ 1 := by
  apply card_le_one.mpr
  intro r hr s hs
  have h := next_primePower_solution_unique hM (mem_smallPrimes.mp p.property).1 n
    (mem_filter.mp hr).2 (mem_filter.mp hs).2
  have he := (ZMod.intCast_eq_intCast_iff (r.val : ℤ) (s.val : ℤ) p.val).mpr h
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using he

/-- The conditional prime-power event bound used in the third single-element
estimate of Lemma. N is fixed throughout this statement.
-/
theorem allowedSigma_primePower_proportion_le {M z : ℕ} (hM : 0 < M)
    (N i : ℤ) (J : Finset (smallPrimes z)) :
    (((allowedSigma M z N).filter fun σ => ∀ p ∈ J,
      (p.val : ℤ) ^ (M.factorization p.val + 1) ∣ N + (M : ℤ) * σ + i).card : ℝ) /
      (allowedSigma M z N).card ≤
      ∏ p ∈ J, (1 : ℝ) / ((p.val : ℝ) - 1) := by
  have hrepr (p : smallPrimes z) (σ : ℤ) :
      ((p.val : ℤ) ^ (M.factorization p.val + 1) ∣
        (N + i) + (M : ℤ) * (σ : ZMod p.val).val) ↔
      (p.val : ℤ) ^ (M.factorization p.val + 1) ∣ N + (M : ℤ) * σ + i := by
    have hmod : (((σ : ZMod p.val).val : ℕ) : ℤ) ≡ σ [ZMOD (p.val : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [next_primePower_dvd_iff_of_modEq (N + i) hmod]
    have he : (N + i) + (M : ℤ) * σ = N + (M : ℤ) * σ + i := by ring
    rw [he]
  have h := allowedSigma_restricted_proportion_le hM N J
    (fun p r => (p.val : ℤ) ^ (M.factorization p.val + 1) ∣ (N + i) + (M : ℤ) * r.val)
    (fun p hp => sigma_next_primePower_filter_card_le_one hM (N + i) p _)
  simpa only [hrepr] using h

end LambertDigits.Thin

#print axioms LambertDigits.Thin.piFinset_restricted_proportion_le
#print axioms LambertDigits.Thin.sigmaPrimeAllowed_nonempty
#print axioms LambertDigits.Thin.allowedSigma_nonempty
#print axioms LambertDigits.Thin.allowedSigma_primePower_proportion_le
