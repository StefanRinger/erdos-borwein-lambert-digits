import LambertDigits.Binary.MultiplicationDecoder
import LambertDigits.Binary.FiniteDensities

/-!
# Exact finite density sums for the multiplied-source decoder

The common counting endpoint is r times the product of the two explicit
label periods. Positive periodic frequencies are exact at this endpoint.
The literal bijection n ↦ r*n therefore gives the factor 1/r without any
extra density, independence, or progression-hitting assumption.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary.MultiplicationMarks
set_option backward.isDefEq.respectTransparency false
open FiniteEncoding

theorem positiveLabelFrequency_period_mul {A : Type*} (f : ℕ → A)
    (P : A → Prop) {L m : ℕ} (hL : 0 < L) (hm : 0 < m)
    (hper : Function.Periodic (fun n => f (n + 1)) L) :
    positiveLabelFrequency f P (L * m) = positiveLabelFrequency f P L := by
  have hp : Function.Periodic (fun n => P (f (n + 1))) L :=
    fun n => congrArg P (hper n)
  simp only [positiveLabelFrequency_eq_count,
    LambertDigits.Digits.Laws.periodic_count_mul _ hp, Nat.cast_mul]
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp <;> ring

theorem positiveLabelFrequency_sum_labels {A : Type*} [Fintype A]
    (f : ℕ → A) (Q : A → Prop) (N : ℕ) :
    (∑ γ ∈ univ.filter Q, positiveLabelFrequency f (fun z => z = γ) N) =
      positiveLabelFrequency f Q N := by
  have hinner (n : ℕ) :
      (∑ γ ∈ univ.filter Q, if f n = γ then (1 : ℝ) else 0) =
        if Q (f n) then 1 else 0 := by
    by_cases hQ : Q (f n)
    · rw [if_pos hQ, sum_eq_single (f n)]
      · simp
      · intro γ hγ hne
        simp only [if_neg (Ne.symm hne)]
      · intro hnot
        exact False.elim (hnot (mem_filter.mpr ⟨mem_univ _, hQ⟩))
    · rw [if_neg hQ]
      apply sum_eq_zero
      intro γ hγ
      have hne : f n ≠ γ := by
        intro he
        exact hQ (he.symm ▸ (mem_filter.mp hγ).2)
      exact if_neg hne
  unfold positiveLabelFrequency
  rw [← sum_div]
  congr 1
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  exact sum_congr rfl (fun n _ => hinner n)

theorem multiplied_positive_prefix_card {r : ℕ} (hr : 0 < r)
    (P : ℕ → Prop) (N : ℕ) :
    ((Ioc 0 (r * N)).filter (fun z => ∃ n : ℕ, 0 < n ∧ z = r * n ∧ P n)).card =
      ((Ioc 0 N).filter P).card := by
  have hset : (Ioc 0 (r * N)).filter
      (fun z => ∃ n : ℕ, 0 < n ∧ z = r * n ∧ P n) =
      ((Ioc 0 N).filter P).image (fun n => r * n) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzI, n, hn, rfl, hP⟩ := mem_filter.mp hz
      exact mem_image.mpr ⟨n, mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hn, (mul_le_mul_iff_right₀ hr).mp (mem_Ioc.mp hzI).2⟩, hP⟩, rfl⟩
    · intro hz
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hz
      obtain ⟨hnI, hP⟩ := mem_filter.mp hn
      obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hnI
      exact mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨Nat.mul_pos hr hn0, Nat.mul_le_mul_left r hnN⟩, n, hn0, rfl, hP⟩
  rw [hset, card_image_of_injective]
  intro n m hnm
  exact mul_left_cancel₀ hr.ne' hnm

theorem multiplied_positive_prefix_frequency {r : ℕ} (hr : 0 < r)
    (P : ℕ → Prop) (N : ℕ) :
    positiveLabelFrequency id (fun z => ∃ n : ℕ, 0 < n ∧ z = r * n ∧ P n) (r * N) =
      positiveLabelFrequency id P N / (r : ℝ) := by
  unfold positiveLabelFrequency
  simp only [id_eq]
  rw [multiplied_positive_prefix_card hr]
  simp only [Nat.cast_mul, id_eq]
  rw [mul_comm (r : ℝ), div_mul_eq_div_div]

theorem auxiliarySourceLabel_shift_periodic {T : Finset ℕ} (K t : ℕ)
    (ht : 0 < t) (hprime : ∀ p ∈ T, Nat.Prime p) :
    Function.Periodic (fun n => auxiliarySourceLabel T K t ht (n + 1))
      (t * valuationPeriod T K) := by
  intro n
  have hh := finiteValuationLabel_shift_periodic (S₀ := T) K t hprime n
  simpa only [auxiliarySourceLabel, finiteValuationLabel, Prod.mk.injEq, Fin.ext_iff] using hh

theorem originalSourceLabel_shift_periodic {sites S₀ : Finset ℕ}
    (k r t : ℕ) (ht : 0 < t) (hprime : ∀ p ∈ sites, Nat.Prime p) :
    Function.Periodic (fun n => (restoredSourceLabel sites S₀ k r t ht (n + 1)).1)
      (phasePeriod r t * valuationPeriod sites k) := by
  intro n
  have hh := finiteValuationLabel_shift_periodic (S₀ := S₀) k
    (phasePeriod r t) hprime n
  simpa only [restoredSourceLabel, finiteValuationLabel, Prod.mk.injEq, Fin.ext_iff] using hh

def decodedOriginalClass (sites S₀ T : Finset ℕ) (k K r t : ℕ) (ht : 0 < t)
    (γ : FiniteValuationConfig sites S₀ k × Fin (phasePeriod r t))
    (β : AuxiliaryLabel T K t) : Prop :=
  ∃ κ : Fin (LambertDigits.Digits.Laws.omega r + 1),
    multipliedClassDecoder sites S₀ T k K r t ht β = some (γ, κ)

theorem decodedOriginalClass_source_iff
    {sites S₀ T : Finset ℕ} {r t N k K : ℕ}
    (hr : r ≠ 0) (ht : 0 < t) (hN : 0 < N)
    (hsub : sites ⊆ T) (hrsub : r.factorization.support ⊆ T)
    (hK : k + exponentBudget r ≤ K)
    (γ : FiniteValuationConfig sites S₀ k × Fin (phasePeriod r t)) :
    decodedOriginalClass sites S₀ T k K r t ht γ (auxiliarySourceLabel T K t ht N) ↔
      ∃ n : ℕ, 0 < n ∧ N = r * n ∧
        (restoredSourceLabel sites S₀ k r t ht n).1 = γ := by
  constructor
  · rintro ⟨κ, hκ⟩
    obtain ⟨n, hn, he, hv⟩ :=
      (multipliedClassDecoder_source_iff hr ht hN hsub hrsub hK (γ, κ)).mp hκ
    exact ⟨n, hn, he, (congrArg Prod.fst hv).symm⟩
  · rintro ⟨n, hn, rfl, hγ⟩
    refine ⟨(restoredSourceLabel sites S₀ k r t ht n).2, ?_⟩
    rw [multipliedClassDecoder_actual hr ht hn hsub hrsub hK]
    exact congrArg some (Prod.ext hγ rfl)

/-- The sum of actual auxiliary label densities mapping to one original
label is its actual original density divided by r. The bounded correction
mark is summed out; no source class outside rℕ is included. -/
theorem multipliedClassDecoder_density_sum
    {sites S₀ T : Finset ℕ} {r t k K : ℕ}
    (hr : 0 < r) (ht : 0 < t)
    (hsub : sites ⊆ T) (hrsub : r.factorization.support ⊆ T)
    (hprime : ∀ p ∈ T, Nat.Prime p) (hK : k + exponentBudget r ≤ K)
    (γ : FiniteValuationConfig sites S₀ k × Fin (phasePeriod r t)) :
    (∑ β ∈ univ.filter (decodedOriginalClass sites S₀ T k K r t ht γ),
      positiveLabelFrequency (auxiliarySourceLabel T K t ht) (fun z => z = β)
        (t * valuationPeriod T K)) =
      positiveLabelFrequency (fun n => (restoredSourceLabel sites S₀ k r t ht n).1)
        (fun z => z = γ) (phasePeriod r t * valuationPeriod sites k) / (r : ℝ) := by
  let L₁ := phasePeriod r t * valuationPeriod sites k
  let L₂ := t * valuationPeriod T K
  have hq : 0 < phasePeriod r t :=
    Nat.div_pos (Nat.gcd_le_right r ht) (Nat.gcd_pos_of_pos_right r ht)
  have hL₁ : 0 < L₁ := Nat.mul_pos hq (valuationPeriod_pos k (fun p hp => hprime p (hsub hp)))
  have hL₂ : 0 < L₂ := Nat.mul_pos ht (valuationPeriod_pos K hprime)
  have haux := auxiliarySourceLabel_shift_periodic K t ht hprime
  have horig := originalSourceLabel_shift_periodic (S₀ := S₀) k r t ht
    (fun p hp => hprime p (hsub hp))
  have hlarge : positiveLabelFrequency (auxiliarySourceLabel T K t ht)
      (decodedOriginalClass sites S₀ T k K r t ht γ) (r * (L₁ * L₂)) =
      positiveLabelFrequency (auxiliarySourceLabel T K t ht)
        (decodedOriginalClass sites S₀ T k K r t ht γ) L₂ := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      positiveLabelFrequency_period_mul _ _ hL₂ (Nat.mul_pos hr hL₁) haux
  rw [positiveLabelFrequency_sum_labels, ← hlarge]
  have hset : (Ioc 0 (r * (L₁ * L₂))).filter
      (fun N => decodedOriginalClass sites S₀ T k K r t ht γ
        (auxiliarySourceLabel T K t ht N)) =
      (Ioc 0 (r * (L₁ * L₂))).filter (fun N => ∃ n : ℕ, 0 < n ∧ N = r * n ∧
        (restoredSourceLabel sites S₀ k r t ht n).1 = γ) := by
    apply filter_congr
    intro N hN
    exact decodedOriginalClass_source_iff hr.ne' ht (mem_Ioc.mp hN).1 hsub hrsub hK γ
  calc
    _ = positiveLabelFrequency id (fun N => ∃ n : ℕ, 0 < n ∧ N = r * n ∧
        (restoredSourceLabel sites S₀ k r t ht n).1 = γ) (r * (L₁ * L₂)) := by
      unfold positiveLabelFrequency
      rw [hset]
      rfl
    _ = positiveLabelFrequency id
        (fun n => (restoredSourceLabel sites S₀ k r t ht n).1 = γ) (L₁ * L₂) / r :=
      multiplied_positive_prefix_frequency hr _ _
    _ = _ := by
      congr 1
      change positiveLabelFrequency
        (fun n => (restoredSourceLabel sites S₀ k r t ht n).1)
        (fun z => z = γ) (L₁ * L₂) = _
      exact positiveLabelFrequency_period_mul _ _ hL₁ hL₂ horig

#print axioms multiplied_positive_prefix_card
#print axioms multipliedClassDecoder_density_sum

end LambertDigits.Binary.MultiplicationMarks
