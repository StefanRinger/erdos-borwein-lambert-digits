import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Patterns

/-!
# Exact-core weights versus the independent Bernoulli law

The two measures are defined separately.  The Bernoulli measure has total
mass one; the exact-core measure loses the prime-square mass.  This file
derives atom and allowed-family bounds from literal Bernoulli point atoms.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def bernoulliWeight (P d : Finset ℕ) : ℝ :=
  (∏ p ∈ d, (p : ℝ)⁻¹) * ∏ p ∈ P \ d, (1 - (p : ℝ)⁻¹)

theorem bernoulliWeight_nonneg {P d : Finset ℕ} (hP : ∀ p ∈ P, 1 ≤ p) :
    0 ≤ bernoulliWeight P d := by
  apply mul_nonneg (prod_nonneg fun p hp => inv_nonneg.mpr (Nat.cast_nonneg p))
  apply prod_nonneg
  intro p hp
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hP p (mem_sdiff.mp hp).1
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp')

theorem sum_bernoulliWeight (P : Finset ℕ) :
    (∑ d ∈ P.powerset, bernoulliWeight P d) = 1 := by
  unfold bernoulliWeight
  rw [← prod_add]
  simp

theorem coreWeight_eq_bernoulliWeight_mul {P d : Finset ℕ} (hd : d ⊆ P) :
    coreWeight P d = bernoulliWeight P d * ∏ p ∈ d, (1 - (p : ℝ)⁻¹) := by
  unfold coreWeight bernoulliWeight
  rw [← prod_sdiff hd (f := fun (p : ℕ) => (1 : ℝ) - (p : ℝ)⁻¹)]
  ring

theorem coreWeight_le_bernoulliWeight {P d : Finset ℕ}
    (hP : ∀ p ∈ P, 1 ≤ p) (hd : d ⊆ P) : coreWeight P d ≤ bernoulliWeight P d := by
  rw [coreWeight_eq_bernoulliWeight_mul hd]
  have hf0 (p) (hp : p ∈ d) : 0 ≤ 1 - (p : ℝ)⁻¹ := by
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hP p (hd hp)
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp')
  have hle : (∏ p ∈ d, (1 - (p : ℝ)⁻¹)) ≤ 1 :=
    prod_le_one₀ hf0 (fun p hp => sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg p)))
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hle (bernoulliWeight_nonneg hP)

theorem one_sub_prod_one_sub_le_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ) (hx0 : ∀ i ∈ s, 0 ≤ x i)
    (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - (∏ i ∈ s, (1 - x i)) ≤ ∑ i ∈ s, x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h0 : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx0 i (mem_insert_of_mem hi)
      have h1 : ∀ i ∈ s, x i ≤ 1 := fun i hi => hx1 i (mem_insert_of_mem hi)
      have hind := ih h0 h1
      have hprod : (∏ i ∈ s, (1 - x i)) ≤ 1 :=
        prod_le_one₀ (fun i hi => sub_nonneg.mpr (h1 i hi)) (fun i hi => by linarith [h0 i hi])
      have hmul := mul_le_mul_of_nonneg_left hprod (hx0 a (mem_insert_self _ _))
      rw [prod_insert ha, sum_insert ha]
      nlinarith

theorem bernoulli_core_total_gap_le (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    (∑ d ∈ P.powerset, (bernoulliWeight P d - coreWeight P d)) ≤
      ∑ p ∈ P, (p : ℝ)⁻¹ ^ 2 := by
  rw [sum_sub_distrib, sum_bernoulliWeight, sum_coreWeight]
  apply one_sub_prod_one_sub_le_sum
  · intro p hp
    positivity
  · intro p hp
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hP p hp
    have hi : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp'
    have hz : 0 ≤ (p : ℝ)⁻¹ := by positivity
    nlinarith

noncomputable def bernoulliAtom (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ d ∈ P.powerset with d.card = k, bernoulliWeight P d

noncomputable def coreAtom (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ d ∈ P.powerset with d.card = k, coreWeight P d

theorem coreAtom_le_bernoulliAtom (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (k : ℕ) :
    coreAtom P k ≤ bernoulliAtom P k := by
  apply sum_le_sum
  intro d hd
  exact coreWeight_le_bernoulliWeight hP (mem_powerset.mp (mem_filter.mp hd).1)

theorem bernoulliAtom_sub_coreAtom_le (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (k : ℕ) :
    bernoulliAtom P k - coreAtom P k ≤ ∑ p ∈ P, (p : ℝ)⁻¹ ^ 2 := by
  unfold bernoulliAtom coreAtom
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ P.powerset, (bernoulliWeight P d - coreWeight P d) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
        intro d hd hnot
        exact sub_nonneg.mpr (coreWeight_le_bernoulliWeight hP (mem_powerset.mp hd)))
    _ ≤ _ := bernoulli_core_total_gap_le P hP

theorem family_intensity_le_atoms (P : Finset ℕ) (F : Finset (Finset ℕ)) (K : Finset ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p) (hF : ∀ d ∈ F, d ⊆ P)
    (hK : ∀ d ∈ F, d.card ∈ K) :
    (∑ d ∈ F, coreWeight P d) ≤ ∑ k ∈ K, bernoulliAtom P k := by
  have hsub : F ⊆ P.powerset.filter (fun d => d.card ∈ K) := by
    intro d hd
    exact mem_filter.mpr ⟨mem_powerset.mpr (hF d hd), hK d hd⟩
  calc
    _ ≤ ∑ d ∈ F, bernoulliWeight P d :=
      sum_le_sum fun d hd => coreWeight_le_bernoulliWeight hP (hF d hd)
    _ ≤ ∑ d ∈ P.powerset with d.card ∈ K, bernoulliWeight P d :=
      sum_le_sum_of_subset_of_nonneg hsub (by
        intro d hd hnot
        exact bernoulliWeight_nonneg hP)
    _ = _ := by
      unfold bernoulliAtom
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      simp only [sum_ite_eq]

theorem family_intensity_le_card_mul_atom (P : Finset ℕ)
    (F : Finset (Finset ℕ)) (K : Finset ℕ) (a : ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p) (hF : ∀ d ∈ F, d ⊆ P)
    (hK : ∀ d ∈ F, d.card ∈ K) (hatom : ∀ k ∈ K, bernoulliAtom P k ≤ a) :
    (∑ d ∈ F, coreWeight P d) ≤ K.card * a := by
  calc
    _ ≤ ∑ k ∈ K, bernoulliAtom P k := family_intensity_le_atoms P F K hP hF hK
    _ ≤ ∑ _k ∈ K, a := sum_le_sum hatom
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end LambertDigits.Digits.Foundation.Resonant
