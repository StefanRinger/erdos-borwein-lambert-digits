/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PowerCompletion
import Mathlib.Analysis.PSeries

/-! # Quantitative error bound for finite completion
-/

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- Abstract finite comparison: the expectations agree outside the exceptional
events, and each exceptional event contributes at most two. -/
theorem finite_average_replacement_error {Ω ι : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (S : Finset ι) (F : Ω → ι → ℂ) (z : ι → ℂ)
    (good : ι → Prop)
    (hF : ∀ ω, ∀ n ∈ S, ‖F ω n‖ ≤ 1)
    (hz : ∀ n ∈ S, ‖z n‖ ≤ 1)
    (heq : ∀ n ∈ S, good n → complexAverage μ (fun ω => F ω n) = z n) :
    ‖complexAverage μ (fun ω => ∑ n ∈ S, F ω n) - ∑ n ∈ S, z n‖ ≤
      2 * ((S.filter (fun n => ¬good n)).card : ℝ) := by
  rw [complexAverage_sum, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    (∑ n ∈ S, ‖complexAverage μ (fun ω => F ω n) - z n‖) ≤
        ∑ n ∈ S, if good n then (0 : ℝ) else 2 := by
      apply Finset.sum_le_sum
      intro n hn
      by_cases hg : good n
      · simp [hg, heq n hn hg]
      · rw [if_neg hg]
        apply (norm_sub_le _ _).trans
        have ha := complexAverage_norm_le_const μ (fun ω => F ω n) 1
          (fun ω => hF ω n hn)
        linarith [hz n hn]
    _ = _ := by simp [sum_ite, mul_comm]

theorem finite_average_replacement_bound {Ω ι : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (S : Finset ι) (F : Ω → ι → ℂ) (z : ι → ℂ)
    (good : ι → Prop) (C : ℝ)
    (hF : ∀ ω, ∀ n ∈ S, ‖F ω n‖ ≤ 1)
    (hz : ∀ n ∈ S, ‖z n‖ ≤ 1)
    (heq : ∀ n ∈ S, good n → complexAverage μ (fun ω => F ω n) = z n)
    (hbound : ∀ ω, ‖∑ n ∈ S, F ω n‖ ≤ C) :
    ‖∑ n ∈ S, z n‖ ≤ C + 2 * ((S.filter (fun n => ¬good n)).card : ℝ) := by
  have herr := finite_average_replacement_error μ S F z good hF hz heq
  have ha := complexAverage_norm_le_const μ (fun ω => ∑ n ∈ S, F ω n) C hbound
  have ht : ‖∑ n ∈ S, z n‖ ≤
      ‖complexAverage μ (fun ω => ∑ n ∈ S, F ω n)‖ +
      ‖complexAverage μ (fun ω => ∑ n ∈ S, F ω n) - ∑ n ∈ S, z n‖ := by
    simpa only [sub_sub_cancel] using
      norm_sub_le (complexAverage μ (fun ω => ∑ n ∈ S, F ω n))
        (complexAverage μ (fun ω => ∑ n ∈ S, F ω n) - ∑ n ∈ S, z n)
  linarith

def completionSquarefree (P : Finset ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ P, ¬p ^ 2 ∣ n

noncomputable def completionBadSet (P S : Finset ℕ) (h : ℕ) : Finset ℕ :=
  S.filter (fun n => ¬(completionSquarefree P n ∧ completionSquarefree P (n + h)))

/-- Number of shifted positive multiples; a progression filter may already
be included through an arbitrary subset S. -/
theorem card_shifted_multiples_le (S : Finset ℕ) (N h d : ℕ)
    (hS : S ⊆ Ioc 0 N) :
    (S.filter (fun n => d ∣ n + h)).card ≤ (N + h) / d := by
  let T := S.filter (fun n => d ∣ n + h)
  have hinj : Set.InjOn (fun n : ℕ => n + h) T := by
    intro a _ b _ hab
    exact Nat.add_right_cancel hab
  have hsub : T.image (fun n => n + h) ⊆ (Ioc 0 (N + h)).filter (fun n => d ∣ n) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨hnS, hdn⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnN⟩ := mem_Ioc.mp (hS hnS)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hdn⟩
  calc
    _ = (T.image (fun n => n + h)).card := (card_image_of_injOn hinj).symm
    _ ≤ ((Ioc 0 (N + h)).filter (fun n => d ∣ n)).card := card_le_card hsub
    _ = _ := Nat.Ioc_filter_dvd_card_eq_div _ _

theorem completion_bad_count_le (P S : Finset ℕ) (N h : ℕ)
    (hS : S ⊆ Ioc 0 N) :
    (completionBadSet P S h).card ≤ ∑ p ∈ P, 2 * ((N + h) / p ^ 2) := by
  have hsub : completionBadSet P S h ⊆
      P.biUnion (fun p => S.filter (fun n => p ^ 2 ∣ n ∨ p ^ 2 ∣ n + h)) := by
    intro n hn
    obtain ⟨hnS, hnBad⟩ := mem_filter.mp hn
    rcases not_and_or.mp hnBad with hbad | hbad
    · unfold completionSquarefree at hbad
      push_neg at hbad
      obtain ⟨p, hp, hdiv⟩ := hbad
      exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hnS, Or.inl hdiv⟩⟩
    · unfold completionSquarefree at hbad
      push_neg at hbad
      obtain ⟨p, hp, hdiv⟩ := hbad
      exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hnS, Or.inr hdiv⟩⟩
  apply (card_le_card hsub).trans
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro p hp
  rw [Finset.filter_or]
  apply (Finset.card_union_le _ _).trans
  have hS' : S ⊆ Ioc 0 (N + h) := by
    intro n hn
    obtain ⟨hn0, hnN⟩ := mem_Ioc.mp (hS hn)
    exact mem_Ioc.mpr ⟨hn0, by omega⟩
  have hfirst : (S.filter (fun n => p ^ 2 ∣ n)).card ≤ (N + h) / p ^ 2 := by
    simpa only [Nat.add_zero] using card_shifted_multiples_le S (N + h) 0 (p ^ 2) hS'
  have hsecond := card_shifted_multiples_le S N h (p ^ 2) hS
  change (S.filter (fun n => p ^ 2 ∣ n)).card +
    (S.filter (fun n => p ^ 2 ∣ n + h)).card ≤ 2 * ((N + h) / p ^ 2)
  omega

/-- Mathlib's finite telescoping bound suffices for the quadratic error. -/
theorem reciprocal_square_Ioc (K : ℕ) (hK : 1 ≤ K) :
    ∀ M : ℕ, K ≤ M →
      (∑ p ∈ Ioc K M, 1 / (p : ℝ) ^ 2) ≤ 1 / (K : ℝ) - 1 / (M : ℝ) := by
  intro M hKM
  simpa only [one_div] using
    (sum_Ioc_inv_sq_le_sub (α := ℝ) (show K ≠ 0 by omega) hKM)

theorem reciprocal_square_finite_tail (P : Finset ℕ) (K : ℕ)
    (hK : 1 ≤ K) (hP : ∀ p ∈ P, K < p) :
    (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  by_cases hne : P.Nonempty
  · let M := ∑ p ∈ P, p
    have hpM : ∀ p ∈ P, p ≤ M := fun p hp =>
      single_le_sum (fun q _ => Nat.zero_le q) hp
    have hsub : P ⊆ Ioc K M := fun p hp => mem_Ioc.mpr ⟨hP p hp, hpM p hp⟩
    obtain ⟨p, hp⟩ := hne
    have hKM : K ≤ M := (hP p hp).le.trans (hpM p hp)
    calc
      _ ≤ ∑ p ∈ Ioc K M, 1 / (p : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 1 / (K : ℝ) - 1 / (M : ℝ) := reciprocal_square_Ioc K hK M hKM
      _ ≤ 1 / (K : ℝ) := sub_le_self _ (by positivity)
  · have hEmpty : P = ∅ := not_nonempty_iff_eq_empty.mp hne
    simp only [hEmpty, sum_empty]
    positivity

theorem completion_bad_count_bound (P S : Finset ℕ) (N h K : ℕ)
    (hS : S ⊆ Ioc 0 N) (hK : 1 ≤ K) (hP : ∀ p ∈ P, K < p) :
    ((completionBadSet P S h).card : ℝ) ≤ 2 * ((N + h : ℕ) : ℝ) / (K : ℝ) := by
  have hnat := completion_bad_count_le P S N h hS
  have hcast : ((completionBadSet P S h).card : ℝ) ≤
      ∑ p ∈ P, 2 * (((N + h) / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  apply hcast.trans
  calc
    _ ≤ ∑ p ∈ P, 2 * (((N + h : ℕ) : ℝ) / (p : ℝ) ^ 2) := by
      apply Finset.sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [Nat.cast_pow] using (Nat.cast_div_le (m := N + h) (n := p ^ 2) :
        (((N + h) / p ^ 2 : ℕ) : ℝ) ≤ ((N + h : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ))
    _ = (2 * ((N + h : ℕ) : ℝ)) * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
      rw [mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ (2 * ((N + h : ℕ) : ℝ)) * (1 / (K : ℝ)) :=
      mul_le_mul_of_nonneg_left (reciprocal_square_finite_tail P K hK hP) (by positivity)
    _ = _ := by ring

/-- General algebraic transfer with two independent argument maps.
The good factor is completed deterministically and the free factor randomly. -/
theorem completion_transfer_finset (f g : ℕ → ℂ)
    (hfm : Multiplicative f) (hgm : Multiplicative g) (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (hf : OneBounded f) (hg : OneBounded g)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (S : Finset ℕ) (a b : ℕ → ℕ)
    (ha : ∀ n ∈ S, 0 < a n) (hb : ∀ n ∈ S, 0 < b n) (C : ℝ)
    (hbound : ∀ ω : P → Bool,
      ‖∑ n ∈ S, powerCompletion f P (a n) * randomCompletion g P ω (b n)‖ ≤ C) :
    ‖∑ n ∈ S, f (a n) * g (b n)‖ ≤ C +
      2 * ((S.filter (fun n => ¬(completionSquarefree P (a n) ∧
        completionSquarefree P (b n)))).card : ℝ) := by
  let hpbound : ∀ p ∈ P, ‖g p‖ ≤ 1 := fun p hp => hg p (hP p hp).pos
  have hF : ∀ ω : P → Bool, ∀ n ∈ S,
      ‖powerCompletion f P (a n) * randomCompletion g P ω (b n)‖ ≤ 1 := by
    intro ω n hn
    rw [norm_mul]
    exact mul_le_one₀ (powerCompletion_norm_le_one f hf P _)
      (norm_nonneg _) (randomCompletion_norm_le_one g hg P ω _)
  have hz : ∀ n ∈ S, ‖f (a n) * g (b n)‖ ≤ 1 := by
    intro n hn
    rw [norm_mul]
    exact mul_le_one₀ (hf _ (ha n hn)) (norm_nonneg _) (hg _ (hb n hn))
  have heq : ∀ n ∈ S, completionSquarefree P (a n) ∧ completionSquarefree P (b n) →
      complexAverage (completionLaw g P hpbound)
        (fun ω => powerCompletion f P (a n) * randomCompletion g P ω (b n)) =
          f (a n) * g (b n) := by
    intro n hn hgood
    rw [complexAverage_const_mul,
      randomCompletion_average g hgm hg1 P hP hpbound (hb n hn) hgood.2,
      powerCompletion_eq f hfm hf1 P hP (ha n hn) hgood.1]
  convert finite_average_replacement_bound (completionLaw g P hpbound) S
    (fun ω n => powerCompletion f P (a n) * randomCompletion g P ω (b n))
    (fun n => f (a n) * g (b n))
    (fun n => completionSquarefree P (a n) ∧ completionSquarefree P (b n)) C
    hF hz heq hbound using 1
  apply congrArg (fun T : Finset ℕ => C + 2 * (T.card : ℝ))
  ext n
  simp only [Finset.mem_filter]

/-- Exact quantitative transfer for the good lower factor. -/
theorem completion_transfer_lower (f g : ℕ → ℂ)
    (hfm : Multiplicative f) (hgm : Multiplicative g) (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (hf : OneBounded f) (hg : OneBounded g)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (S : Finset ℕ) (N h K : ℕ) (hS : S ⊆ Ioc 0 N)
    (hK : 1 ≤ K) (hPK : ∀ p ∈ P, K < p) (C : ℝ)
    (hbound : ∀ ω : P → Bool,
      ‖∑ n ∈ S, powerCompletion f P n * randomCompletion g P ω (n + h)‖ ≤ C) :
    ‖∑ n ∈ S, f n * g (n + h)‖ ≤ C + 4 * ((N + h : ℕ) : ℝ) / (K : ℝ) := by
  have ha : ∀ n ∈ S, 0 < n := fun n hn => (mem_Ioc.mp (hS hn)).1
  have hb : ∀ n ∈ S, 0 < n + h := fun n hn => by have := ha n hn; omega
  have ht := completion_transfer_finset f g hfm hgm hf1 hg1 hf hg P hP S
    id (fun n => n + h) ha hb C hbound
  have herr := completion_bad_count_bound P S N h K hS hK hPK
  change ‖∑ n ∈ S, f n * g (n + h)‖ ≤ C +
    2 * ((completionBadSet P S h).card : ℝ) at ht
  calc
    _ ≤ C + 2 * (2 * ((N + h : ℕ) : ℝ) / (K : ℝ)) :=
      ht.trans (add_le_add (le_refl C)
        (mul_le_mul_of_nonneg_left herr (show (0 : ℝ) ≤ 2 by norm_num)))
    _ = _ := by ring

/-- The same bound for a good upper factor, without exchanging
the actual lower and upper arguments. -/
theorem completion_transfer_upper (f g : ℕ → ℂ)
    (hfm : Multiplicative f) (hgm : Multiplicative g) (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (hf : OneBounded f) (hg : OneBounded g)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (S : Finset ℕ) (N h K : ℕ) (hS : S ⊆ Ioc 0 N)
    (hK : 1 ≤ K) (hPK : ∀ p ∈ P, K < p) (C : ℝ)
    (hbound : ∀ ω : P → Bool,
      ‖∑ n ∈ S, randomCompletion f P ω n * powerCompletion g P (n + h)‖ ≤ C) :
    ‖∑ n ∈ S, f n * g (n + h)‖ ≤ C + 4 * ((N + h : ℕ) : ℝ) / (K : ℝ) := by
  have ha : ∀ n ∈ S, 0 < n := fun n hn => (mem_Ioc.mp (hS hn)).1
  have hb : ∀ n ∈ S, 0 < n + h := fun n hn => by have := ha n hn; omega
  have hbound' : ∀ ω : P → Bool,
      ‖∑ n ∈ S, powerCompletion g P (n + h) * randomCompletion f P ω n‖ ≤ C := by
    intro ω
    simpa only [mul_comm] using hbound ω
  have ht := completion_transfer_finset g f hgm hfm hg1 hf1 hg hf P hP S
    (fun n => n + h) id hb ha C hbound'
  have ht' : ‖∑ n ∈ S, f n * g (n + h)‖ ≤ C +
      2 * ((completionBadSet P S h).card : ℝ) := by
    simpa only [id_eq, mul_comm, and_comm, completionBadSet] using ht
  have herr := completion_bad_count_bound P S N h K hS hK hPK
  calc
    _ ≤ C + 2 * (2 * ((N + h : ℕ) : ℝ) / (K : ℝ)) :=
      ht'.trans (add_le_add (le_refl C)
        (mul_le_mul_of_nonneg_left herr (show (0 : ℝ) ≤ 2 by norm_num)))
    _ = _ := by ring

end LambertDigits.Correlation.Construction
