import LambertDigits.Applications.Classical.Definitions
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Cast.Order.Field

/-! # Finite counting for Section

The counting statement before Proposition holds on arbitrary intervals
of consecutive integers. Every average in this module is a finite sum and
cardinality; no measure space is used.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

/-- A necessary compatibility condition, valid for every integer shift. -/
theorem gcd_dvd_of_dvd_progression {a M : ℕ} {n t : ℤ}
    (h : (a : ℤ) ∣ n + t * M) : (Nat.gcd a M : ℤ) ∣ n := by
  have ha : (Nat.gcd a M : ℤ) ∣ (a : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a M)
  have hM : (Nat.gcd a M : ℤ) ∣ (M : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a M)
  have htm : (Nat.gcd a M : ℤ) ∣ t * M := dvd_mul_of_dvd_right hM t
  simpa only [add_sub_cancel_right] using Int.dvd_sub (ha.trans h) htm

/-- Any two solutions lie in the same class modulo a/gcd(a,M). -/
theorem progression_solutions_modEq {a M : ℕ} (ha : 0 < a) {n s t : ℤ}
    (hs : (a : ℤ) ∣ n + s * M) (ht : (a : ℤ) ∣ n + t * M) :
    s ≡ t [ZMOD (a / Nat.gcd a M : ℕ)] := by
  have h : n + s * M ≡ n + t * M [ZMOD (a : ℤ)] :=
    hs.modEq_zero_int.trans ht.modEq_zero_int.symm
  have hm := (h.add_left_cancel' n).cancel_right_div_gcd (by exact_mod_cast ha)
  simpa only [Int.gcd_natCast_natCast, ← Int.natCast_ediv] using hm

/-- The literal progression count preceding (9.2), with arbitrary integer n
and an arbitrary integer starting point. This includes n≥0 as in the paper. -/
theorem progression_dvd_count_le {a M : ℕ} (ha : 0 < a) (n lo : ℤ) (T : ℕ) :
    (((Ico lo (lo + T)).filter fun t => (a : ℤ) ∣ n + t * M).card : ℝ) ≤
      (if (Nat.gcd a M : ℤ) ∣ n then (1 : ℝ) else 0) *
        ((T : ℝ) * Nat.gcd a M / a + 1) := by
  let s := (Ico lo (lo + T)).filter fun t => (a : ℤ) ∣ n + t * M
  by_cases hs : s.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hs
    obtain ⟨ht₀I, ht₀d⟩ := mem_filter.mp ht₀
    have hgn := gcd_dvd_of_dvd_progression ht₀d
    rw [if_pos hgn, one_mul]
    have hg : 0 < Nat.gcd a M := Nat.gcd_pos_of_pos_left M ha
    have hga : Nat.gcd a M ∣ a := Nat.gcd_dvd_left a M
    have hd : 0 < a / Nat.gcd a M :=
      Nat.div_pos (Nat.le_of_dvd ha hga) hg
    have hsub : s ⊆ (Ico lo (lo + T)).filter
        (fun t => t ≡ t₀ [ZMOD (a / Nat.gcd a M : ℕ)]) := by
      intro t ht
      obtain ⟨htI, htd⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨htI, progression_solutions_modEq ha htd ht₀d⟩
    have hcard : (s.card : ℝ) ≤
        LambertDigits.Averages.residueCount lo (lo + T) t₀ (a / Nat.gcd a M) := by
      exact_mod_cast card_le_card hsub
    have herr := LambertDigits.Averages.abs_residueCount_sub_div_le_one
      lo (lo + T) t₀ (by omega) (a / Nat.gcd a M) hd
    simp only [Int.cast_add, Int.cast_natCast, add_sub_cancel_left] at herr
    have hmul : ((a / Nat.gcd a M : ℕ) : ℝ) * Nat.gcd a M = a := by
      exact_mod_cast Nat.div_mul_cancel hga
    have hid : (T : ℝ) / (a / Nat.gcd a M : ℕ) =
        (T : ℝ) * Nat.gcd a M / a := by
      apply (div_eq_div_iff (by positivity : (a / Nat.gcd a M : ℕ) ≠ (0 : ℝ))
        (by positivity : (a : ℝ) ≠ 0)).mpr
      calc
        (T : ℝ) * a = T * (((a / Nat.gcd a M : ℕ) : ℝ) * Nat.gcd a M) := by rw [hmul]
        _ = _ := by ring
    change (s.card : ℝ) ≤ _
    calc
      (s.card : ℝ) ≤ LambertDigits.Averages.residueCount lo (lo + T) t₀
          (a / Nat.gcd a M) := hcard
      _ ≤ (T : ℝ) / (a / Nat.gcd a M : ℕ) + 1 := by
        linarith [(abs_le.mp herr).2]
      _ = (T : ℝ) * Nat.gcd a M / a + 1 := by rw [hid]
  · have he : s = ∅ := not_nonempty_iff_eq_empty.mp hs
    change (s.card : ℝ) ≤ _
    rw [he, card_empty, Nat.cast_zero]
    split_ifs <;> positivity

/-- The exact natural-n version of the paper's count. -/
theorem progression_dvd_count_nat_le {a M : ℕ} (ha : 1 ≤ a)
    (n : ℕ) (lo : ℤ) (T : ℕ) :
    (((Ico lo (lo + T)).filter fun t => (a : ℤ) ∣ (n : ℤ) + t * M).card : ℝ) ≤
      (if Nat.gcd a M ∣ n then (1 : ℝ) else 0) *
        ((T : ℝ) * Nat.gcd a M / a + 1) := by
  simpa only [Int.natCast_dvd_natCast] using
    progression_dvd_count_le (M := M) ha (n : ℤ) lo T

/-- A positive integer below the proposed positive divisor is not counted. -/
theorem not_dvd_of_positive_lt {a m : ℤ} (hm : 0 < m) (hma : m < a) :
    ¬ a ∣ m := by
  intro h
  exact (not_le_of_gt hma) (Int.le_of_dvd hm h)

/-- Markov's bound as a finite counting inequality, before normalization. -/
theorem finite_markov_count {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (u : ℝ) :
    (((s.filter fun x => u ≤ f x).card : ℝ) * u) ≤ ∑ x ∈ s, f x := by
  have h₁ : (((s.filter fun x => u ≤ f x).card : ℝ) * u) ≤
      ∑ x ∈ s.filter (fun x => u ≤ f x), f x := by
    simpa only [nsmul_eq_mul] using
      card_nsmul_le_sum (s.filter fun x => u ≤ f x) f u
        (fun x hx => (mem_filter.mp hx).2)
  exact h₁.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun x hx _ => hf x hx))

/-- Markov for the literal uniform proportion on a nonempty finite set. -/
theorem finite_markov_proportion {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) {u : ℝ} (hu : 0 < u) :
    ((s.filter fun x => u ≤ f x).card : ℝ) / s.card ≤
      ((∑ x ∈ s, f x) / s.card) / u := by
  have hc := (le_div_iff₀ hu).mpr (finite_markov_count s f hf u)
  calc
    _ ≤ ((∑ x ∈ s, f x) / u) / s.card :=
      div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)
    _ = _ := div_right_comm _ _ _

/-- A union bound stated entirely with finite event cardinalities. -/
theorem finite_union_count {α ι : Type*} (s : Finset α) (J : Finset ι)
    (P : ι → α → Prop) :
    (s.filter fun x => ∃ i ∈ J, P i x).card ≤
      ∑ i ∈ J, (s.filter (P i)).card := by
  have he : (s.filter fun x => ∃ i ∈ J, P i x) =
      J.biUnion (fun i => s.filter (P i)) := by
    ext x
    simp only [mem_filter, mem_biUnion]
    aesop
  rw [he]
  exact card_biUnion_le

/-- If the summed exceptional counts are smaller than the sample, a good
sample point exists. -/
theorem exists_avoid_finite_events {α ι : Type*} (s : Finset α) (J : Finset ι)
    (P : ι → α → Prop)
    (hsmall : (∑ i ∈ J, (s.filter (P i)).card) < s.card) :
    ∃ x ∈ s, ∀ i ∈ J, ¬ P i x := by
  by_contra h
  push Not at h
  have he : (s.filter fun x => ∃ i ∈ J, P i x) = s :=
    filter_true_of_mem h
  have hc := finite_union_count s J P
  rw [he] at hc
  exact (not_le_of_gt hsmall) hc

/-- The positive integer interval has exactly T elements, including T=0. -/
theorem int_positive_interval_card (T : ℕ) : (Icc (1 : ℤ) T).card = T := by
  simp [Int.card_Icc]

/-- Exact adaptation of the existing natural-number multiple count. -/
theorem int_positive_multiples_card (T p : ℕ) :
    ((Icc (1 : ℤ) T).filter fun t => (p : ℤ) ∣ t).card = T / p := by
  rw [Int.Icc_eq_finset_map, filter_map, card_map]
  simp only [add_sub_cancel_right, Int.toNat_natCast]
  convert Nat.card_multiples T p using 1
  congr 1
  apply filter_congr
  intro j hj
  simp only [Function.comp_apply, Function.Embedding.trans_apply,
    Nat.castEmbedding_apply, addLeftEmbedding_apply]
  have hj : (1 : ℤ) + j = ((j + 1 : ℕ) : ℤ) := by omega
  rw [hj, Int.natCast_dvd_natCast]

/-- The literal finite sample in Lemma.
-/
def nonMultipleSample (p T : ℕ) : Finset ℤ :=
  (Icc 1 (T : ℤ)).filter fun t => ¬ (p : ℤ) ∣ t

/-- The sample size is exactly T minus the number of positive multiples. -/
theorem nonMultipleSample_card (p T : ℕ) :
    (nonMultipleSample p T).card = T - T / p := by
  have h := card_filter_add_card_filter_not (s := Icc (1 : ℤ) (T : ℤ))
    (fun t => (p : ℤ) ∣ t)
  rw [int_positive_multiples_card, int_positive_interval_card] at h
  change T / p + (nonMultipleSample p T).card = T at h
  omega

/-- The half-size estimate needs only p≥2, and therefore applies to every prime. -/
theorem nonMultipleSample_card_ge_half {p : ℕ} (hp : 2 ≤ p) (T : ℕ) :
    (T : ℝ) / 2 ≤ (nonMultipleSample p T).card := by
  have hmul : T / p * 2 ≤ T :=
    (Nat.mul_le_mul_left (T / p) hp).trans (Nat.div_mul_le_self T p)
  have hsum := card_filter_add_card_filter_not (s := Icc (1 : ℤ) (T : ℤ))
    (fun t => (p : ℤ) ∣ t)
  rw [int_positive_multiples_card, int_positive_interval_card] at hsum
  change T / p + (nonMultipleSample p T).card = T at hsum
  have hmR : ((T / p : ℕ) : ℝ) * 2 ≤ T := by exact_mod_cast hmul
  have hsR : ((T / p : ℕ) : ℝ) + (nonMultipleSample p T).card = T := by
    exact_mod_cast hsum
  linarith

theorem nonMultipleSample_nonempty {p T : ℕ} (hp : 2 ≤ p) (hT : 0 < T) :
    (nonMultipleSample p T).Nonempty := by
  have hc := nonMultipleSample_card_ge_half hp T
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hs : (0 : ℝ) < (nonMultipleSample p T).card := by linarith
  exact card_pos.mp (by exact_mod_cast hs)

/-- Reflection preserves the number of negative multiples. -/
theorem int_negative_multiples_card (T p : ℕ) :
    ((Icc (-(T : ℤ)) (-1)).filter fun t => (p : ℤ) ∣ t).card = T / p := by
  rw [← int_positive_multiples_card T p]
  apply card_bij (fun t _ => -t)
  · intro t ht
    obtain ⟨ht, htd⟩ := mem_filter.mp ht
    have ht' := mem_Icc.mp ht
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, dvd_neg.mpr htd⟩
  · intro t _ u _ h
    omega
  · intro t ht
    obtain ⟨ht, htd⟩ := mem_filter.mp ht
    have ht' := mem_Icc.mp ht
    refine ⟨-t, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      dvd_neg.mpr htd⟩, by omega⟩

/-- Exact count on the nonzero two-sided integer window. -/
theorem window_multiples_card (L₁ L₂ d : ℕ) :
    ((Icc (-(L₁ : ℤ)) (L₂ : ℤ)).filter fun i =>
      i ≠ 0 ∧ (d : ℤ) ∣ i).card = L₁ / d + L₂ / d := by
  let sn := (Icc (-(L₁ : ℤ)) (-1)).filter fun i => (d : ℤ) ∣ i
  let sp := (Icc (1 : ℤ) (L₂ : ℤ)).filter fun i => (d : ℤ) ∣ i
  have he : ((Icc (-(L₁ : ℤ)) (L₂ : ℤ)).filter fun i =>
      i ≠ 0 ∧ (d : ℤ) ∣ i) = sn ∪ sp := by
    ext i
    change i ∈ _ ↔ i ∈ ((Icc (-(L₁ : ℤ)) (-1)).filter fun i => (d : ℤ) ∣ i) ∪
      ((Icc (1 : ℤ) (L₂ : ℤ)).filter fun i => (d : ℤ) ∣ i)
    simp only [mem_filter, mem_Icc, mem_union]
    by_cases hdi : (d : ℤ) ∣ i
    · simp only [hdi, and_true]
      omega
    · simp only [hdi, and_false, or_self]
  have hd : Disjoint sn sp := by
    apply disjoint_left.mpr
    intro i hin hip
    have hn := (mem_Icc.mp (mem_filter.mp hin).1).2
    have hp := (mem_Icc.mp (mem_filter.mp hip).1).1
    omega
  rw [he, card_union_of_disjoint hd]
  change (((Icc (-(L₁ : ℤ)) (-1)).filter fun i => (d : ℤ) ∣ i).card +
      ((Icc (1 : ℤ) (L₂ : ℤ)).filter fun i => (d : ℤ) ∣ i).card) = _
  rw [int_negative_multiples_card, int_positive_multiples_card]

/-- No endpoint +1 is needed for a window with its central zero removed. -/
theorem window_multiples_card_le (L₁ L₂ d : ℕ) :
    (((Icc (-(L₁ : ℤ)) (L₂ : ℤ)).filter fun i =>
      i ≠ 0 ∧ (d : ℤ) ∣ i).card : ℝ) ≤ ((L₁ : ℝ) + L₂) / d := by
  rw [window_multiples_card, Nat.cast_add, add_div]
  exact add_le_add Nat.cast_div_le Nat.cast_div_le

/-- Translation to the central-zero window gives the estimate used for the
off-centre prime-power events in Lemma.
-/
theorem offcenter_window_multiples_card_le {i₀ I : ℕ}
    (hi₀ : 1 ≤ i₀) (hiI : i₀ ≤ I) (d : ℕ) :
    (((Icc (1 : ℤ) (I : ℤ)).filter fun i =>
      i ≠ (i₀ : ℤ) ∧ (d : ℤ) ∣ i - i₀).card : ℝ) ≤ (I : ℝ) / d := by
  have he : ((Icc (1 : ℤ) (I : ℤ)).filter fun i =>
      i ≠ (i₀ : ℤ) ∧ (d : ℤ) ∣ i - i₀).card =
      ((Icc (-((i₀ - 1 : ℕ) : ℤ)) ((I - i₀ : ℕ) : ℤ)).filter fun i =>
        i ≠ 0 ∧ (d : ℤ) ∣ i).card := by
    apply card_bij (fun (i : ℤ) _ => i - (i₀ : ℤ))
    · intro i hi
      obtain ⟨hiI', hne, hd⟩ := mem_filter.mp hi
      have hi := mem_Icc.mp hiI'
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
        by omega, hd⟩
    · intro i hi j hj heq
      omega
    · intro i hi
      obtain ⟨hiI', hne, hd⟩ := mem_filter.mp hi
      have hi := mem_Icc.mp hiI'
      refine ⟨i + i₀, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
        by omega, ?_⟩, by omega⟩
      simpa only [add_sub_cancel_right] using hd
  rw [he]
  have hn : ((i₀ - 1 : ℕ) : ℝ) + (I - i₀ : ℕ) ≤ (I : ℝ) := by
    have hn : i₀ - 1 + (I - i₀) ≤ I := by omega
    exact_mod_cast hn
  exact (window_multiples_card_le (i₀ - 1) (I - i₀) d).trans
    (div_le_div_of_nonneg_right hn (Nat.cast_nonneg d))

/-- A half-size sample of positive t retains the gcd(a,M) progression bound.
The starting point n may be any integer, as needed for shifted windows. -/
theorem half_sample_gcdM_divisibility_proportion_le {a T : ℕ}
    (ha : 0 < a) (hT : 0 < T) (M : ℕ) (n : ℤ)
    (s : Finset ℤ) (hs : s ⊆ Icc (1 : ℤ) (T : ℤ))
    (hsize : (T : ℝ) / 2 ≤ s.card) :
    ((s.filter fun t => (a : ℤ) ∣ n + t * M).card : ℝ) / s.card ≤
      2 * (Nat.gcd a M : ℝ) / a + (2 : ℝ) / T := by
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hsR : (0 : ℝ) < s.card := by linarith
  have hI : Icc (1 : ℤ) (T : ℤ) = Ico 1 (1 + (T : ℤ)) := by
    ext t
    simp only [mem_Icc, mem_Ico]
    omega
  have hcount := progression_dvd_count_le (M := M) ha n 1 T
  have hcard : ((s.filter fun t => (a : ℤ) ∣ n + t * M).card : ℝ) ≤
      (T : ℝ) * Nat.gcd a M / a + 1 := by
    have hsub : s ⊆ Ico (1 : ℤ) (1 + (T : ℤ)) := by simpa only [hI] using hs
    have hc : ((s.filter fun t => (a : ℤ) ∣ n + t * M).card : ℝ) ≤
        (((Ico 1 (1 + (T : ℤ))).filter fun t => (a : ℤ) ∣ n + t * M).card : ℝ) := by
      exact_mod_cast card_le_card (filter_subset_filter _ hsub)
    apply hc.trans
    apply hcount.trans
    split_ifs
    · simp only [one_mul]
      exact le_rfl
    · simp only [zero_mul]
      positivity
  apply (div_le_iff₀ hsR).mpr
  calc
    _ ≤ (T : ℝ) * Nat.gcd a M / a + 1 := hcard
    _ = (2 * (Nat.gcd a M : ℝ) / a + 2 / T) * ((T : ℝ) / 2) := by
      field_simp
    _ ≤ (2 * (Nat.gcd a M : ℝ) / a + 2 / T) * s.card :=
      mul_le_mul_of_nonneg_left hsize (by positivity)

/-- The gcd(a,M) bound on the actual finite sample from Lemma.
-/
theorem nonMultipleSample_gcdM_divisibility_proportion_le {a T p : ℕ}
    (ha : 0 < a) (hT : 0 < T) (hp : 2 ≤ p) (M : ℕ) (n : ℤ) :
    (((nonMultipleSample p T).filter fun t =>
      (a : ℤ) ∣ n + t * M).card : ℝ) / (nonMultipleSample p T).card ≤
      2 * (Nat.gcd a M : ℝ) / a + (2 : ℝ) / T :=
  half_sample_gcdM_divisibility_proportion_le ha hT M n (nonMultipleSample p T)
    (filter_subset _ _) (nonMultipleSample_card_ge_half hp T)

/-- The sharp count on positive t, with gcd(a,n) replacing the compatibility
restricted gcd(a,M). -/
theorem positive_progression_count_le {a : ℕ} (ha : 0 < a) (M n T : ℕ) :
    (((Icc (1 : ℤ) T).filter fun t => (a : ℤ) ∣ (n : ℤ) + t * M).card : ℝ) ≤
      (T : ℝ) * Nat.gcd a n / a + 1 := by
  have hI : Icc (1 : ℤ) (T : ℤ) = Ico 1 (1 + (T : ℤ)) := by
    ext t
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hI]
  have h := progression_dvd_count_nat_le (M := M) ha n 1 T
  by_cases hgn : Nat.gcd a M ∣ n
  · simp only [if_pos hgn, one_mul] at h
    have hgg : Nat.gcd a M ≤ Nat.gcd a n :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n ha)
        (Nat.dvd_gcd (Nat.gcd_dvd_left a M) hgn)
    have hggR : (Nat.gcd a M : ℝ) ≤ Nat.gcd a n := by exact_mod_cast hgg
    exact h.trans (add_le_add
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hggR (Nat.cast_nonneg T)) (Nat.cast_nonneg a))
      (le_refl (1 : ℝ)))
  · simp only [if_neg hgn, zero_mul] at h
    exact h.trans (by positivity)

/-- The one-divisor estimate used in (9.7). It holds for any subsample
containing at least half of the positive integers up to T. The cutoff on
the endpoint error is explicit and makes subsequent coefficient sums finite. -/
theorem half_sample_divisibility_proportion_le {a n T : ℕ}
    (ha : 0 < a) (hn : 0 < n) (hT : 0 < T) (M : ℕ)
    (s : Finset ℤ) (hs : s ⊆ Icc (1 : ℤ) (T : ℤ))
    (hsize : (T : ℝ) / 2 ≤ s.card) :
    ((s.filter fun t => (a : ℤ) ∣ (n : ℤ) + t * M).card : ℝ) / s.card ≤
      2 * (Nat.gcd a n : ℝ) / a +
        (if a ≤ n + T * M then (2 : ℝ) / T else 0) := by
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hsR : (0 : ℝ) < s.card := by linarith
  by_cases hcut : a ≤ n + T * M
  · rw [if_pos hcut]
    have hcard : ((s.filter fun t => (a : ℤ) ∣ (n : ℤ) + t * M).card : ℝ) ≤
        (T : ℝ) * Nat.gcd a n / a + 1 := by
      apply le_trans _ (positive_progression_count_le ha M n T)
      exact_mod_cast card_le_card (filter_subset_filter _ hs)
    apply (div_le_iff₀ hsR).mpr
    calc
      _ ≤ (T : ℝ) * Nat.gcd a n / a + 1 := hcard
      _ = (2 * (Nat.gcd a n : ℝ) / a + 2 / T) * ((T : ℝ) / 2) := by
        field_simp
      _ ≤ (2 * (Nat.gcd a n : ℝ) / a + 2 / T) * s.card :=
        mul_le_mul_of_nonneg_left hsize (by positivity)
  · rw [if_neg hcut]
    have he : (s.filter fun t => (a : ℤ) ∣ (n : ℤ) + t * M) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨hts, htd⟩ := mem_filter.mp ht
      have htI := mem_Icc.mp (hs hts)
      have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
      have hmul0 : (0 : ℤ) ≤ t * M :=
        mul_nonneg (by omega) (Int.natCast_nonneg M)
      have hmulT : t * M ≤ (T : ℤ) * M :=
        mul_le_mul_of_nonneg_right htI.2 (Int.natCast_nonneg M)
      have hbound : (n : ℤ) + (T : ℤ) * M < a := by exact_mod_cast Nat.lt_of_not_ge hcut
      exact not_dvd_of_positive_lt (by omega : (0 : ℤ) < (n : ℤ) + t * M)
        (by omega : (n : ℤ) + t * M < a) htd
    rw [he, card_empty, Nat.cast_zero, zero_div, add_zero]
    positivity

/-- (9.7), before summation over divisors, on the actual sample of Lemma.
-/
theorem nonMultipleSample_divisibility_proportion_le {a n T p : ℕ}
    (ha : 0 < a) (hn : 0 < n) (hT : 0 < T) (hp : 2 ≤ p) (M : ℕ) :
    (((nonMultipleSample p T).filter fun t =>
      (a : ℤ) ∣ (n : ℤ) + t * M).card : ℝ) / (nonMultipleSample p T).card ≤
      2 * (Nat.gcd a n : ℝ) / a +
        (if a ≤ n + T * M then (2 : ℝ) / T else 0) := by
  exact half_sample_divisibility_proportion_le ha hn hT M (nonMultipleSample p T)
    (filter_subset _ _) (nonMultipleSample_card_ge_half hp T)

/-- Finite double counting converts a mean divisor sum to weighted event counts. -/
theorem sum_divisibility_eq_sum_counts (s : Finset ℤ) (A : Finset ℕ)
    (w : ℕ → ℝ) (v : ℤ → ℤ) :
    (∑ t ∈ s, ∑ a ∈ A, if (a : ℤ) ∣ v t then w a else 0) =
      ∑ a ∈ A, w a * ((s.filter fun t => (a : ℤ) ∣ v t).card : ℝ) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [← sum_filter]
  simp [mul_comm]

end LambertDigits.Thin

#print axioms LambertDigits.Thin.progression_dvd_count_le
#print axioms LambertDigits.Thin.progression_dvd_count_nat_le
#print axioms LambertDigits.Thin.finite_markov_count
#print axioms LambertDigits.Thin.finite_union_count
#print axioms LambertDigits.Thin.exists_avoid_finite_events

#print axioms LambertDigits.Thin.nonMultipleSample_card_ge_half
#print axioms LambertDigits.Thin.window_multiples_card_le

#print axioms LambertDigits.Thin.nonMultipleSample_divisibility_proportion_le
#print axioms LambertDigits.Thin.sum_divisibility_eq_sum_counts
