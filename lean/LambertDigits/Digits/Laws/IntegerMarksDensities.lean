import LambertDigits.Digits.Laws.Marks

/-!
# Natural densities of the exact integer marks

The finite residue-density assumption and the unconditional first-moment bound
already imply densities for U(n)=u. No additional assumption is introduced.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable section

def exactMarkFrequency (u N : ℕ) : ℝ :=
  (((Icc 1 N).filter (fun n => markU n = u)).card : ℝ) / N

def residueMarkFrequency (R u N : ℕ) : ℝ :=
  (((Icc 1 N).filter (fun n => markU n % 2 ^ R = u)).card : ℝ) / N

def largeMarkFrequency (L N : ℕ) : ℝ :=
  (((Icc 1 N).filter (fun n => L ≤ markU n)).card : ℝ) / N

private theorem mark_prefix_le (N : ℕ) :
    (∑ n ∈ Icc 1 N, (markU n : ℝ)) ≤ 4 * N := by
  have hi : Icc 1 N = Ioc 0 N := by ext n; simp only [mem_Icc, mem_Ioc]; omega
  simpa only [hi] using sum_markU_le_four_mul N

theorem largeMarkCount_mul_le (L N : ℕ) :
    (L : ℝ) * (((Icc 1 N).filter (fun n => L ≤ markU n)).card : ℝ) ≤ 4 * N := by
  calc
    _ = ∑ _n ∈ (Icc 1 N).filter (fun n => L ≤ markU n), (L : ℝ) := by
      simp [mul_comm]
    _ ≤ ∑ n ∈ (Icc 1 N).filter (fun n => L ≤ markU n), (markU n : ℝ) := by
      apply sum_le_sum
      intro n hn
      exact_mod_cast (mem_filter.mp hn).2
    _ ≤ ∑ n ∈ Icc 1 N, (markU n : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ ≤ 4 * N := mark_prefix_le N

theorem largeMarkFrequency_le (L N : ℕ) (hL : 0 < L) :
    largeMarkFrequency L N ≤ 4 / (L : ℝ) := by
  by_cases hN : N = 0
  · simp [largeMarkFrequency, hN]
    positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  unfold largeMarkFrequency
  apply (div_le_iff₀ hNr).mpr
  apply le_of_mul_le_mul_right (a := (L : ℝ)) ?_ hLr
  have hb := largeMarkCount_mul_le L N
  calc
    (((Icc 1 N).filter (fun n => L ≤ markU n)).card : ℝ) * L ≤ 4 * N := by
      simpa only [mul_comm] using hb
    _ = (4 / (L : ℝ) * N) * L := by field_simp

theorem exactMarkFrequency_eq_zero_of_not_odd {u : ℕ} (hu : ¬ Odd u) (N : ℕ) :
    exactMarkFrequency u N = 0 := by
  have hempty : (Icc 1 N).filter (fun n => markU n = u) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro n hn hnu
    apply hu
    rw [← hnu]
    exact markU_odd (Nat.ne_of_gt (mem_Icc.mp hn).1)
  simp [exactMarkFrequency, hempty]

theorem exactMarkFrequency_residue_error (R u N : ℕ) (hu : u < 2 ^ R) :
    dist (exactMarkFrequency u N) (residueMarkFrequency R u N) ≤
      4 / (2 : ℝ) ^ R := by
  let s := Icc 1 N
  let e := s.filter (fun n => markU n = u)
  let r := s.filter (fun n => markU n % 2 ^ R = u)
  let b := s.filter (fun n => 2 ^ R ≤ markU n)
  have her : e ⊆ r := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hn, he⟩
    exact mem_filter.mpr ⟨hn, by simp [he, Nat.mod_eq_of_lt hu]⟩
  have hr : r ⊆ e ∪ b := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hn, hrn⟩
    by_cases hb : 2 ^ R ≤ markU n
    · exact mem_union_right _ (mem_filter.mpr ⟨hn, hb⟩)
    · have he : markU n = u := by
        rwa [Nat.mod_eq_of_lt (Nat.lt_of_not_ge hb)] at hrn
      exact mem_union_left _ (mem_filter.mpr ⟨hn, he⟩)
  have hcard : (r.card : ℝ) ≤ (e.card : ℝ) + b.card := by
    exact_mod_cast (card_le_card hr).trans (card_union_le _ _)
  have hsub : (e.card : ℝ) ≤ r.card := by exact_mod_cast card_le_card her
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have heq : exactMarkFrequency u N = (e.card : ℝ) / N := rfl
  have hrq : residueMarkFrequency R u N = (r.card : ℝ) / N := rfl
  have hbq : largeMarkFrequency (2 ^ R) N = (b.card : ℝ) / N := rfl
  have hle : exactMarkFrequency u N ≤ residueMarkFrequency R u N := by
    rw [heq, hrq]
    exact div_le_div_of_nonneg_right hsub hNn
  have hupper : residueMarkFrequency R u N ≤
      exactMarkFrequency u N + largeMarkFrequency (2 ^ R) N := by
    rw [heq, hrq, hbq, ← add_div]
    exact div_le_div_of_nonneg_right hcard hNn
  have htail := largeMarkFrequency_le (2 ^ R) N (Nat.two_pow_pos R)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at htail
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

private theorem integer_density_decay (C : ℝ) :
    Tendsto (fun R : ℕ => C / (2 : ℝ) ^ R) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  simpa only [mul_zero, div_eq_mul_inv, one_mul, inv_pow] using h

theorem exactMarkFrequency_cauchy {π : MarkDensity} (hπ : marksDensities π) (u : ℕ) :
    CauchySeq (exactMarkFrequency u) := by
  by_cases hu : Odd u
  · apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hsmall := (integer_density_decay 4).eventually_lt_const (by positivity : 0 < ε / 8)
    obtain ⟨R, hRu, hsmallR⟩ := ((eventually_ge_atTop (u + 1)).and hsmall).exists
    have hR : 1 ≤ R := by omega
    have huR : u < 2 ^ R := (by omega : u < R).trans Nat.lt_two_pow_self
    let γ : OddResidue R := ⟨⟨u, huR⟩, hu⟩
    have hlim : Tendsto (residueMarkFrequency R u) atTop (𝓝 (π R γ)) := hπ R hR γ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 4) (by positivity)
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hem := exactMarkFrequency_residue_error R u m huR
    have hen := exactMarkFrequency_residue_error R u n huR
    have hrm := hN m hm
    have hrn := hN n hn
    have ht₁ := dist_triangle (exactMarkFrequency u m) (residueMarkFrequency R u m)
      (exactMarkFrequency u n)
    have ht₂ := dist_triangle (residueMarkFrequency R u m) (π R γ)
      (exactMarkFrequency u n)
    have ht₃ := dist_triangle (π R γ) (residueMarkFrequency R u n)
      (exactMarkFrequency u n)
    have hrn' : dist (π R γ) (residueMarkFrequency R u n) < ε / 4 := by
      simpa only [dist_comm] using hrn
    have hen' : dist (residueMarkFrequency R u n) (exactMarkFrequency u n) ≤
        4 / (2 : ℝ) ^ R := by
      simpa only [dist_comm] using hen
    linarith
  · have heq : exactMarkFrequency u = fun _ => 0 := by
      funext N
      exact exactMarkFrequency_eq_zero_of_not_odd hu N
    rw [heq]
    exact cauchySeq_const 0

theorem exists_exactMarkDensity {π : MarkDensity} (hπ : marksDensities π) (u : ℕ) :
    ∃ p : ℝ, Tendsto (exactMarkFrequency u) atTop (𝓝 p) :=
  cauchySeq_tendsto_of_complete (exactMarkFrequency_cauchy hπ u)

def integerMarkDensity (π : MarkDensity) (hπ : marksDensities π) (u : ℕ) : ℝ :=
  Classical.choose (exists_exactMarkDensity hπ u)

theorem tendsto_exactMarkFrequency (π : MarkDensity) (hπ : marksDensities π) (u : ℕ) :
    Tendsto (exactMarkFrequency u) atTop (𝓝 (integerMarkDensity π hπ u)) :=
  Classical.choose_spec (exists_exactMarkDensity hπ u)

theorem integerMarkDensity_nonneg (π : MarkDensity) (hπ : marksDensities π) (u : ℕ) :
    0 ≤ integerMarkDensity π hπ u :=
  ge_of_tendsto' (tendsto_exactMarkFrequency π hπ u) (fun N =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem integerMarkDensity_eq_zero_of_not_odd (π : MarkDensity) (hπ : marksDensities π)
    {u : ℕ} (hu : ¬ Odd u) : integerMarkDensity π hπ u = 0 := by
  apply tendsto_nhds_unique (tendsto_exactMarkFrequency π hπ u)
  exact tendsto_const_nhds.congr (fun N => (exactMarkFrequency_eq_zero_of_not_odd hu N).symm)

@[simp] theorem integerMarkDensity_zero (π : MarkDensity) (hπ : marksDensities π) :
    integerMarkDensity π hπ 0 = 0 :=
  integerMarkDensity_eq_zero_of_not_odd π hπ (by simp)

/-- Exact frequencies of a finite family sum to its actual source frequency. -/
theorem sum_exactMarkFrequency (s : Finset ℕ) (N : ℕ) :
    (∑ u ∈ s, exactMarkFrequency u N) =
      (((Icc 1 N).filter (fun n => markU n ∈ s)).card : ℝ) / N := by
  simp only [exactMarkFrequency, ← sum_div]
  congr 1
  exact_mod_cast sum_card_fiberwise_eq_card_filter (Icc 1 N) s markU

/-- Finite exact frequencies cannot carry more than the total sample mass. -/
theorem sum_exactMarkFrequency_le_one (s : Finset ℕ) (N : ℕ) :
    (∑ u ∈ s, exactMarkFrequency u N) ≤ 1 := by
  rw [sum_exactMarkFrequency]
  by_cases hN : N = 0
  · simp [hN]
  have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  apply (div_le_iff₀ hNp).mpr
  have hc : ((Icc 1 N).filter (fun n => markU n ∈ s)).card ≤ N := by
    simpa using card_le_card (filter_subset (fun n => markU n ∈ s) (Icc 1 N))
  simpa using (show
    (((Icc 1 N).filter (fun n => markU n ∈ s)).card : ℝ) ≤ N by exact_mod_cast hc)

/-- The exact first moment on a finite collection is its complete filtered source sum. -/
theorem sum_weighted_exactMarkFrequency (s : Finset ℕ) (N : ℕ) :
    (∑ u ∈ s, (u : ℝ) * exactMarkFrequency u N) =
      (∑ n ∈ (Icc 1 N).filter (fun n => markU n ∈ s), (markU n : ℝ)) / N := by
  simp only [exactMarkFrequency, ← mul_div_assoc, ← sum_div]
  congr 1
  rw [← sum_fiberwise_eq_sum_filter (Icc 1 N) s markU (fun n => (markU n : ℝ))]
  apply sum_congr rfl
  intro u hu
  calc
    _ = ∑ _n ∈ (Icc 1 N).filter (fun n => markU n = u), (u : ℝ) := by
      simp [mul_comm]
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      exact_mod_cast (mem_filter.mp hn).2.symm

/-- Uniform bound for every finite part of the exact empirical first moment. -/
theorem sum_weighted_exactMarkFrequency_le_four (s : Finset ℕ) (N : ℕ) :
    (∑ u ∈ s, (u : ℝ) * exactMarkFrequency u N) ≤ 4 := by
  rw [sum_weighted_exactMarkFrequency]
  by_cases hN : N = 0
  · simp [hN]
  have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  apply (div_le_iff₀ hNp).mpr
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (by intros; positivity)).trans (mark_prefix_le N)

theorem sum_integerMarkDensity_le_one (π : MarkDensity) (hπ : marksDensities π)
    (s : Finset ℕ) : (∑ u ∈ s, integerMarkDensity π hπ u) ≤ 1 := by
  apply le_of_tendsto' (tendsto_finsetSum s (fun u _ => tendsto_exactMarkFrequency π hπ u))
  exact sum_exactMarkFrequency_le_one s

theorem sum_weighted_integerMarkDensity_le_four (π : MarkDensity) (hπ : marksDensities π)
    (s : Finset ℕ) : (∑ u ∈ s, (u : ℝ) * integerMarkDensity π hπ u) ≤ 4 := by
  apply le_of_tendsto' (tendsto_finsetSum s
    (fun u _ => (tendsto_exactMarkFrequency π hπ u).const_mul (u : ℝ)))
  exact sum_weighted_exactMarkFrequency_le_four s

theorem summable_integerMarkDensity (π : MarkDensity) (hπ : marksDensities π) :
    Summable (integerMarkDensity π hπ) :=
  summable_of_sum_le (integerMarkDensity_nonneg π hπ) (sum_integerMarkDensity_le_one π hπ)

theorem integerMarkDensity_moment_le_four (π : MarkDensity) (hπ : marksDensities π) :
    (∑' u : ℕ, (u : ℝ) * integerMarkDensity π hπ u) ≤ 4 :=
  Real.tsum_le_of_sum_le
    (fun u => mul_nonneg (Nat.cast_nonneg _) (integerMarkDensity_nonneg π hπ u))
    (sum_weighted_integerMarkDensity_le_four π hπ)

theorem summable_integerMarkDensity_moment (π : MarkDensity) (hπ : marksDensities π) :
    Summable (fun u : ℕ => (u : ℝ) * integerMarkDensity π hπ u) :=
  summable_of_sum_le
    (fun u => mul_nonneg (Nat.cast_nonneg _) (integerMarkDensity_nonneg π hπ u))
    (sum_weighted_integerMarkDensity_le_four π hπ)

/-- Small and large exact marks partition each positive sample. -/
theorem exactMarkFrequency_cutoff (L N : ℕ) (hN : 1 ≤ N) :
    (∑ u ∈ range L, exactMarkFrequency u N) + largeMarkFrequency L N = 1 := by
  rw [sum_exactMarkFrequency]
  unfold largeMarkFrequency
  rw [← add_div]
  have hc : ((Icc 1 N).filter (fun n => markU n < L)).card +
      ((Icc 1 N).filter (fun n => L ≤ markU n)).card = N := by
    simpa only [not_lt, Nat.card_Icc, Nat.add_sub_cancel] using
      (card_filter_add_card_filter_not (s := Icc 1 N) (fun n => markU n < L))
  have heq : ((Icc 1 N).filter (fun n => markU n ∈ range L)) =
      (Icc 1 N).filter (fun n => markU n < L) := by simp
  rw [heq, ← Nat.cast_add, hc, div_self]
  exact_mod_cast Nat.ne_of_gt hN

theorem integerMarkDensity_cutoff_lower (π : MarkDensity) (hπ : marksDensities π)
    (L : ℕ) (hL : 0 < L) :
    1 - 4 / (L : ℝ) ≤ ∑ u ∈ range L, integerMarkDensity π hπ u := by
  apply ge_of_tendsto
    (tendsto_finsetSum (range L) (fun u _ => tendsto_exactMarkFrequency π hπ u))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have heq := exactMarkFrequency_cutoff L N hN
  have hb := largeMarkFrequency_le L N hL
  linarith

/-- No probability mass escapes to unbounded marks. -/
theorem integerMarkDensity_tsum_eq_one (π : MarkDensity) (hπ : marksDensities π) :
    (∑' u : ℕ, integerMarkDensity π hπ u) = 1 := by
  have hs := summable_integerMarkDensity π hπ
  apply le_antisymm
  · exact Real.tsum_le_of_sum_le (integerMarkDensity_nonneg π hπ)
      (sum_integerMarkDensity_le_one π hπ)
  · have hlim : Tendsto (fun R : ℕ => 1 - 4 / (2 : ℝ) ^ R) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (integer_density_decay 4)
    apply le_of_tendsto' hlim
    intro R
    have hlo := integerMarkDensity_cutoff_lower π hπ (2 ^ R) (Nat.two_pow_pos R)
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hlo
    exact hlo.trans (hs.sum_le_tsum (range (2 ^ R))
      (fun u _ => integerMarkDensity_nonneg π hπ u))

/-- A finite family of exact marks in one residue cannot exceed that residue frequency. -/
theorem sum_exactMarkFrequency_residue_le (R v N : ℕ) (s : Finset ℕ)
    (hs : ∀ u ∈ s, u % 2 ^ R = v) :
    (∑ u ∈ s, exactMarkFrequency u N) ≤ residueMarkFrequency R v N := by
  rw [sum_exactMarkFrequency]
  unfold residueMarkFrequency
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast card_le_card (show
    (Icc 1 N).filter (fun n => markU n ∈ s) ⊆
      (Icc 1 N).filter (fun n => markU n % 2 ^ R = v) by
    intro n hn
    rcases mem_filter.mp hn with ⟨hn, hs'⟩
    exact mem_filter.mpr ⟨hn, hs (markU n) hs'⟩)

/-- The residue mass omitted by a finite cutoff consists only of large marks. -/
theorem residueMarkFrequency_cutoff_le (R v L N : ℕ) :
    residueMarkFrequency R v N ≤
      (∑ u ∈ (range L).filter (fun u => u % 2 ^ R = v), exactMarkFrequency u N) +
        largeMarkFrequency L N := by
  let s := Icc 1 N
  let e := s.filter (fun n => markU n ∈ (range L).filter (fun u => u % 2 ^ R = v))
  let r := s.filter (fun n => markU n % 2 ^ R = v)
  let b := s.filter (fun n => L ≤ markU n)
  have hr : r ⊆ e ∪ b := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hn, hrn⟩
    by_cases hb : L ≤ markU n
    · exact mem_union_right _ (mem_filter.mpr ⟨hn, hb⟩)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨hn, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_of_not_ge hb), hrn⟩⟩)
  have hc : (r.card : ℝ) ≤ (e.card : ℝ) + b.card := by
    exact_mod_cast (card_le_card hr).trans (card_union_le _ _)
  rw [sum_exactMarkFrequency]
  change (r.card : ℝ) / N ≤ (e.card : ℝ) / N + (b.card : ℝ) / N
  rw [← add_div]
  exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg N)

theorem sum_integerMarkDensity_residue_le (π : MarkDensity) (hπ : marksDensities π)
    (R : ℕ) (hR : 1 ≤ R) (γ : OddResidue R) (s : Finset ℕ)
    (hs : ∀ u ∈ s, u % 2 ^ R = γ.val.val) :
    (∑ u ∈ s, integerMarkDensity π hπ u) ≤ π R γ := by
  have hl := tendsto_finsetSum s (fun u _ => tendsto_exactMarkFrequency π hπ u)
  have hr : Tendsto (residueMarkFrequency R γ.val.val) atTop (𝓝 (π R γ)) := hπ R hR γ
  exact le_of_tendsto_of_tendsto hl hr
    (Eventually.of_forall (fun N => sum_exactMarkFrequency_residue_le R γ.val.val N s hs))

theorem summable_integerMarkDensity_residue (π : MarkDensity) (hπ : marksDensities π)
    (R v : ℕ) :
    Summable (fun u : ℕ => if u % 2 ^ R = v then integerMarkDensity π hπ u else 0) := by
  apply ((summable_integerMarkDensity π hπ).indicator {u : ℕ | u % 2 ^ R = v}).congr
  intro u
  simp [Set.indicator]

/-- Every given finite residue density is the sum of the exact integer densities. -/
theorem integerMarkDensity_residue_tsum (π : MarkDensity) (hπ : marksDensities π)
    (R : ℕ) (hR : 1 ≤ R) (γ : OddResidue R) :
    (∑' u : ℕ, if u % 2 ^ R = γ.val.val then integerMarkDensity π hπ u else 0) =
      π R γ := by
  let f : ℕ → ℝ := fun u =>
    if u % 2 ^ R = γ.val.val then integerMarkDensity π hπ u else 0
  have hs : Summable f := summable_integerMarkDensity_residue π hπ R γ.val.val
  have hf : ∀ u, 0 ≤ f u := by
    intro u
    dsimp [f]
    split_ifs <;> first | exact integerMarkDensity_nonneg π hπ u | exact le_rfl
  change (∑' u : ℕ, f u) = π R γ
  apply le_antisymm
  · apply Real.tsum_le_of_sum_le hf
    intro s
    change (∑ u ∈ s, if u % 2 ^ R = γ.val.val then integerMarkDensity π hπ u else 0) ≤ π R γ
    rw [← sum_filter]
    apply sum_integerMarkDensity_residue_le π hπ R hR γ
    intro u hu
    exact (mem_filter.mp hu).2
  · have hlower (K : ℕ) :
        π R γ ≤ (∑' u : ℕ, f u) + 4 / (2 : ℝ) ^ K := by
      let t := (range (2 ^ K)).filter (fun u => u % 2 ^ R = γ.val.val)
      have hcut : π R γ ≤
          (∑ u ∈ t, integerMarkDensity π hπ u) + 4 / ((2 ^ K : ℕ) : ℝ) := by
        have hl : Tendsto (residueMarkFrequency R γ.val.val) atTop (𝓝 (π R γ)) :=
          hπ R hR γ
        have hr := (tendsto_finsetSum t
          (fun u _ => tendsto_exactMarkFrequency π hπ u)).add_const
            (4 / ((2 ^ K : ℕ) : ℝ))
        apply le_of_tendsto_of_tendsto hl hr
        apply Eventually.of_forall
        intro N
        exact (residueMarkFrequency_cutoff_le R γ.val.val (2 ^ K) N).trans
          (add_le_add le_rfl (largeMarkFrequency_le (2 ^ K) N (Nat.two_pow_pos K)))
      have hfinite : (∑ u ∈ t, integerMarkDensity π hπ u) ≤ ∑' u : ℕ, f u := by
        have heq : (∑ u ∈ t, integerMarkDensity π hπ u) =
            ∑ u ∈ range (2 ^ K), f u := by
          simp only [t, f, sum_filter]
        rw [heq]
        exact hs.sum_le_tsum _ (fun u _ => hf u)
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hcut
      exact hcut.trans (add_le_add hfinite le_rfl)
    have hlim : Tendsto (fun K : ℕ => (∑' u : ℕ, f u) + 4 / (2 : ℝ) ^ K)
        atTop (𝓝 (∑' u : ℕ, f u)) := by
      simpa only [add_zero] using tendsto_const_nhds.add (integer_density_decay 4)
    exact ge_of_tendsto' hlim hlower

theorem hasSum_integerMarkDensity_residue (π : MarkDensity) (hπ : marksDensities π)
    (R : ℕ) (hR : 1 ≤ R) (γ : OddResidue R) :
    HasSum (fun u : ℕ => if u % 2 ^ R = γ.val.val then integerMarkDensity π hπ u else 0)
      (π R γ) := by
  have h := (summable_integerMarkDensity_residue π hπ R γ.val.val).hasSum
  rwa [integerMarkDensity_residue_tsum π hπ R hR γ] at h

private theorem odd_mod_binary {u R : ℕ} (hu : Odd u) (hR : 1 ≤ R) :
    Odd (u % 2 ^ R) := by
  apply Nat.odd_iff.mpr
  have htwo : 2 ∣ 2 ^ R := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hR
    simp [pow_add]
  exact (Nat.mod_mod_of_dvd u htwo).trans (Nat.odd_iff.mp hu)

/-- Exact integer marks and finite residue marks give the same bounded periodic test. -/
theorem hasSum_integerMarkDensity_periodic_test (π : MarkDensity) (hπ : marksDensities π)
    (R : ℕ) (hR : 1 ≤ R) (f : ℕ → ℂ) :
    HasSum (fun u : ℕ => (integerMarkDensity π hπ u : ℂ) * f (u % 2 ^ R))
      (∑ γ : OddResidue R, (π R γ : ℂ) * f γ.val.val) := by
  have hγ (γ : OddResidue R) :
      HasSum (fun u : ℕ =>
        ((if u % 2 ^ R = γ.val.val then integerMarkDensity π hπ u else 0 : ℝ) : ℂ) *
          f γ.val.val)
        ((π R γ : ℂ) * f γ.val.val) :=
    (Complex.hasSum_ofReal.mpr
      (hasSum_integerMarkDensity_residue π hπ R hR γ)).mul_right (f γ.val.val)
  have hall := hasSum_sum (s := (univ : Finset (OddResidue R))) (fun γ _ => hγ γ)
  apply hall.congr_fun
  intro u
  symm
  by_cases hu : Odd u
  · let γ₀ : OddResidue R :=
      ⟨⟨u % 2 ^ R, Nat.mod_lt _ (Nat.two_pow_pos R)⟩, odd_mod_binary hu hR⟩
    rw [sum_eq_single γ₀]
    · simp [γ₀]
    · intro γ hγ hne
      have hnot : ¬ u % 2 ^ R = γ.val.val := by
        intro heq
        apply hne
        apply Subtype.ext
        apply Fin.ext
        exact heq.symm
      simp [hnot]
    · simp
  · have hp := integerMarkDensity_eq_zero_of_not_odd π hπ hu
    simp [hp]

theorem integerMarkDensity_periodic_test (π : MarkDensity) (hπ : marksDensities π)
    (R : ℕ) (hR : 1 ≤ R) (f : ℕ → ℂ) :
    (∑' u : ℕ, (integerMarkDensity π hπ u : ℂ) * f (u % 2 ^ R)) =
      ∑ γ : OddResidue R, (π R γ : ℂ) * f γ.val.val :=
  (hasSum_integerMarkDensity_periodic_test π hπ R hR f).tsum_eq

end
end LambertDigits.Digits.Laws
