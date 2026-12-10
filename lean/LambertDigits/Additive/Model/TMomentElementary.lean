import LambertDigits.Additive.Model.TDefinitions

/-!
# Finite moment comparisons for the source set T

This part requires neither EPS nor a correlation assumption. It contains
the finite second Omega moment, the comparison of a shift with truncated
natural-number subtraction, and the general Cauchy--Schwarz step.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

/-- Second factorial moment plus first moment, without an asymptotic assumption. -/
theorem Hplus_second_moment_le (N : ℕ) :
    (∑ m ∈ Icc 1 N, (LambertDigits.Arithmetic.Model.Hplus m : ℝ) ^ 2) ≤
      2 * (LambertDigits.Arithmetic.Model.F (N : ℝ) : ℝ) + (N : ℝ) := by
  have hpoint (h : ℕ) : (h : ℝ) ^ 2 = ((h * (h - 1) : ℕ) : ℝ) + (h : ℝ) := by
    cases h with
    | zero => norm_num
    | succ h => simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_succ]; ring
  have hidentity : (∑ m ∈ Icc 1 N, (LambertDigits.Arithmetic.Model.Hplus m : ℝ) ^ 2) =
      (∑ m ∈ Icc 1 N, ((LambertDigits.Arithmetic.Model.Hplus m * (LambertDigits.Arithmetic.Model.Hplus m - 1) : ℕ) : ℝ)) +
        ∑ m ∈ Icc 1 N, (LambertDigits.Arithmetic.Model.Hplus m : ℝ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun m _ => hpoint (LambertDigits.Arithmetic.Model.Hplus m))
  rw [hidentity]
  apply add_le_add
  · exact_mod_cast LambertDigits.Arithmetic.Model.sum_Hplus_factorial_le N
  · exact_mod_cast (LambertDigits.Arithmetic.Model.sum_Hplus_nat_bounds N).2

/-- Conversion of the existing EPS contract to an eventual second moment.
`TMoments` supplies its already proved value `LambertDigits.Pairs.EqualValues.epsLinear`.
-/
theorem Hplus_second_moment_of_EPS (hEPS : LambertDigits.Arithmetic.Model.EPSLinear) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      (∑ m ∈ Icc 1 N, (LambertDigits.Arithmetic.Model.Hplus m : ℝ) ^ 2) ≤ C * N := by
  obtain ⟨C, hC, x0, _hx0, hF⟩ := hEPS
  refine ⟨2 * C + 1, by positivity, max 1 ⌈x0⌉₊, le_max_left _ _, ?_⟩
  intro N hN
  have hceilN : (⌈x0⌉₊ : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (le_max_right 1 ⌈x0⌉₊).trans hN
  have hFN := hF (N : ℝ) ((Nat.le_ceil x0).trans hceilN)
  have hmoment := Hplus_second_moment_le N
  nlinarith

/-- A translated nonnegative sequence, extended by zero at zero, has no
more mass up to N than the original sequence up to N+1. This includes
the shift by -1 occurring when w(4)=0. -/
theorem sum_nat_sub_shift_le (a : ℕ → ℝ) (ha : ∀ n : ℕ, 0 ≤ a n)
    (ha0 : a 0 = 0) (r N : ℕ) :
    (∑ m ∈ Icc 1 N, a (m + 1 - r)) ≤ ∑ j ∈ Icc 1 (N + 1), a j := by
  let s := (Icc 1 N).filter (fun m => r < m + 1)
  have hsum : (∑ m ∈ Icc 1 N, a (m + 1 - r)) = ∑ m ∈ s, a (m + 1 - r) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm hnot
    have hle : m + 1 ≤ r := by
      by_contra h
      exact hnot (mem_filter.mpr ⟨hm, by omega⟩)
    simpa only [Nat.sub_eq_zero_of_le hle] using ha0
  have hinj : Set.InjOn (fun m : ℕ => m + 1 - r) s := by
    intro m hm n hn heq
    have hm' := (mem_filter.mp hm).2
    have hn' := (mem_filter.mp hn).2
    change m + 1 - r = n + 1 - r at heq
    omega
  have himage : s.image (fun m => m + 1 - r) ⊆ Icc 1 (N + 1) := by
    intro j hj
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hj
    have hm' := mem_filter.mp hm
    have hmN := (mem_Icc.mp hm'.1).2
    apply mem_Icc.mpr
    omega
  calc
    _ = ∑ m ∈ s, a (m + 1 - r) := hsum
    _ = ∑ j ∈ s.image (fun m => m + 1 - r), a j := (sum_image hinj).symm
    _ ≤ ∑ j ∈ Icc 1 (N + 1), a j :=
      sum_le_sum_of_subset_of_nonneg himage (fun j _ _ => ha j)

theorem Hplus_shift_second_moment_le (r N : ℕ) :
    (∑ m ∈ Icc 1 N, (LambertDigits.Arithmetic.Model.Hplus (m + 1 - r) : ℝ) ^ 2) ≤
      ∑ j ∈ Icc 1 (N + 1), (LambertDigits.Arithmetic.Model.Hplus j : ℝ) ^ 2 := by
  exact sum_nat_sub_shift_le (fun j => (LambertDigits.Arithmetic.Model.Hplus j : ℝ) ^ 2)
    (fun j => sq_nonneg _) (by simp [LambertDigits.Arithmetic.Model.Hplus]) r N

/-- The sum of an Omega fiber and its shifted copy controls the second
moment by four copies of the original second moment at N+1. -/
theorem dominated_Hplus_second_moment_le (q : ℕ → ℕ) (r N : ℕ)
    (hdom : ∀ m ∈ Icc 1 N,
      q m ≤ LambertDigits.Arithmetic.Model.Hplus m + LambertDigits.Arithmetic.Model.Hplus (m + 1 - r)) :
    (∑ m ∈ Icc 1 N, (q m : ℝ) ^ 2) ≤
      4 * ∑ j ∈ Icc 1 (N + 1), (LambertDigits.Arithmetic.Model.Hplus j : ℝ) ^ 2 := by
  have hpoint (m : ℕ) (hm : m ∈ Icc 1 N) :
      (q m : ℝ) ^ 2 ≤ 2 * (LambertDigits.Arithmetic.Model.Hplus m : ℝ) ^ 2 +
        2 * (LambertDigits.Arithmetic.Model.Hplus (m + 1 - r) : ℝ) ^ 2 := by
    have hh : (q m : ℝ) ≤ (LambertDigits.Arithmetic.Model.Hplus m : ℝ) +
        (LambertDigits.Arithmetic.Model.Hplus (m + 1 - r) : ℝ) := by exact_mod_cast hdom m hm
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (q m)) hh 2
    nlinarith [sq_nonneg ((LambertDigits.Arithmetic.Model.Hplus m : ℝ) -
      (LambertDigits.Arithmetic.Model.Hplus (m + 1 - r) : ℝ))]
  have hfirst : (∑ m ∈ Icc 1 N, (LambertDigits.Arithmetic.Model.Hplus m : ℝ) ^ 2) ≤
      ∑ j ∈ Icc 1 (N + 1), (LambertDigits.Arithmetic.Model.Hplus j : ℝ) ^ 2 := by
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by omega))
      (fun j _ _ => sq_nonneg _)
  have hsecond := Hplus_shift_second_moment_le r N
  calc
    _ ≤ ∑ m ∈ Icc 1 N, (2 * (LambertDigits.Arithmetic.Model.Hplus m : ℝ) ^ 2 +
        2 * (LambertDigits.Arithmetic.Model.Hplus (m + 1 - r) : ℝ) ^ 2) := sum_le_sum hpoint
    _ = 2 * (∑ m ∈ Icc 1 N, (LambertDigits.Arithmetic.Model.Hplus m : ℝ) ^ 2) +
        2 * (∑ m ∈ Icc 1 N, (LambertDigits.Arithmetic.Model.Hplus (m + 1 - r) : ℝ) ^ 2) := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ _ := by linarith

/-- A two-copy Omega domination preserves a linear second moment, with
the explicit constant 8C and no change in the positive natural threshold. -/
theorem dominated_Hplus_second_moment_eventually (q : ℕ → ℕ) (r : ℕ)
    (hdom : ∀ m : ℕ, q m ≤ LambertDigits.Arithmetic.Model.Hplus m + LambertDigits.Arithmetic.Model.Hplus (m + 1 - r))
    (hmoment : ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      (∑ m ∈ Icc 1 N, (LambertDigits.Arithmetic.Model.Hplus m : ℝ) ^ 2) ≤ C * N) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      (∑ m ∈ Icc 1 N, (q m : ℝ) ^ 2) ≤ C * N := by
  obtain ⟨C, hC, N0, hN0, hbound⟩ := hmoment
  refine ⟨8 * C, by positivity, N0, hN0, ?_⟩
  intro N hN
  have hNpos : 1 ≤ N := hN0.trans hN
  have hNplus : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (show N + 1 ≤ 2 * N by omega)
  calc
    _ ≤ 4 * ∑ j ∈ Icc 1 (N + 1), (LambertDigits.Arithmetic.Model.Hplus j : ℝ) ^ 2 :=
      dominated_Hplus_second_moment_le q r N (fun m _ => hdom m)
    _ ≤ 4 * (C * ((N + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (hbound (N + 1) (by omega)) (by norm_num)
    _ ≤ 4 * (C * (2 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNplus hC.le) (by norm_num)
    _ = (8 * C) * N := by ring

/-- Cauchy--Schwarz for the excess of an arbitrary natural-valued fiber count. -/
theorem fiber_excess_sq_le (s : Finset ℕ) (q : ℕ → ℕ) :
    (∑ m ∈ s, ((q m - 1 : ℕ) : ℝ)) ^ 2 ≤
      ((s.filter (fun m => 2 ≤ q m)).card : ℝ) * ∑ m ∈ s, (q m : ℝ) ^ 2 := by
  let t := s.filter (fun m => 2 ≤ q m)
  have hsum : (∑ m ∈ s, ((q m - 1 : ℕ) : ℝ)) =
      ∑ m ∈ t, ((q m - 1 : ℕ) : ℝ) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm hnot
    have hsmall : q m < 2 := by
      by_contra h
      exact hnot (mem_filter.mpr ⟨hm, by omega⟩)
    have hz : q m - 1 = 0 := by omega
    simp only [hz, Nat.cast_zero]
  have hcs := sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℝ))
    (fun m => ((q m - 1 : ℕ) : ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hmoment : (∑ m ∈ t, (((q m - 1 : ℕ) : ℝ) ^ 2)) ≤
      ∑ m ∈ s, (q m : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ m ∈ t, (q m : ℝ) ^ 2 := by
        apply sum_le_sum
        intro m _
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le (q m) 1) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun m _ _ => sq_nonneg _)
  rw [hsum]
  exact hcs.trans (mul_le_mul_of_nonneg_left hmoment (Nat.cast_nonneg _))

/-- Positive linear excess and a linear second moment force linearly many
multiple fibers. A dominating fiber count can be used for the conclusion. -/
theorem multi_card_linear_of_excess (s : Finset ℕ) (q h : ℕ → ℕ)
    (hdom : ∀ m ∈ s, q m ≤ h m) {δ C x : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hx : 0 < x)
    (hexcess : δ * x ≤ ∑ m ∈ s, ((q m - 1 : ℕ) : ℝ))
    (hmoment : (∑ m ∈ s, (q m : ℝ) ^ 2) ≤ C * x) :
    (δ ^ 2 / C) * x ≤ ((s.filter (fun m => 2 ≤ h m)).card : ℝ) := by
  have hcard : ((s.filter (fun m => 2 ≤ q m)).card : ℝ) ≤
      ((s.filter (fun m => 2 ≤ h m)).card : ℝ) := by
    exact_mod_cast card_le_card (show s.filter (fun m => 2 ≤ q m) ⊆
      s.filter (fun m => 2 ≤ h m) from fun m hm => by
        obtain ⟨hms, hmq⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨hms, hmq.trans (hdom m hms)⟩)
  have hcs : (∑ m ∈ s, ((q m - 1 : ℕ) : ℝ)) ^ 2 ≤
      ((s.filter (fun m => 2 ≤ h m)).card : ℝ) * (C * x) := by
    apply (fiber_excess_sq_le s q).trans
    exact mul_le_mul hcard hmoment
      (sum_nonneg (fun m _ => sq_nonneg _)) (Nat.cast_nonneg _)
  have hsq : (δ * x) ^ 2 ≤ (∑ m ∈ s, ((q m - 1 : ℕ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hδ.le hx.le) hexcess 2
  have hcancel : δ ^ 2 * x ≤ C * ((s.filter (fun m => 2 ≤ h m)).card : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hx).mp
    nlinarith [hsq.trans hcs]
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  nlinarith

/-- Asymptotic natural-prefix form of the preceding finite implication. -/
theorem multi_linear_of_excess_secondMoment (q h : ℕ → ℕ)
    (hdom : ∀ m : ℕ, q m ≤ h m)
    (hexcess : ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, 1 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N → δ * N ≤ ∑ m ∈ Icc 1 N, ((q m - 1 : ℕ) : ℝ))
    (hmoment : ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, 1 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N → (∑ m ∈ Icc 1 N, (q m : ℝ) ^ 2) ≤ C * N) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      c * N ≤ (((Icc 1 N).filter (fun m => 2 ≤ h m)).card : ℝ) := by
  obtain ⟨δ, hδ, NE, hNE, hE⟩ := hexcess
  obtain ⟨C, hC, NM, _hNM, hM⟩ := hmoment
  refine ⟨δ ^ 2 / C, by positivity, max NE NM, hNE.trans (le_max_left _ _), ?_⟩
  intro N hN
  have hEN : NE ≤ N := (le_max_left _ _).trans hN
  have hMN : NM ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact multi_card_linear_of_excess (Icc 1 N) q h (fun m _ => hdom m)
    hδ hC hNpos (hE N hEN) (hM N hMN)

#print axioms Hplus_second_moment_le
#print axioms Hplus_second_moment_of_EPS
#print axioms sum_nat_sub_shift_le
#print axioms dominated_Hplus_second_moment_le
#print axioms dominated_Hplus_second_moment_eventually
#print axioms fiber_excess_sq_le
#print axioms multi_card_linear_of_excess
#print axioms multi_linear_of_excess_secondMoment

end LambertDigits.Additive.Model
