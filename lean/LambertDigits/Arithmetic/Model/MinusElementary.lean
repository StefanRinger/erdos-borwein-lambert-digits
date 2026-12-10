import LambertDigits.Arithmetic.Model.MinusFoundations
import LambertDigits.Arithmetic.Model.Multiple

/-!
# Elementary source accounting for `n - ω(n)`

All positive sources of a height `m` lie below `2m`; unlike the plus case,
the source cutoff in the pair bound is therefore initially `2x`.
Any linear collision input for this sign is a separately named hypothesis.
-/

noncomputable section
open Finset Filter Real
open scoped BigOperators Topology Classical

namespace LambertDigits.Arithmetic.Model

theorem two_mul_omega_le (n : ℕ) : 2 * omega n ≤ n := by
  by_cases hn : n = 0
  · subst n
    simp [omega]
  · exact (Nat.mul_le_pow (by decide : 2 ≠ 1) (omega n)).trans (two_pow_omega_le hn)

theorem source_le_twice_hMinus (n : ℕ) : n ≤ 2 * hMinus n := by
  have h := two_mul_omega_le n
  unfold hMinus
  omega

theorem source_le_twice_heightMinus {n m : ℕ} (heq : hMinus n = m) : n ≤ 2 * m := by
  simpa only [heq] using source_le_twice_hMinus n

theorem hMinus_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ hMinus n := by
  have h := source_le_twice_hMinus n
  omega

theorem hMinus_le_source (n : ℕ) : hMinus n ≤ n := Nat.sub_le _ _

/-- The finite fiber definition counts every positive source, with no omission. -/
theorem Hminus_eq_zero_iff (m : ℕ) :
    Hminus m = 0 ↔ ∀ n : ℕ, 1 ≤ n → hMinus n ≠ m := by
  simp only [Hminus, card_eq_zero, filter_eq_empty_iff, mem_Icc]
  constructor
  · intro h n hn heq
    exact h ⟨hn, source_le_twice_heightMinus heq⟩ heq
  · intro h n hn
    exact h n hn.1

theorem Hminus_eq_card_filter_sources {N m : ℕ} (hm : m ≤ N) :
    Hminus m = ((Icc 1 (2 * N)).filter fun n => hMinus n = m).card := by
  unfold Hminus
  congr 1
  ext n
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, heq⟩
    exact ⟨⟨h1, h2.trans (Nat.mul_le_mul_left 2 hm)⟩, heq⟩
  · rintro ⟨⟨h1, _⟩, heq⟩
    exact ⟨⟨h1, source_le_twice_heightMinus heq⟩, heq⟩

theorem sum_Hminus_eq_card_sources (N : ℕ) :
    (∑ m ∈ Icc 1 N, Hminus m) =
      ((Icc 1 (2 * N)).filter fun n => hMinus n ≤ N).card := by
  let S := (Icc 1 (2 * N)).filter fun n => hMinus n ≤ N
  have he := card_eq_sum_card_fiberwise (s := S) (t := Icc 1 N) (f := hMinus)
    (fun n hn => by
      have hh := mem_filter.mp hn
      exact mem_Icc.mpr ⟨hMinus_pos (mem_Icc.mp hh.1).1, hh.2⟩)
  calc
    (∑ m ∈ Icc 1 N, Hminus m) =
        ∑ m ∈ Icc 1 N, (S.filter fun n => hMinus n = m).card := by
      apply sum_congr rfl
      intro m hm
      rw [Hminus_eq_card_filter_sources (mem_Icc.mp hm).2]
      congr 1
      ext n
      simp only [S, mem_filter]
      constructor
      · intro hh
        exact ⟨⟨hh.1, hh.2.symm ▸ (mem_Icc.mp hm).2⟩, hh.2⟩
      · intro hh
        exact ⟨hh.1.1, hh.2⟩
    _ = S.card := he.symm

/-- Every source up to `N` is represented below `N`; any extra source lies
within `log₂(2N)` of the upper source endpoint. -/
theorem sum_Hminus_nat_bounds (N : ℕ) :
    N ≤ ∑ m ∈ Icc 1 N, Hminus m ∧
      (∑ m ∈ Icc 1 N, Hminus m) ≤ N + Nat.log 2 (2 * N) := by
  rw [sum_Hminus_eq_card_sources]
  constructor
  · have hsub : Icc 1 N ⊆ (Icc 1 (2 * N)).filter fun n => hMinus n ≤ N := by
      intro n hn
      have hn' := mem_Icc.mp hn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn'.1, by omega⟩, (hMinus_le_source n).trans hn'.2⟩
    simpa using card_le_card hsub
  · have hsub : ((Icc 1 (2 * N)).filter fun n => hMinus n ≤ N) ⊆
        Icc 1 (N + Nat.log 2 (2 * N)) := by
      intro n hn
      obtain ⟨hn, hh⟩ := mem_filter.mp hn
      have hn' := mem_Icc.mp hn
      have homega := (omega_le_natLog (by omega : n ≠ 0)).trans
        (Nat.log_mono_right hn'.2)
      have hsmall := two_mul_omega_le n
      unfold hMinus at hh
      exact mem_Icc.mpr ⟨hn'.1, by omega⟩
    simpa using card_le_card hsub

def representationSumMinus (x : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 ⌊x⌋₊, (Hminus m : ℝ)

theorem representationSumMinus_ge_floor (x : ℝ) :
    (⌊x⌋₊ : ℝ) ≤ representationSumMinus x := by
  unfold representationSumMinus
  exact_mod_cast (sum_Hminus_nat_bounds ⌊x⌋₊).1

theorem representationSumMinus_error_le {x : ℝ} (hx : 1 ≤ x) :
    |representationSumMinus x - x| ≤ 1 + logb 2 (2 * x) := by
  have hx0 : 0 ≤ x := by linarith
  have hN1 : 1 ≤ ⌊x⌋₊ := by simpa using Nat.floor_mono hx
  have hNpos : (0 : ℝ) < (2 * ⌊x⌋₊ : ℕ) := by
    exact_mod_cast (show 0 < 2 * ⌊x⌋₊ by omega)
  have hfloor := Nat.floor_le hx0
  have hfloorlt := Nat.lt_floor_add_one x
  have harg : ((2 * ⌊x⌋₊ : ℕ) : ℝ) ≤ 2 * x := by push_cast; linarith
  have hlog : (Nat.log 2 (2 * ⌊x⌋₊) : ℝ) ≤ logb 2 (2 * x) :=
    (natLog_le_logb (2 * ⌊x⌋₊) 2).trans
      (logb_le_logb_of_le (by norm_num) hNpos harg)
  have hlo := representationSumMinus_ge_floor x
  have hhi : representationSumMinus x ≤
      (⌊x⌋₊ : ℝ) + (Nat.log 2 (2 * ⌊x⌋₊) : ℝ) := by
    unfold representationSumMinus
    exact_mod_cast (sum_Hminus_nat_bounds ⌊x⌋₊).2
  have hlog0 : 0 ≤ logb 2 (2 * x) := logb_nonneg (by norm_num) (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem empty_minus_global_of_empty_minus_dyadic (h : emptyMinusDyadic) : emptyMinusGlobal := by
  apply global_lower_of_dyadic_increment (fun x => (Vminus x : ℝ)) (exp (-1))
      (fun x => Nat.cast_nonneg (Vminus x))
  intro ε hε
  obtain ⟨Y0, hY0, hlocal⟩ := h ε hε
  refine ⟨Y0, hY0, ?_⟩
  intro Y hY
  have hYpos : 0 ≤ Y := by linarith
  have hc : (Vminus Y : ℝ) + (VdyadicMinus Y : ℝ) = (Vminus (2 * Y) : ℝ) := by
    exact_mod_cast prefixCount_add_dyadicCount (fun m => Hminus m = 0) Y hYpos
  have hv := hlocal Y hY
  linarith

theorem ordered_collision_card_minus (N : ℕ) :
    ((Icc 1 N).offDiag.filter fun p => hMinus p.1 = hMinus p.2).card =
      2 * Fminus (N : ℝ) := by
  let S := (Icc 1 N).offDiag.filter fun p => hMinus p.1 = hMinus p.2
  have hlo : S.filter (fun p => p.1 < p.2) =
      ((Icc 1 N) ×ˢ (Icc 1 N)).filter
        (fun p => p.1 < p.2 ∧ hMinus p.1 = hMinus p.2) := by
    ext p
    simp only [S, mem_filter, mem_offDiag, mem_product]
    constructor
    · rintro ⟨⟨⟨hp, hq, _⟩, heq⟩, hlt⟩
      exact ⟨⟨hp, hq⟩, hlt, heq⟩
    · rintro ⟨⟨hp, hq⟩, hlt, heq⟩
      exact ⟨⟨⟨hp, hq, ne_of_lt hlt⟩, heq⟩, hlt⟩
  have hswap : (S.filter (fun p => ¬p.1 < p.2)).card =
      (S.filter (fun p => p.1 < p.2)).card := by
    apply card_bij (fun p _ => Prod.swap p)
    · intro p hp
      simp only [S, mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      obtain ⟨⟨⟨hp, hq, hne⟩, heq⟩, hlt⟩ := hp
      exact ⟨⟨⟨hq, hp, Ne.symm hne⟩, heq.symm⟩, by omega⟩
    · intro p _ q _ heq
      exact Prod.swap_injective heq
    · intro p hp
      refine ⟨Prod.swap p, ?_, Prod.swap_swap p⟩
      simp only [S, mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      obtain ⟨⟨⟨hp, hq, hne⟩, heq⟩, hlt⟩ := hp
      exact ⟨⟨⟨hq, hp, Ne.symm hne⟩, heq.symm⟩, by omega⟩
  have hs := card_filter_add_card_filter_not (s := S) (fun p => p.1 < p.2)
  rw [hswap, hlo] at hs
  simpa only [Fminus, Nat.floor_natCast, two_mul] using hs.symm

/-- The source cutoff is `2N`, not `N`, for the minus map. -/
theorem sum_Hminus_factorial_le (N : ℕ) :
    (∑ m ∈ Icc 1 N, Hminus m * (Hminus m - 1)) ≤ 2 * Fminus (2 * (N : ℝ)) := by
  have h := fiber_ordered_pairs_le (Icc 1 (2 * N)) (Icc 1 N) hMinus
  have heq : (∑ m ∈ Icc 1 N, Hminus m * (Hminus m - 1)) =
      ∑ m ∈ Icc 1 N, ((Icc 1 (2 * N)).filter (fun n => hMinus n = m)).card *
        (((Icc 1 (2 * N)).filter (fun n => hMinus n = m)).card - 1) := by
    apply sum_congr rfl
    intro m hm
    rw [Hminus_eq_card_filter_sources (mem_Icc.mp hm).2]
  rw [heq]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    h.trans_eq (ordered_collision_card_minus (2 * N))

def excessSumMinus (x : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 ⌊x⌋₊, ((Hminus m - 1 : ℕ) : ℝ)

theorem representation_excess_identity_minus (x : ℝ) :
    representationSumMinus x + (Vminus x : ℝ) = (⌊x⌋₊ : ℝ) + excessSumMinus x := by
  have hpoint (m : ℕ) : (Hminus m : ℝ) + (if Hminus m = 0 then 1 else 0) =
      1 + ((Hminus m - 1 : ℕ) : ℝ) := by
    cases h : Hminus m with
    | zero => simp
    | succ n => simp; ring
  calc
    representationSumMinus x + (Vminus x : ℝ) =
        ∑ m ∈ Icc 1 ⌊x⌋₊, ((Hminus m : ℝ) + if Hminus m = 0 then 1 else 0) := by
      simp [representationSumMinus, Vminus, prefixCount, sum_add_distrib]
      congr 1
      ext m
      simp
    _ = ∑ m ∈ Icc 1 ⌊x⌋₊, (1 + ((Hminus m - 1 : ℕ) : ℝ)) :=
      sum_congr rfl (fun m hm => hpoint m)
    _ = (⌊x⌋₊ : ℝ) + excessSumMinus x := by simp [excessSumMinus, sum_add_distrib]

theorem excessSumMinus_ge_V (x : ℝ) : (Vminus x : ℝ) ≤ excessSumMinus x := by
  linarith [representation_excess_identity_minus x, representationSumMinus_ge_floor x]

theorem excessSumMinus_sq_le {x : ℝ} (hx : 0 ≤ x) :
    excessSumMinus x ^ 2 ≤ (MtwoMinus x : ℝ) * (2 * (Fminus (2 * x) : ℝ)) := by
  let S := (Icc 1 ⌊x⌋₊).filter fun m => 2 ≤ Hminus m
  have hexcess : excessSumMinus x = ∑ m ∈ S, ((Hminus m - 1 : ℕ) : ℝ) := by
    unfold excessSumMinus
    symm
    apply sum_subset (filter_subset _ _)
    intro m hmN hm
    have hh : ¬2 ≤ Hminus m := by
      intro hh
      exact hm (mem_filter.mpr ⟨hmN, hh⟩)
    have hz : Hminus m - 1 = 0 := by omega
    simp [hz]
  have hCS := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
    (fun m => ((Hminus m - 1 : ℕ) : ℝ))
  have hsquares : (∑ m ∈ S, (((Hminus m - 1 : ℕ) : ℝ) ^ 2)) ≤
      2 * (Fminus (2 * x) : ℝ) := by
    calc
      _ ≤ ∑ m ∈ S, ((Hminus m * (Hminus m - 1) : ℕ) : ℝ) := by
        apply sum_le_sum
        intro m hm
        have hnat : (Hminus m - 1) * (Hminus m - 1) ≤ Hminus m * (Hminus m - 1) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        norm_cast
        simpa only [pow_two] using hnat
      _ ≤ ∑ m ∈ Icc 1 ⌊x⌋₊, ((Hminus m * (Hminus m - 1) : ℕ) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun m hm hn => Nat.cast_nonneg _)
      _ ≤ 2 * (Fminus (2 * (⌊x⌋₊ : ℝ)) : ℝ) := by
        exact_mod_cast sum_Hminus_factorial_le ⌊x⌋₊
      _ ≤ 2 * (Fminus (2 * x) : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hdouble : 2 * (⌊x⌋₊ : ℝ) ≤ 2 * x := by linarith [Nat.floor_le hx]
        have hmono : Fminus (2 * (⌊x⌋₊ : ℝ)) ≤ Fminus (2 * x) := Fminus_mono hdouble
        exact Nat.cast_le.mpr hmono
  have hsCard : (S.card : ℝ) = (MtwoMinus x : ℝ) := by
    unfold MtwoMinus prefixCount
    apply congrArg (fun T : Finset ℕ => (T.card : ℝ))
    ext m
    simp [S]
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hCS
  rw [← hexcess, hsCard] at hCS
  exact hCS.trans (mul_le_mul_of_nonneg_left hsquares (Nat.cast_nonneg _))

/-- A separate hypothetical linear pair bound for Minus gives repeated heights.
This theorem does not identify that hypothesis with the Plus EPS theorem. -/
theorem multiple_minus_linear_of_empty_minus_global_eps
    (hGlobal : emptyMinusGlobal) (hEPS : EPSMinusLinear) : multipleMinusLinear := by
  let ρ : ℝ := exp (-1)
  have hρ : 0 < ρ := exp_pos _
  obtain ⟨xV, hxV, hV⟩ := hGlobal (ρ / 2) (by positivity)
  obtain ⟨C, hC, xF, hxF, hF⟩ := hEPS
  refine ⟨ρ ^ 2 / (16 * C), by positivity, max xV xF, hxV.trans (le_max_left _ _), ?_⟩
  intro x hx
  have hxV' : xV ≤ x := (le_max_left _ _).trans hx
  have hxF' : xF ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 ≤ x := hxV.trans hxV'
  have hxpos : 0 < x := by linarith
  have hv := hV x hxV'
  have hf := hF (2 * x) (by linarith)
  have hexcess : (ρ / 2) * x ≤ excessSumMinus x := by
    change (ρ - ρ / 2) * x ≤ (Vminus x : ℝ) at hv
    linarith [excessSumMinus_ge_V x]
  have hsq : ((ρ / 2) * x) ^ 2 ≤ excessSumMinus x ^ 2 :=
    pow_le_pow_left₀ (by positivity) hexcess 2
  have hCS := excessSumMinus_sq_le hxpos.le
  have hpair : excessSumMinus x ^ 2 ≤ (MtwoMinus x : ℝ) * (4 * C * x) := by
    apply hCS.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    nlinarith
  have hcancel : (ρ / 2) ^ 2 * x ≤ 4 * C * (MtwoMinus x : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hxpos).mp
    nlinarith [hsq.trans hpair]
  have hden : 0 < 16 * C := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  nlinarith

theorem multiple_minus_linear_of_empty_minus_dyadic_eps
    (hLeer : emptyMinusDyadic) (hEPS : EPSMinusLinear) : multipleMinusLinear :=
  multiple_minus_linear_of_empty_minus_global_eps (empty_minus_global_of_empty_minus_dyadic hLeer) hEPS

#print axioms Hminus_eq_zero_iff
#print axioms representationSumMinus_error_le
#print axioms empty_minus_global_of_empty_minus_dyadic
#print axioms excessSumMinus_sq_le
#print axioms multiple_minus_linear_of_empty_minus_dyadic_eps

end LambertDigits.Arithmetic.Model
