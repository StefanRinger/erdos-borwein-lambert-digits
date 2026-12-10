import LambertDigits.Arithmetic.Model.Globalization
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.NormNum

/-! # Elementary source accounting and multiple representations

Paper: the proof of `thm:omega-unconditional`, Theorem 4.1, lines 79–98.
The only external input in the final implication is `EPSLinear`.
The source error is proved with the explicit bound `1 + log₂ x`.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology

namespace LambertDigits.Arithmetic.Model

/-- Elementary prime-factor bound; adapted from the unchanged basis lemma
`LambertDigits.Digits.Foundation.Resonant.two_pow_Omega_le`.
-/
theorem two_pow_totalFactors_le {n : ℕ} (hn : n ≠ 0) :
    2 ^ ArithmeticFunction.cardFactors n ≤ n := by
  have hsum : ArithmeticFunction.cardFactors n =
      ∑ p ∈ n.primeFactors, n.factorization p := by
    simp only [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization]
  rw [hsum, ← prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      apply prod_le_prod₀ (fun p hp => Nat.zero_le _)
      intro p hp
      exact Nat.pow_le_pow_left ((Nat.mem_primeFactors_of_ne_zero hn).mp hp).1.two_le _
    _ = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hn

/-- No summatory estimate is needed for the elementary bound `2^ω(n) ≤ n`. -/
theorem two_pow_omega_le {n : ℕ} (hn : n ≠ 0) : 2 ^ omega n ≤ n := by
  have hcard : omega n ≤ ArithmeticFunction.cardFactors n := by
    rw [omega, ArithmeticFunction.cardDistinctFactors_apply,
      ArithmeticFunction.cardFactors_apply]
    exact (List.dedup_sublist _).length_le
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hcard).trans
    (two_pow_totalFactors_le hn)

/-- The elementary logarithmic displacement bound used in Theorem.
-/
theorem omega_le_natLog {n : ℕ} (hn : n ≠ 0) : omega n ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by decide) (two_pow_omega_le hn)

/-- At a height `m ≤ N`, all its sources can equally be counted in `[1,N]`. -/
theorem Hplus_eq_card_filter_sources {N m : ℕ} (hm : m ≤ N) :
    Hplus m = ((Icc 1 N).filter fun n => hPlus n = m).card := by
  unfold Hplus
  congr 1
  ext n
  simp only [mem_filter, mem_Icc]
  have hn := source_le_height n
  constructor
  · rintro ⟨⟨h1, h2⟩, heq⟩
    exact ⟨⟨h1, h2.trans hm⟩, heq⟩
  · rintro ⟨⟨h1, _⟩, heq⟩
    exact ⟨⟨h1, heq ▸ hn⟩, heq⟩

/-- Exact source-versus-height identity, before any asymptotic notation. -/
theorem sum_Hplus_eq_card_sources (N : ℕ) :
    (∑ m ∈ Icc 1 N, Hplus m) =
      ((Icc 1 N).filter fun n => hPlus n ≤ N).card := by
  classical
  let s := (Icc 1 N).filter fun n => hPlus n ≤ N
  have he := card_eq_sum_card_fiberwise (s := s) (t := Icc 1 N) (f := hPlus)
    (fun n hn => by
      have hh := mem_filter.mp hn
      exact mem_Icc.mpr ⟨(mem_Icc.mp hh.1).1.trans (source_le_height n), hh.2⟩)
  calc
    (∑ m ∈ Icc 1 N, Hplus m) =
        ∑ m ∈ Icc 1 N, (s.filter fun n => hPlus n = m).card := by
      apply sum_congr rfl
      intro m hm
      rw [Hplus_eq_card_filter_sources (mem_Icc.mp hm).2]
      congr 1
      ext n
      simp only [s, mem_filter]
      constructor
      · intro hh
        exact ⟨⟨hh.1, hh.2.symm ▸ (mem_Icc.mp hm).2⟩, hh.2⟩
      · intro hh
        exact ⟨hh.1.1, hh.2⟩
    _ = s.card := he.symm

/-- Explicit two-sided natural-number accounting.  At most `log₂ N`
sources at the right endpoint can escape above the height cutoff. -/
theorem sum_Hplus_nat_bounds (N : ℕ) :
    N - Nat.log 2 N ≤ ∑ m ∈ Icc 1 N, Hplus m ∧
      (∑ m ∈ Icc 1 N, Hplus m) ≤ N := by
  rw [sum_Hplus_eq_card_sources]
  constructor
  · have hs : Icc 1 (N - Nat.log 2 N) ⊆
        (Icc 1 N).filter (fun n => hPlus n ≤ N) := by
      intro n hn
      have hn' := mem_Icc.mp hn
      have hnN : n ≤ N := hn'.2.trans (Nat.sub_le _ _)
      have hlog := (omega_le_natLog (by omega : n ≠ 0)).trans (Nat.log_mono_right hnN)
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨hn'.1, hnN⟩, ?_⟩
      unfold hPlus
      omega
    simpa using card_le_card hs
  · exact (card_filter_le _ _).trans (by simp)

/-- The total number of representations of positive heights at most `x`. -/
def representationSum (x : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 ⌊x⌋₊, (Hplus m : ℝ)

/-- A fully explicit version of `Σ H₊ = x + O(log x)` in the paper. -/
theorem representationSum_error_le {x : ℝ} (hx : 1 ≤ x) :
    |representationSum x - x| ≤ 1 + Real.logb 2 x := by
  have hx0 : 0 ≤ x := by linarith
  have hN1 : 1 ≤ ⌊x⌋₊ := by simpa using Nat.floor_mono hx
  have hNpos : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)
  have hfloor := Nat.floor_le hx0
  have hfloorlt := Nat.lt_floor_add_one x
  have hlog : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ Real.logb 2 x :=
    (Real.natLog_le_logb ⌊x⌋₊ 2).trans
      (Real.logb_le_logb_of_le (by norm_num) hNpos hfloor)
  have hbounds := sum_Hplus_nat_bounds ⌊x⌋₊
  have hlo : (⌊x⌋₊ : ℝ) - (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ representationSum x := by
    have hh : ((⌊x⌋₊ - Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ representationSum x := by
      unfold representationSum
      exact_mod_cast hbounds.1
    rw [Nat.cast_sub (Nat.log_le_self 2 ⌊x⌋₊)] at hh
    exact hh
  have hhi : representationSum x ≤ (⌊x⌋₊ : ℝ) := by
    unfold representationSum
    exact_mod_cast hbounds.2
  rw [abs_of_nonpos (by linarith : representationSum x - x ≤ 0)]
  linarith

/-- Explicit threshold form of the fact that the endpoint loss is sublinear. -/
theorem one_add_logb_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → 1 + Real.logb 2 x ≤ ε * x := by
  have he := (Real.isLittleO_logb_id_atTop (b := (2 : ℝ))).bound
    (show 0 < ε / 2 by positivity)
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp he
  refine ⟨max 1 (max y₀ (2 / ε)), le_max_left _ _, ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hxy : y₀ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxe : 2 / ε ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hlog := hy₀ x hxy
  have hlog0 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hx0, abs_of_nonneg hlog0] at hlog
  have hconstant := (div_le_iff₀ hε).mp hxe
  nlinarith

/-- Finite source accounting gives a relative lower bound at every large real scale. -/
theorem representationSum_eventually_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      x - ε * x ≤ representationSum x := by
  obtain ⟨x₀, hx₀, hlog⟩ := one_add_logb_eventually_le ε hε
  refine ⟨x₀, hx₀, ?_⟩
  intro x hx
  have herror := representationSum_error_le (hx₀.trans hx)
  have habs := (neg_le_abs (representationSum x - x)).trans (herror.trans (hlog x hx))
  linarith

/-- Counting all ordered distinct pairs in each fiber cannot exceed the
number of ordered distinct collisions in the whole source set. -/
theorem fiber_ordered_pairs_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) :
    (∑ b ∈ t, (s.filter (fun a => f a = b)).card *
      ((s.filter (fun a => f a = b)).card - 1)) ≤
      (s.offDiag.filter fun p => f p.1 = f p.2).card := by
  classical
  let fibers := fun b => (s.filter fun a => f a = b).offDiag
  have hdisj : ∀ b ∈ t, ∀ b' ∈ t, b ≠ b' → Disjoint (fibers b) (fibers b') := by
    intro b _ b' _ hne
    apply disjoint_left.mpr
    intro p hp hp'
    have hp1 := (mem_offDiag.mp hp).1
    have hp1' := (mem_offDiag.mp hp').1
    exact hne ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp1').2)
  have hsub : t.biUnion fibers ⊆ s.offDiag.filter (fun p => f p.1 = f p.2) := by
    intro p hp
    obtain ⟨b, _, hp⟩ := mem_biUnion.mp hp
    obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hp
    exact mem_filter.mpr ⟨mem_offDiag.mpr
      ⟨(mem_filter.mp h1).1, (mem_filter.mp h2).1, hne⟩,
      (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm⟩
  calc
    _ = ∑ b ∈ t, (fibers b).card := by
      apply sum_congr rfl
      intro b _
      simp only [fibers, offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
    _ = (t.biUnion fibers).card := (card_biUnion hdisj).symm
    _ ≤ _ := card_le_card hsub

/-- Ordered collisions are exactly twice the unordered source-pair count. -/
theorem ordered_collision_card (N : ℕ) :
    ((Icc 1 N).offDiag.filter fun p => hPlus p.1 = hPlus p.2).card = 2 * F (N : ℝ) := by
  classical
  let s := (Icc 1 N).offDiag.filter fun p => hPlus p.1 = hPlus p.2
  have hlow : s.filter (fun p => p.1 < p.2) =
      ((Icc 1 N) ×ˢ (Icc 1 N)).filter
        (fun p => p.1 < p.2 ∧ hPlus p.1 = hPlus p.2) := by
    ext p
    simp only [s, mem_filter, mem_offDiag, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2, _⟩, heq⟩, hlt⟩
      exact ⟨⟨h1, h2⟩, hlt, heq⟩
    · rintro ⟨⟨h1, h2⟩, hlt, heq⟩
      exact ⟨⟨⟨h1, h2, ne_of_lt hlt⟩, heq⟩, hlt⟩
  have hswap : (s.filter (fun p => ¬p.1 < p.2)).card =
      (s.filter (fun p => p.1 < p.2)).card := by
    apply card_bij (fun p _ => Prod.swap p)
    · intro p hp
      simp only [s, mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      obtain ⟨⟨⟨h1, h2, hne⟩, heq⟩, hlt⟩ := hp
      exact ⟨⟨⟨h2, h1, Ne.symm hne⟩, heq.symm⟩, by omega⟩
    · intro p _ q _ heq
      exact Prod.swap_injective heq
    · intro p hp
      refine ⟨Prod.swap p, ?_, Prod.swap_swap p⟩
      simp only [s, mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      obtain ⟨⟨⟨h1, h2, hne⟩, heq⟩, hlt⟩ := hp
      exact ⟨⟨⟨h2, h1, Ne.symm hne⟩, heq.symm⟩, by omega⟩
  have hs := card_filter_add_card_filter_not (s := s) (fun p => p.1 < p.2)
  rw [hswap, hlow] at hs
  simpa only [F, Nat.floor_natCast, two_mul] using hs.symm

/-- Every source of a counted height lies below the same source cutoff,
so the factorial second moment is controlled by `2 F`. -/
theorem sum_Hplus_factorial_le (N : ℕ) :
    (∑ m ∈ Icc 1 N, Hplus m * (Hplus m - 1)) ≤ 2 * F (N : ℝ) := by
  have h := fiber_ordered_pairs_le (Icc 1 N) (Icc 1 N) hPlus
  have heq : (∑ m ∈ Icc 1 N, Hplus m * (Hplus m - 1)) =
      ∑ m ∈ Icc 1 N, ((Icc 1 N).filter (fun n => hPlus n = m)).card *
        (((Icc 1 N).filter (fun n => hPlus n = m)).card - 1) := by
    apply sum_congr rfl
    intro m hm
    rw [Hplus_eq_card_filter_sources (mem_Icc.mp hm).2]
  rw [heq]
  exact h.trans_eq (ordered_collision_card N)

/-- Excess representations, with `0-1=0` in the natural summand. -/
def excessSum (x : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 ⌊x⌋₊, ((Hplus m - 1 : ℕ) : ℝ)

/-- Exact identity connecting nonvalues and excess representations. -/
theorem representation_excess_identity (x : ℝ) :
    representationSum x + (V x : ℝ) = (⌊x⌋₊ : ℝ) + excessSum x := by
  classical
  have hpoint (m : ℕ) : (Hplus m : ℝ) + (if Hplus m = 0 then 1 else 0) =
      1 + ((Hplus m - 1 : ℕ) : ℝ) := by
    cases h : Hplus m with
    | zero => simp
    | succ n => simp; ring
  calc
    representationSum x + (V x : ℝ) =
        ∑ m ∈ Icc 1 ⌊x⌋₊, ((Hplus m : ℝ) + if Hplus m = 0 then 1 else 0) := by
      simp [representationSum, V, prefixCount, sum_add_distrib]
      congr 1
      ext m
      simp
    _ = ∑ m ∈ Icc 1 ⌊x⌋₊, (1 + ((Hplus m - 1 : ℕ) : ℝ)) := by
      exact sum_congr rfl (fun m _ => hpoint m)
    _ = (⌊x⌋₊ : ℝ) + excessSum x := by simp [excessSum, sum_add_distrib]

/-- Cauchy–Schwarz with the support restricted to heights with at least two
representations.  This is the finite inequality used in Theorem.
-/
theorem excessSum_sq_le (x : ℝ) :
    excessSum x ^ 2 ≤ (Mtwo x : ℝ) * (2 * (F x : ℝ)) := by
  classical
  let s := (Icc 1 ⌊x⌋₊).filter fun m => 2 ≤ Hplus m
  have hexcess : excessSum x = ∑ m ∈ s, ((Hplus m - 1 : ℕ) : ℝ) := by
    unfold excessSum
    symm
    apply sum_subset (filter_subset _ _)
    intro m hmN hm
    have hh : ¬2 ≤ Hplus m := by
      intro hh
      exact hm (mem_filter.mpr ⟨hmN, hh⟩)
    have hz : Hplus m - 1 = 0 := by omega
    simp [hz]
  have hCS := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
    (fun m => ((Hplus m - 1 : ℕ) : ℝ))
  have hsquares : (∑ m ∈ s, (((Hplus m - 1 : ℕ) : ℝ) ^ 2)) ≤
      2 * (F x : ℝ) := by
    calc
      _ ≤ ∑ m ∈ s, ((Hplus m * (Hplus m - 1) : ℕ) : ℝ) := by
        apply sum_le_sum
        intro m hm
        have hnat : (Hplus m - 1) * (Hplus m - 1) ≤ Hplus m * (Hplus m - 1) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        norm_cast
        simpa only [pow_two] using hnat
      _ ≤ ∑ m ∈ Icc 1 ⌊x⌋₊, ((Hplus m * (Hplus m - 1) : ℕ) : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro m _ _
        exact Nat.cast_nonneg _
      _ ≤ 2 * (F x : ℝ) := by
        have hh := sum_Hplus_factorial_le ⌊x⌋₊
        have hh' : (∑ m ∈ Icc 1 ⌊x⌋₊, ((Hplus m * (Hplus m - 1) : ℕ) : ℝ)) ≤
            2 * (F (⌊x⌋₊ : ℝ) : ℝ) := by exact_mod_cast hh
        simpa only [F, Nat.floor_natCast] using hh' 
  have hsCard : (s.card : ℝ) = (Mtwo x : ℝ) := by
    unfold Mtwo prefixCount
    apply congrArg (fun t : Finset ℕ => (t.card : ℝ))
    ext m
    simp [s]
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hCS
  rw [← hexcess, hsCard] at hCS
  exact hCS.trans (mul_le_mul_of_nonneg_left hsquares (Nat.cast_nonneg _))

/-- The elementary implication in Theorem: the lower nonvalue density
and the named EPS linear-pair estimate force linearly many repeated heights.
-/
theorem multiple_linear_of_empty_global_eps
    (hGlobal : emptyGlobal) (hEPS : EPSLinear) : multipleLinear := by
  let ρ : ℝ := Real.exp (-1)
  have hρ : 0 < ρ := Real.exp_pos _
  obtain ⟨xV, hxV, hV⟩ := hGlobal (ρ / 4) (by positivity)
  obtain ⟨xH, hxH, hH⟩ := representationSum_eventually_lower (ρ / 4) (by positivity)
  obtain ⟨C, hC, xF, hxF, hF⟩ := hEPS
  refine ⟨ρ ^ 2 / (8 * C), by positivity, max xV (max xH xF), ?_, ?_⟩
  · exact hxV.trans (le_max_left _ _)
  · intro x hx
    have hxV' : xV ≤ x := (le_max_left _ _).trans hx
    have hxH' : xH ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
    have hxF' : xF ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
    have hx1 : 1 ≤ x := hxV.trans hxV'
    have hxpos : 0 < x := by linarith
    have hv := hV x hxV'
    have hh := hH x hxH'
    have hf := hF x hxF'
    have hid := representation_excess_identity x
    have hfloor := Nat.floor_le hxpos.le
    have hexcess : (ρ / 2) * x ≤ excessSum x := by
      change (ρ - ρ / 4) * x ≤ (V x : ℝ) at hv
      linarith
    have hnonneg : 0 ≤ (ρ / 2) * x := by positivity
    have hsq : ((ρ / 2) * x) ^ 2 ≤ excessSum x ^ 2 :=
      pow_le_pow_left₀ hnonneg hexcess 2
    have hCS := excessSum_sq_le x
    have hpair : excessSum x ^ 2 ≤ (Mtwo x : ℝ) * (2 * C * x) := by
      apply hCS.trans
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      nlinarith
    have hcancel : (ρ / 2) ^ 2 * x ≤ 2 * C * (Mtwo x : ℝ) := by
      apply (mul_le_mul_iff_of_pos_right hxpos).mp
      nlinarith [hsq.trans hpair]
    have hden : 0 < 8 * C := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith

/-- Theorem, together with EPS III, implies Theorem.
-/
theorem multiple_linear_of_empty_dyadic_eps
    (hLeer : emptyDyadic) (hEPS : EPSLinear) : multipleLinear :=
  multiple_linear_of_empty_global_eps (empty_global_of_empty_dyadic hLeer) hEPS

#print axioms LambertDigits.Arithmetic.Model.representationSum_error_le
#print axioms LambertDigits.Arithmetic.Model.excessSum_sq_le
#print axioms LambertDigits.Arithmetic.Model.multiple_linear_of_empty_dyadic_eps

end LambertDigits.Arithmetic.Model
