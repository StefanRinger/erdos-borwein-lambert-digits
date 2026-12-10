import LambertDigits.Additive.ResidueApproximation
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Exact positive-prefix bounds for the thin exceptional prime sources -/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Reciprocal mass of a prime whose value is nonzero modulo g. -/
def primeResidueErrorWeight (w : ℕ → ℕ) (g p : ℕ) : ℝ :=
  if p.Prime ∧ ¬g ∣ w p then (p : ℝ)⁻¹ else 0

/-- Reciprocal tail of precisely the exceptional primes above P. -/
def primeResidueErrorTail (w : ℕ → ℕ) (g P : ℕ) : ℝ :=
  ∑' p : ℕ, if P < p then primeResidueErrorWeight w g p else 0

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), all
exceptional reciprocal weights and their tails are nonnegative. -/
theorem primeResidueErrorNonneg (w : ℕ → ℕ) (g : ℕ) :
    (∀ p : ℕ, 0 ≤ primeResidueErrorWeight w g p) ∧
      ∀ P : ℕ, 0 ≤ primeResidueErrorTail w g P := by
  have hweight : ∀ p : ℕ, 0 ≤ primeResidueErrorWeight w g p := by
    intro p
    unfold primeResidueErrorWeight
    split_ifs <;> positivity
  refine ⟨hweight, fun P => tsum_nonneg ?_⟩
  intro p
  split_ifs <;> first | exact hweight p | exact le_rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every
cutoff tail remains summable when the exceptional reciprocal series is. -/
theorem primeResidueErrorTailSummable (w : ℕ → ℕ) (g P : ℕ)
    (hs : Summable (primeResidueErrorWeight w g)) :
    Summable (fun p : ℕ => if P < p then primeResidueErrorWeight w g p else 0) := by
  apply Summable.of_nonneg_of_le _ _ hs
  · intro p
    split_ifs <;> first | exact (primeResidueErrorNonneg w g).1 p | exact le_rfl
  · intro p
    split_ifs <;> first | exact le_rfl | exact (primeResidueErrorNonneg w g).1 p

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
reciprocal tail tends to zero as the retained prime cutoff grows. -/
theorem primeResidueErrorTailTendsto (w : ℕ → ℕ) (g : ℕ) :
    Tendsto (primeResidueErrorTail w g) atTop (𝓝 0) := by
  have h := ((tendsto_tsum_compl_atTop_zero (primeResidueErrorWeight w g)).comp
    tendsto_finset_range).comp (tendsto_add_atTop_nat 1)
  apply h.congr'
  filter_upwards [] with P
  change (∑' p : {p : ℕ // p ∉ range (P + 1)}, primeResidueErrorWeight w g p) =
    ∑' p : ℕ, if P < p then primeResidueErrorWeight w g p else 0
  calc
    _ = ∑' p : ℕ, ({p : ℕ | p ∉ range (P + 1)}).indicator
        (primeResidueErrorWeight w g) p :=
      _root_.tsum_subtype {p : ℕ | p ∉ range (P + 1)} (primeResidueErrorWeight w g)
    _ = _ := by
      apply tsum_congr
      intro p
      simp [Set.indicator, Nat.succ_le_iff]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), exact
divisibility counts bound the thin-prime exceptions in every positive
prefix without adding an error for each prime. -/
theorem exceptionalPrimeSourceFractionBound (w : ℕ → ℕ) (g P N : ℕ)
    (hs : Summable (primeResidueErrorWeight w g)) :
    (((Ioc 0 N).filter (exceptionalPrimeSource w g P)).card : ℝ) / N ≤
      primeResidueErrorTail w g P := by
  by_cases hN : N = 0
  · simp [hN, (primeResidueErrorNonneg w g).2 P]
  have hNp : 0 < N := Nat.pos_of_ne_zero hN
  let S : Finset ℕ := N.primesLE.filter (fun p => P < p ∧ ¬g ∣ w p)
  let bad : ℕ → Prop := fun n => ∃ p ∈ S, p ∣ n
  have heq : (Ioc 0 N).filter (exceptionalPrimeSource w g P) =
      (Ioc 0 N).filter bad := by
    apply filter_congr
    intro n hn
    obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hn
    constructor
    · rintro ⟨p, hp, hpP, hbad, hdiv⟩
      have hpN := (Nat.le_of_dvd hn0 hdiv).trans hnN
      exact ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpN, hp⟩, hpP, hbad⟩, hdiv⟩
    · rintro ⟨p, hp, hdiv⟩
      exact ⟨p, Nat.prime_of_mem_primesLE (mem_filter.mp hp).1,
        (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2, hdiv⟩
  have hfinite := LambertDigits.Resonance.ZeroBlocks.positive_divisibility_union_fraction_le hNp S id
    (fun p hp => (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos)
  have hsum : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤ primeResidueErrorTail w g P := by
    calc
      _ = ∑ p ∈ S, if P < p then primeResidueErrorWeight w g p else 0 := by
        apply sum_congr rfl
        intro p hp
        have hpp := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
        have hP := (mem_filter.mp hp).2.1
        have hbad := (mem_filter.mp hp).2.2
        simp [hP, primeResidueErrorWeight, hpp, hbad, one_div]
      _ ≤ _ := (primeResidueErrorTailSummable w g P hs).sum_le_tsum S
        (fun p _ => by split_ifs <;> first | exact (primeResidueErrorNonneg w g).1 p | exact le_rfl)
  rw [heq]
  exact hfinite.trans hsum

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
two explicit exceptional source sets cost at most Delta plus the
exceptional-prime reciprocal tail. -/
theorem residueExceptionFractionBound (w : ℕ → ℕ) (g P k N : ℕ)
    (hs : Summable (primeResidueErrorWeight w g)) :
    (((Ioc 0 N).filter
      (fun n => LambertDigits.Binary.badType P k n ∨ exceptionalPrimeSource w g P n)).card : ℝ) / N ≤
      LambertDigits.Binary.badTypeError P k + primeResidueErrorTail w g P := by
  have heq : (Ioc 0 N).filter
      (fun n => LambertDigits.Binary.badType P k n ∨ exceptionalPrimeSource w g P n) =
      (Ioc 0 N).filter (LambertDigits.Binary.badType P k) ∪
        (Ioc 0 N).filter (exceptionalPrimeSource w g P) := by
    ext n
    simp only [mem_filter, mem_union]
    tauto
  rw [heq]
  have hc : (((Ioc 0 N).filter (LambertDigits.Binary.badType P k) ∪
      (Ioc 0 N).filter (exceptionalPrimeSource w g P)).card : ℝ) ≤
      (((Ioc 0 N).filter (LambertDigits.Binary.badType P k)).card : ℝ) +
        (((Ioc 0 N).filter (exceptionalPrimeSource w g P)).card : ℝ) := by
    exact_mod_cast card_union_le ((Ioc 0 N).filter (LambertDigits.Binary.badType P k))
      ((Ioc 0 N).filter (exceptionalPrimeSource w g P))
  calc
    _ ≤ (((Ioc 0 N).filter (LambertDigits.Binary.badType P k)).card : ℝ) / N +
        (((Ioc 0 N).filter (exceptionalPrimeSource w g P)).card : ℝ) / N := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg N)
    _ ≤ _ := add_le_add (LambertDigits.Binary.badType_prefix_mean_le P k N)
      (exceptionalPrimeSourceFractionBound w g P N hs)

end LambertDigits.Additive

#print axioms LambertDigits.Additive.primeResidueErrorNonneg
#print axioms LambertDigits.Additive.primeResidueErrorTailSummable
#print axioms LambertDigits.Additive.primeResidueErrorTailTendsto
#print axioms LambertDigits.Additive.exceptionalPrimeSourceFractionBound
#print axioms LambertDigits.Additive.residueExceptionFractionBound
