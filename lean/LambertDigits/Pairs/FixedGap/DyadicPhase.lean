import LambertDigits.Pairs.FixedGap.PhaseDensity
import LambertDigits.Pairs.FixedGap.PeriodicWeights

/-! # The literal phase density on every dyadic interval -/

noncomputable section
open Filter Finset
open scoped Classical Topology

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), the exact positive-prefix
partition, with both natural floors retained. -/
theorem eventPrefixPartition (P : ℕ → Prop) {u : ℝ} (hu : 0 ≤ u) :
    ((Ioc 0 ⌊u⌋₊).filter P).card + ((Ioc ⌊u⌋₊ ⌊2*u⌋₊).filter P).card =
      ((Ioc 0 ⌊2*u⌋₊).filter P).card := by
  have hdis : Disjoint ((Ioc 0 ⌊u⌋₊).filter P) ((Ioc ⌊u⌋₊ ⌊2*u⌋₊).filter P) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    have h₁ := (mem_Ioc.mp (mem_filter.mp hn).1).2
    have h₂ := (mem_Ioc.mp (mem_filter.mp hm).1).1
    omega
  rw [← card_union_of_disjoint hdis, ← filter_union,
    Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono (by linarith))]

/-- Paper: cor:single-gap (Corollary 4.7), a literal natural phase
density has the same limit on all real dyadic intervals. -/
theorem dyadicPhaseDensity {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (S : Set (ℤ × ℤ)) {κ : ℝ}
    (hκ : HasPhaseDensity d b m S κ) :
    Tendsto (dyadicEventMass (phaseEvent d b m S)) atTop (𝓝 κ) := by
  have hdouble : Tendsto (fun u : ℝ => (2 : ℝ)*u) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hh := ((hκ.comp hdouble).const_mul 2).sub hκ
  have hlim : 2*κ-κ=κ := by ring
  rw [hlim] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hc : (((Ioc 0 ⌊u⌋₊).filter (phaseEvent d b m S)).card : ℝ) +
      (((Ioc ⌊u⌋₊ ⌊2*u⌋₊).filter (phaseEvent d b m S)).card : ℝ) =
      (((Ioc 0 ⌊2*u⌋₊).filter (phaseEvent d b m S)).card : ℝ) := by
    exact_mod_cast eventPrefixPartition (phaseEvent d b m S) hu.le
  dsimp only [Function.comp_apply, phaseFrequency, dyadicEventMass]
  field_simp
  nlinarith

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.dyadicPhaseDensity
