import LambertDigits.Resonance.ZeroBlocks.Definitions

/-! # The extended coefficient class with divergent active reciprocal sum

The positive fields κ₀ and κ₀_pos assert no density or growth rate.
-/

noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators

namespace LambertDigits.Normality.Divergence

/-- Paper: sec:frame (Section 2), divergence condition in the
    definition of the extended coefficient class. -/
def ActivePrimeDivergence (P : Set ℕ) : Prop :=
  Tendsto (LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P) atTop atTop

/-- Paper: sec:frame (Section 2), the prime cutoff rewritten as an
    ordinary nonnegative partial sum. -/
theorem activePrimeSum_eq_indicator_partialSum {P : Set ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) (x : ℝ) :
    LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x =
      ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
        P.indicator (fun p : ℕ => (p : ℝ)⁻¹) n := by
  classical
  unfold LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum
  rw [Nat.primesLE_eq_filter_range, Finset.filter_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p ∈ P
  · simp [Set.indicator, hp, hP p hp]
  · simp [Set.indicator, hp]

/-- Paper: sec:frame (Section 2), equivalence of the two literal
    formulations of divergence for an active set of primes. -/
theorem activePrimeDivergence_iff_not_summable {P : Set ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) :
    ActivePrimeDivergence P ↔
      ¬ Summable (fun p : P => (1 : ℝ) / (p.val : ℝ)) := by
  classical
  let f : ℕ → ℝ := P.indicator (fun p : ℕ => (p : ℝ)⁻¹)
  have hf : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    by_cases hn : n ∈ P
    · simpa [f, hn] using
        (inv_nonneg.mpr (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
    · simp [f, hn]
  have hsub : Summable (fun p : P => (1 : ℝ) / (p.val : ℝ)) ↔
      Summable f := by
    simpa only [one_div, Function.comp_def, f] using
      (summable_subtype_iff_indicator
        (s := P) (f := fun p : ℕ => (p : ℝ)⁻¹))
  have hcut (x : ℝ) :
      LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x =
        ∑ p ∈ Finset.range (⌊x⌋₊ + 1), f p := by
    simpa only [f] using activePrimeSum_eq_indicator_partialSum hP x
  rw [hsub, not_summable_iff_tendsto_nat_atTop_of_nonneg hf]
  constructor
  · intro hdiv
    change Tendsto
      (fun x : ℝ => LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x)
      atTop atTop at hdiv
    have hnat : Tendsto
        (fun n : ℕ => LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P (n : ℝ))
        atTop atTop :=
      hdiv.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hshift : Tendsto
        (fun n : ℕ => ∑ p ∈ Finset.range (n + 1), f p) atTop atTop := by
      simpa only [hcut, Nat.floor_natCast] using hnat
    exact (tendsto_add_atTop_iff_nat 1).mp hshift
  · intro hsum
    change Tendsto
      (fun x : ℝ => LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x)
      atTop atTop
    have hindex : Tendsto (fun x : ℝ => ⌊x⌋₊ + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ))
    simpa only [Function.comp_def, hcut] using hsum.comp hindex

/-- Paper: class:active-mertens, implication to the
    divergence hypothesis.
-/
theorem activeMertens_implies_divergence {P : Set ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P κ) :
    ActivePrimeDivergence P := by
  obtain ⟨C, _hC, hbound⟩ := hM
  have hlog : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hscale : Tendsto (fun x : ℝ => κ * Real.log (Real.log x))
      atTop atTop :=
    Filter.Tendsto.const_mul_atTop hκ hlog
  have hshift : Tendsto (fun x : ℝ => κ * Real.log (Real.log x) - C)
      atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-C) hscale
  change Tendsto (LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P) atTop atTop
  apply tendsto_atTop_mono' atTop ?_ hshift
  filter_upwards [hbound] with x hx
  have hlo := (abs_le.mp hx).1
  linarith

/-- Paper: sec:frame (Section 2), local data for the extended
    coefficient class with divergent active reciprocal sum.
    The retained fields κ₀ and κ₀_pos carry no density assertion. -/
structure MStarDataDiv (a : ℕ) where
  two_le_a : 2 ≤ a
  S₀ : Finset ℕ
  S₀_prime : ∀ p ∈ S₀, Nat.Prime p
  P₀ : Set ℕ
  P₀_prime : ∀ p ∈ P₀, Nat.Prime p
  P₀_disjoint : ∀ p ∈ P₀, p ∉ S₀
  G : ℕ → ℕ → ℕ
  H : ℕ → ℕ → ℤ
  G_zero : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → G p 0 = 1
  G_one_active : ∀ p ∈ P₀, G p 1 = a
  G_one_inactive : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → p ∉ P₀ → G p 1 = 1
  H_zero : ∀ p ∈ S₀, H p 0 ≠ 0
  K : ℝ
  two_le_K : 2 ≤ K
  C : ℕ → ℝ
  one_le_C : ∀ p ∈ S₀, 1 ≤ C p
  G_growth : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → ∀ v : ℕ,
    (G p v : ℝ) ≤ K ^ v
  H_growth : ∀ p ∈ S₀, ∀ v : ℕ, |(H p v : ℝ)| ≤ C p * K ^ v
  κ₀ : ℝ
  κ₀_pos : 0 < κ₀
  active_divergence : ActivePrimeDivergence P₀

/-- Paper: sec:frame (Section 2), the original combined local factor. -/
def MStarDataDiv.localFactor {a : ℕ} (d : MStarDataDiv a) (p v : ℕ) : ℤ :=
  if p ∈ d.S₀ then d.H p v else (d.G p v : ℤ)

/-- Paper: sec:frame (Section 2), the unnormalized local product,
    including every exceptional factor at valuation zero. -/
def MStarDataDiv.coeff {a : ℕ} (d : MStarDataDiv a) (n : ℕ) : ℤ :=
  (∏ p ∈ d.S₀, d.H p (n.factorization p)) *
    ∏ p ∈ n.factorization.support \ d.S₀, (d.G p (n.factorization p) : ℤ)

/-- Paper: sec:frame (Section 2), class membership on positive indices. -/
def IsMStarDiv (a : ℕ) (g : ℕ → ℤ) : Prop :=
  ∃ d : MStarDataDiv a, ∀ n : ℕ, 0 < n → g n = d.coeff n

/-- Paper: class:active-mertens, the active-Mertens data class
    as a special case of the divergence class.
-/
def MStarDataDiv.ofMertens {a : ℕ}
    (d : LambertDigits.Resonance.ZeroBlocks.MStarData a) : MStarDataDiv a where
  two_le_a := d.two_le_a
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  P₀ := d.P₀
  P₀_prime := d.P₀_prime
  P₀_disjoint := d.P₀_disjoint
  G := d.G
  H := d.H
  G_zero := d.G_zero
  G_one_active := d.G_one_active
  G_one_inactive := d.G_one_inactive
  H_zero := d.H_zero
  K := d.K
  two_le_K := d.two_le_K
  C := d.C
  one_le_C := d.one_le_C
  G_growth := d.G_growth
  H_growth := d.H_growth
  κ₀ := d.κ₀
  κ₀_pos := d.κ₀_pos
  active_divergence := activeMertens_implies_divergence d.κ₀_pos d.active_mertens

/-- Paper: sec:frame (Section 2), unchanged local factors under
    the Mertens-to-divergence embedding. -/
@[simp] theorem MStarDataDiv.localFactor_ofMertens {a : ℕ}
    (d : LambertDigits.Resonance.ZeroBlocks.MStarData a) (p v : ℕ) :
    (MStarDataDiv.ofMertens d).localFactor p v = d.localFactor p v := rfl

/-- Paper: sec:frame (Section 2), unchanged coefficients under
    the Mertens-to-divergence embedding, also at zero and one. -/
@[simp] theorem MStarDataDiv.coeff_ofMertens {a : ℕ}
    (d : LambertDigits.Resonance.ZeroBlocks.MStarData a) (n : ℕ) :
    (MStarDataDiv.ofMertens d).coeff n = d.coeff n := rfl

/-- Paper: sec:frame (Section 2), the subtype-series formulation
    for the active primes of any datum of the new class. -/
theorem MStarDataDiv.active_not_summable {a : ℕ} (d : MStarDataDiv a) :
    ¬ Summable (fun p : d.P₀ => (1 : ℝ) / (p.val : ℝ)) :=
  (activePrimeDivergence_iff_not_summable d.P₀_prime).mp d.active_divergence

/-- Paper: sec:frame (Section 2), inclusion of the original Mertens class
    into the divergence class without changing its coefficient sequence. -/
theorem isMStarDiv_of_isMStar {a : ℕ} {g : ℕ → ℤ}
    (hg : LambertDigits.Resonance.ZeroBlocks.IsMStar a g) : IsMStarDiv a g := by
  obtain ⟨d, hd⟩ := hg
  refine ⟨MStarDataDiv.ofMertens d, ?_⟩
  intro n hn
  exact hd n hn

/-- Paper: sec:frame (Section 2), unchanged actual series under
    the Mertens-to-divergence embedding. -/
@[simp] theorem seriesValue_coeff_ofMertens {a : ℕ}
    (d : LambertDigits.Resonance.ZeroBlocks.MStarData a) (B : ℕ) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue B (MStarDataDiv.ofMertens d).coeff =
      LambertDigits.Resonance.ZeroBlocks.seriesValue B d.coeff := rfl

/-- Paper: sec:frame (Section 2), the actual active scale, starting at two. -/
def activeMass (P : Set ℕ) (x : ℝ) : ℝ :=
  2 + LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x

/-- Paper: sec:frame (Section 2), positivity at every real scale. -/
theorem activeMass_ge_two (P : Set ℕ) (x : ℝ) : 2 ≤ activeMass P x := by
  have hs : 0 ≤ LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x := by
    unfold LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum
    exact Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  unfold activeMass
  linarith

/-- Paper: sec:frame (Section 2), the scale tends to infinity without
    any asserted speed of divergence. -/
theorem activeMass_tendsto_atTop {P : Set ℕ} (hP : ActivePrimeDivergence P) :
    Tendsto (activeMass P) atTop atTop := by
  exact tendsto_atTop_add_const_left atTop (2 : ℝ) hP

/-- Paper: par:orders, the logarithmic active scale diverges.
-/
theorem log_activeMass_tendsto_atTop {P : Set ℕ} (hP : ActivePrimeDivergence P) :
    Tendsto (fun x : ℝ => Real.log (activeMass P x)) atTop atTop :=
  Real.tendsto_log_atTop.comp (activeMass_tendsto_atTop hP)

/-- Paper: sec:frame (Section 2), actual unboundedness of the active scale. -/
theorem activeMass_unbounded {P : Set ℕ} (hP : ActivePrimeDivergence P)
    (R : ℝ) : ∃ x : ℝ, R < activeMass P x :=
  ((activeMass_tendsto_atTop hP).eventually_gt_atTop R).exists

/-- Paper: sec:frame (Section 2), exceptional zero-valuation factors
    are retained even at the coefficient of one. -/
@[simp] theorem MStarDataDiv.coeff_one {a : ℕ} (d : MStarDataDiv a) :
    d.coeff 1 = ∏ p ∈ d.S₀, d.H p 0 := by
  simp [MStarDataDiv.coeff]

#check activePrimeSum_eq_indicator_partialSum
#check activePrimeDivergence_iff_not_summable
#check activeMertens_implies_divergence
#check MStarDataDiv.localFactor_ofMertens
#check MStarDataDiv.coeff_ofMertens
#check MStarDataDiv.active_not_summable
#check isMStarDiv_of_isMStar
#check seriesValue_coeff_ofMertens
#check activeMass_ge_two
#check activeMass_tendsto_atTop
#check log_activeMass_tendsto_atTop
#check activeMass_unbounded
#check MStarDataDiv.coeff_one

#print axioms activePrimeSum_eq_indicator_partialSum
#print axioms activePrimeDivergence_iff_not_summable
#print axioms activeMertens_implies_divergence
#print axioms MStarDataDiv.ofMertens
#print axioms MStarDataDiv.localFactor_ofMertens
#print axioms MStarDataDiv.coeff_ofMertens
#print axioms MStarDataDiv.active_not_summable
#print axioms isMStarDiv_of_isMStar
#print axioms seriesValue_coeff_ofMertens
#print axioms activeMass_ge_two
#print axioms activeMass_tendsto_atTop
#print axioms log_activeMass_tendsto_atTop
#print axioms activeMass_unbounded
#print axioms MStarDataDiv.coeff_one

end LambertDigits.Normality.Divergence
