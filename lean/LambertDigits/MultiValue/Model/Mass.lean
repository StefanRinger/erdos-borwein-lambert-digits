import LambertDigits.MultiValue.Model.Class
import LambertDigits.MultiValue.Model.NormalityPivot
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp

/-! # Class masses and the literal positive-share condition

The statements below connect the finite selection lemmas to the arithmetic
prime classes.
-/

noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators

namespace LambertDigits.MultiValue.Model.MultiValueData

variable {r : ℕ} {a : Fin r → ℕ} (d : MultiValueData a)

theorem classMass_nonneg (b : Fin r) (x : ℝ) : 0 ≤ d.classMass b x := by
  unfold classMass LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum
  exact Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))

/-- disjointness makes the indicator of the active union
the sum of the class indicators, including primes of reciprocal weight zero.
-/
theorem active_indicator_eq_sum (p : ℕ) :
    d.P₀.indicator (fun p : ℕ => (p : ℝ)⁻¹) p =
      ∑ b : Fin r, (d.P b).indicator (fun p : ℕ => (p : ℝ)⁻¹) p := by
  by_cases hp : p ∈ d.P₀
  · obtain ⟨b, hb⟩ := hp
    rw [Set.indicator_of_mem (show p ∈ d.P₀ from ⟨b, hb⟩),
      Finset.sum_eq_single b]
    · simp only [Set.indicator_of_mem hb]
    · intro c _ hcb
      apply Set.indicator_of_notMem
      intro hc
      exact hcb (d.class_unique hc hb)
    · intro hbnot
      exact (hbnot (Finset.mem_univ b)).elim
  · rw [Set.indicator_of_notMem hp]
    symm
    apply Finset.sum_eq_zero
    intro b _
    apply Set.indicator_of_notMem
    intro hb
    exact hp ⟨b, hb⟩

/-- the exact decomposition of the active reciprocal mass.
-/
theorem sum_classMass (x : ℝ) :
    (∑ b : Fin r, d.classMass b x) =
      LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum d.P₀ x := by
  calc
    _ = ∑ b : Fin r, ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
        (d.P b).indicator (fun p : ℕ => (p : ℝ)⁻¹) n := by
      apply Finset.sum_congr rfl
      intro b _
      exact LambertDigits.Normality.Divergence.activePrimeSum_eq_indicator_partialSum (d.P_prime b) x
    _ = ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
        ∑ b : Fin r, (d.P b).indicator (fun p : ℕ => (p : ℝ)⁻¹) n :=
      Finset.sum_comm
    _ = _ := by
      rw [LambertDigits.Normality.Divergence.activePrimeSum_eq_indicator_partialSum d.P₀_prime]
      exact Finset.sum_congr rfl (fun n _ => (d.active_indicator_eq_sum n).symm)

theorem activeMass_eq_two_add_sum (x : ℝ) :
    d.activeMass x = 2 + ∑ b : Fin r, d.classMass b x := by
  rw [d.sum_classMass]
  rfl

theorem classMass_le_activeMass (b : Fin r) (x : ℝ) :
    d.classMass b x ≤ d.activeMass x := by
  have h := Finset.single_le_sum (fun c _ => d.classMass_nonneg c x)
    (Finset.mem_univ b)
  rw [d.activeMass_eq_two_add_sum]
  linarith

/-- a union of classes has at most total active mass.
-/
theorem sum_classMass_le_activeMass (I : Finset (Fin r)) (x : ℝ) :
    (∑ b ∈ I, d.classMass b x) ≤ d.activeMass x := by
  have h : (∑ b ∈ I, d.classMass b x) ≤ ∑ b : Fin r, d.classMass b x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun b _ _ => d.classMass_nonneg b x)
  rw [d.activeMass_eq_two_add_sum]
  linarith

/-- A ratio bounded between zero and one has strictly positive lower limit
exactly when its numerator eventually dominates a fixed positive fraction
of its positive denominator.
-/
theorem positive_share_iff_liminf (mass : ℝ → ℝ)
    (hmass : ∀ x, 0 ≤ mass x) (hupper : ∀ x, mass x ≤ d.activeMass x) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c * d.activeMass x ≤ mass x) ↔
      0 < Filter.liminf (fun x => mass x / d.activeMass x) atTop := by
  have hpos (x : ℝ) : 0 < d.activeMass x := lt_of_lt_of_le (by norm_num) (d.activeMass_ge_two x)
  have hnonneg (x : ℝ) : 0 ≤ mass x / d.activeMass x :=
    div_nonneg (hmass x) (hpos x).le
  have hone (x : ℝ) : mass x / d.activeMass x ≤ 1 :=
    (div_le_one (hpos x)).mpr (hupper x)
  have hlower : IsBoundedUnder (· ≥ ·) atTop (fun x => mass x / d.activeMass x) :=
    isBoundedUnder_of ⟨0, hnonneg⟩
  have hbounded : IsCoboundedUnder (· ≥ ·) atTop (fun x => mass x / d.activeMass x) :=
    isCoboundedUnder_ge_of_le atTop hone
  constructor
  · rintro ⟨c, hc, hevent⟩
    apply hc.trans_le
    apply le_liminf_of_le hbounded
    exact hevent.mono (fun x hx => (le_div_iff₀ (hpos x)).mpr hx)
  · intro hlim
    obtain ⟨c, hc, hclim⟩ := exists_between hlim
    refine ⟨c, hc, ?_⟩
    exact (eventually_lt_of_lt_liminf hclim hlower).mono
      (fun x hx => (le_div_iff₀ (hpos x)).mp hx.le)

/-- the definition is the paper's strictly positive liminf,
with no density or Mertens-rate hypothesis added.
-/
theorem hasPositiveMassShare_iff_liminf (b : Fin r) :
    d.HasPositiveMassShare b ↔
      0 < Filter.liminf (fun x => d.classMass b x / d.activeMass x) atTop :=
  d.positive_share_iff_liminf (d.classMass b) (d.classMass_nonneg b)
    (d.classMass_le_activeMass b)

/-- the eventual combined-share condition is
exactly the strictly positive liminf of the combined mass ratio.
-/
theorem hasPositiveCombinedMassShare_iff_liminf (I : Finset (Fin r)) :
    d.HasPositiveCombinedMassShare I ↔
      0 < Filter.liminf
        (fun x => (∑ b ∈ I, d.classMass b x) / d.activeMass x) atTop :=
  d.positive_share_iff_liminf (fun x => ∑ b ∈ I, d.classMass b x)
    (fun x => Finset.sum_nonneg (fun b _ => d.classMass_nonneg b x))
    (d.sum_classMass_le_activeMass I)

/-- A positive combined share cannot be carried by an empty class family. -/
theorem nonempty_of_positiveCombinedMassShare {I : Finset (Fin r)}
    (hI : d.HasPositiveCombinedMassShare I) : I.Nonempty := by
  obtain ⟨c, hc, hmass⟩ := hI
  by_contra hne
  have hI : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  obtain ⟨x, hx⟩ := hmass.exists
  rw [hI, Finset.sum_empty] at hx
  have hpos : 0 < c * d.activeMass x :=
    mul_pos hc (lt_of_lt_of_le (by norm_num) (d.activeMass_ge_two x))
  linarith

/-- one scale-dependent eligible class carries
a fixed positive share divided by the total number of classes.
-/
theorem exists_adaptive_pivot {I : Finset (Fin r)}
    (hI : d.HasPositiveCombinedMassShare I) :
    ∃ c : ℝ, 0 < c ∧ ∃ pivot : ℝ → Fin r,
      (∀ x, pivot x ∈ I) ∧
      (∀ᶠ x : ℝ in atTop, (c / r) * d.activeMass x ≤ d.classMass (pivot x) x) := by
  have hne := d.nonempty_of_positiveCombinedMassShare hI
  obtain ⟨c, hc, hmass⟩ := hI
  refine ⟨c, hc, ?_⟩
  exact LambertDigits.MultiValue.Model.exists_eventually_large_mass_pivot I hne
    (fun x b => d.classMass b x) d.activeMass c atTop
    (Eventually.of_forall (fun x b _ => d.classMass_nonneg b x)) hmass

/-- the one-class datum automatically satisfies (P).
The offset two in A(x) is explicitly retained.
-/
theorem singleton_hasPositiveMassShare {c : ℕ}
    (d : MultiValueData (fun _ : Fin 1 => c)) : d.HasPositiveMassShare 0 := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [d.activeMass_tendsto_atTop.eventually_ge_atTop 4] with x hx
  have hsum := d.activeMass_eq_two_add_sum x
  simp only [Fin.sum_univ_one] at hsum
  linarith

end LambertDigits.MultiValue.Model.MultiValueData
