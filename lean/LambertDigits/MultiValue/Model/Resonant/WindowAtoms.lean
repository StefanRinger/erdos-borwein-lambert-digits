import LambertDigits.MultiValue.Model.Resonant.WeightedLaw
import LambertDigits.MultiValue.Model.Mass
import LambertDigits.Normality.Divergence.ZeroWindowMass

/-! # Anti-concentration in the actual weighted resonant prime window

a class of largest actual reciprocal mass supplies the
pivot on every scale. The full finite weighted law is used throughout;
no density hypothesis is imposed on any one class.
-/

noncomputable section
open Filter Finset Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Normality.Divergence LambertDigits.Digits.Foundation.Resonant
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.MultiValue.Model.Resonant.Data
variable {c R : ℕ} (d : Data c R)

/-- disjoint active classes partition the reciprocal
mass of any finite subset of the full active prime set.
-/
theorem sum_class_prime_mass (P : Finset ℕ) (hP : ∀ p ∈ P, p ∈ d.P₀) :
    (∑ b : Fin d.rank, ∑ p ∈ P.filter (fun p => p ∈ d.source.P b), (p : ℝ)⁻¹) =
      ∑ p ∈ P, (p : ℝ)⁻¹ := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have hh := d.source.active_indicator_eq_sum p
  rw [Set.indicator_of_mem (hP p hp)] at hh
  simpa only [Set.indicator_apply] using hh.symm

/-- the exact largest-class argument gives a uniform
atom bound with the fixed square-root class-count constant.
-/
theorem weightedAtom_le {P : Finset ℕ} {w z : ℕ}
    (hw : 8 ≤ w) (hPwindow : P ⊆ middleWindow w z)
    (hP : ∀ p ∈ P, p ∈ d.P₀) {A : ℝ} (hA : 4 * (d.rank : ℝ) ≤ A)
    (hmean : A / 2 ≤ ∑ p ∈ P, (p : ℝ)⁻¹) (k : ℕ) :
    d.weightedAtom P k ≤ (2 * sqrt (d.rank : ℝ)) / sqrt A := by
  let mass : Fin d.rank → ℝ := fun b => ∑ p ∈ P.filter (fun p => p ∈ d.source.P b), (p : ℝ)⁻¹
  have hne : (univ : Finset (Fin d.rank)).Nonempty :=
    ⟨⟨0, d.source.rank_pos⟩, mem_univ _⟩
  let b := massPivot univ hne mass
  let Q : Finset ℕ := P.filter (fun p => p ∈ d.source.P b)
  have hQsub : Q ⊆ P := filter_subset _ _
  have hrank : (0 : ℝ) < d.rank := Nat.cast_pos.mpr d.source.rank_pos
  have hA0 : 0 ≤ A := by nlinarith
  have hAm : 4 ≤ A / d.rank := (le_div_iff₀ hrank).mpr hA
  have hmass : (A / d.rank) / 2 ≤ ∑ p ∈ Q, (p : ℝ)⁻¹ := by
    have hh := lower_div_card_le_pivot univ hne mass
      (show A / 2 ≤ ∑ b : Fin d.rank, mass b from by
        simpa only [mass, d.sum_class_prime_mass P hP] using hmean)
    simp only [card_univ, Fintype.card_fin] at hh
    convert hh using 1 <;> ring
  have hPQ : Disjoint Q (P \ Q) := disjoint_left.mpr (fun x hx hpx => (mem_sdiff.mp hpx).2 hx)
  have hUnion : Q ∪ (P \ Q) = P := union_sdiff_of_subset hQsub
  have hh := weighted_prime_atom_le_two_div_sqrt hPQ hw (hQsub.trans hPwindow)
    (fun p hp => (d.source.P₀_prime p (hP p (mem_sdiff.mp hp).1)).one_lt.le)
    hAm hmass d.primeWeight (d.weight_pos b)
    (fun p hp => d.primeWeight_eq (mem_filter.mp hp).2) k
  have hh' : d.weightedAtom P k ≤ 2 / sqrt (A / d.rank) := by
    simpa only [hUnion, weightedAtom, primeSum] using hh
  refine hh'.trans_eq ?_
  rw [sqrt_div hA0, div_div_eq_mul_div]

/-- the genuine weighted prime law has vanishing
atoms uniformly at every sufficiently large resonant output scale.
-/
theorem zeroWindow_atoms_eventually {u : ℝ} (hu : 1 ≤ u) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      d.weightedAtom (zeroActiveWindow d.P₀ u N) k ≤
        (2 * sqrt (d.rank : ℝ)) / sqrt (activeMass d.P₀ (N : ℝ)) := by
  filter_upwards [eventually_zeroActiveWindow_half d.source.active_divergence hu,
    (zeroSmallCutoff_tendsto d.source.active_divergence).eventually_ge_atTop 8,
    ((activeMass_tendsto_atTop d.source.active_divergence).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (4 * (d.rank : ℝ))]
    with N hm hw hA
  intro k
  apply d.weightedAtom_le hw (zeroActiveWindow_subset_middle d.P₀ u N) _ hA hm.2 k
  intro p hp
  unfold zeroActiveWindow at hp
  exact (mem_filter.mp hp).2.1

end LambertDigits.MultiValue.Model.Resonant.Data
