import LambertDigits.Resonance.HeightSelection

/-! # Card-dependent responses with a scale-dependent comparison ratio -/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Profiles.Adaptive

variable {κ D : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq D]
  {A : κ → Type*} [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]
  (S : RealCellSelection A) (owner : κ → D)

/-- The factor depends on the card and its possible destination. The
comparison of conditional weights only uses the underlying Poisson cards. -/
theorem probability {B : ℕ} (hB : 0 < B) (n : ℕ)
    (F : CardResponse A) (outer γ : D → ℝ) (word : D → Fin (B ^ n))
    (p : ∀ c, A c → A c → ℝ) (hp : ∀ c u r, 0 ≤ p c u r)
    (htotal : 0 < ∑ σ : CellPermutations A, cellAssignmentProduct A p σ)
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hpair : ∀ (i : Fin S.ordered.length) τ, fixedCardComparison (S.opened i (S.ordered.get i).1) τ
      (S.ordered.get i).2 (p (S.ordered.get i).1) (Real.exp (5 * S.L0)))
    {q R : ℝ} (hq : 1 < q) (hR : 0 ≤ R)
    (hgrid : ∀ c, (S.H : ℤ) ∣ S.base c)
    (hbase : ∀ c d, owner c = owner d → S.base c = S.base d → c = d)
    (N : ℕ) (hN : ∀ i, (S.rowReserve owner i).card ≤ N)
    (hγ : ∀ d, γ d ≠ 0)
    (hgap : ∀ i, q ^ S.sizeOf (S.ordered.get i) * R + S.hiddenBound q R N i <
      1 / |γ (owner (S.ordered.get i).1)| - (1 / (B : ℝ) ^ n) / |γ (owner (S.ordered.get i).1)|)
    (hval : ∀ c a, a ∈ S.members c → inBand S c a →
      ∀ u, 0 ≤ F c a u ∧ F c a u ≤ q ^ S.size c a * R)
    (count : κ → ℝ) (hcount0 : ∀ c, 0 ≤ count c)
    (hcount : ∀ c a, a ∈ S.members c → inBand S c a →
      ∀ i : Fin S.ordered.length, (S.ordered.get i) = ⟨c,a⟩ → ∀ x : ℝ,
      ((univ.filter fun u => F c a u ∈ Set.Icc x
        (x + ((1 / (B : ℝ) ^ n) / |γ (owner c)| + S.hiddenBound q R N i))).card : ℝ) ≤ count c)
    (hthreshold : ∀ c, 0 < S.threshold c)
    (hbudget : ∀ c, Real.exp (5 * S.L0) * count c / S.threshold c ≤ θ) :
    (∑ σ ∈ univ.filter (wordTarget A hB n owner F outer γ word), cellAssignmentProduct A p σ) /
      (∑ σ : CellPermutations A, cellAssignmentProduct A p σ) ≤ θ ^ S.ordered.length := by
  refine target_probability_le_of_potential_places A
    (fun i : Fin S.ordered.length => (S.ordered.get i).1)
    (fun i => (S.ordered.get i).2) (fun i => S.opened i)
    S.current_not_opened (fun _ _ hij => S.opened_monotone hij.le)
    (fun i j hij => S.earlier_opened j i hij) p hp htotal (Real.exp (5 * S.L0)) θ
    (Real.one_le_exp (mul_nonneg (by norm_num) S.L0_nonneg)) hθ hpair (wordTarget A hB n owner F outer γ word) ?_
  intro i τ
  rw [card_availableLabels]
  let v := S.ordered.get i
  have hc := possiblePlaces A hB n owner F outer γ word (S.opened i) v.1 v.2
    (S.current_not_opened i) τ (fun u => q ^ S.sizeOf u * R) _ (count v.1)
    (hγ _) (hgap i) (fun u hu => hval _ _ (S.free_mem i hu) (S.free_size_bounds i hu))
    (bandTail S owner hq hR hgrid hbase N i (hN i))
    (hcount _ _ (S.free_mem i (S.current_not_opened i))
      (S.free_size_bounds i (S.current_not_opened i)) i rfl)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc
    (Real.exp_pos _).le) (Nat.cast_nonneg _)).trans ?_
  exact (div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (hcount0 _))
    (hthreshold _) (S.free_count_ge_threshold i)).trans (hbudget _)

end LambertDigits.Resonance.Lattice.Linear
