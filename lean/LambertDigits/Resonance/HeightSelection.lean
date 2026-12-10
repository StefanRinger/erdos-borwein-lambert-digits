import LambertDigits.Resonance.HeightTower
import LambertDigits.MultiValue.Model.Exponential.RealSelectedAtoms

/-! # Exact-height towers on the existing block and reserve selection -/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Resonance.Lattice
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Profiles.Adaptive

variable {κ D : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq D]
  {A : κ → Type*} [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]
  (S : RealCellSelection A) (owner : κ → D)

def inBand (c : κ) (a : A c) : Prop :=
  (S.base c : ℝ) - 2 * S.H ≤ S.size c a ∧ S.size c a < (S.base c : ℝ) + S.H

/-- Reuse the deterministic bound for later selections and unreleased
reserves, with a uniform envelope on the site-dependent excesses. -/
theorem bandTail {q R : ℝ} (hq : 1 < q) (hR : 0 ≤ R)
    (hgrid : ∀ c, (S.H : ℤ) ∣ S.base c)
    (hbase : ∀ c d, owner c = owner d → S.base c = S.base d → c = d)
    (N : ℕ) (i : Fin S.ordered.length) (hN : (S.rowReserve owner i).card ≤ N) :
    ∑ v ∈ towerHiddenCards A owner (S.opened i) (S.ordered.get i),
      q ^ S.sizeOf v * R ≤ S.hiddenBound q R N i :=
  S.hidden_value_le owner hgrid hbase hq hR (fun _ _ => R) (fun _ _ => le_rfl) i
    (fun _ => Equiv.refl _) N hN

/-- Selected cardinality is the exponent in the conditional word bound.
Only the cards in the three-width band need satisfy the local estimates. -/
theorem selectedProbability {B : ℕ} (hB : 0 < B) (n : ℕ)
    (F : CardResponse A) (outer γ : D → ℝ) (word : D → Fin (B ^ n))
    (p : ∀ c, A c → A c → ℝ) (hp : ∀ c u r, 0 ≤ p c u r)
    (htotal : 0 < ∑ σ : CellPermutations A, cellAssignmentProduct A p σ)
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hpair : ∀ c a b, inBand S c a → inBand S c b → ∀ i j,
      p c i a * p c j b ≤ Real.exp 7 * (p c j a * p c i b))
    {q R : ℝ} (hq : 1 < q) (hR : 0 ≤ R)
    (hgrid : ∀ c, (S.H : ℤ) ∣ S.base c)
    (hbase : ∀ c d, owner c = owner d → S.base c = S.base d → c = d)
    (N : ℕ) (hN : ∀ i, (S.rowReserve owner i).card ≤ N)
    (hγ : ∀ d, γ d ≠ 0)
    (hgap : ∀ i, q ^ S.sizeOf (S.ordered.get i) * R + S.hiddenBound q R N i <
      1 / |γ (owner (S.ordered.get i).1)| - (1 / (B : ℝ) ^ n) / |γ (owner (S.ordered.get i).1)|)
    (hval : ∀ c a, inBand S c a → ∀ u, 0 ≤ F c a u ∧ F c a u ≤ q ^ S.size c a * R)
    (count : ℝ) (hcount0 : 0 ≤ count)
    (hcount : ∀ i : Fin S.ordered.length, ∀ x : ℝ,
      ((univ.filter fun u => F (S.ordered.get i).1 (S.ordered.get i).2 u ∈
      Set.Icc x (x + ((1 / (B : ℝ) ^ n) / |γ (owner (S.ordered.get i).1)| +
        S.hiddenBound q R N i))).card : ℝ) ≤ count)
    (hthreshold : ∀ c, 0 < S.threshold c)
    (hbudget : ∀ c, Real.exp 7 * count / S.threshold c ≤ θ) :
    (∑ σ ∈ univ.filter (wordTarget A hB n owner F outer γ word), cellAssignmentProduct A p σ) /
      (∑ σ : CellPermutations A, cellAssignmentProduct A p σ) ≤ θ ^ S.ordered.length := by
  refine wordProbability A hB n owner F outer γ word
    (fun i : Fin S.ordered.length => (S.ordered.get i).1)
    (fun i => (S.ordered.get i).2) (fun i => S.opened i)
    S.current_not_opened (fun _ _ hij => S.opened_monotone hij.le)
    (fun i j hij => S.earlier_opened j i hij) p hp htotal θ hθ ?_
    (fun v => q ^ S.sizeOf v * R) (S.hiddenBound q R N) (fun _ => count)
    (fun _ => hγ _) hgap ?_ (fun i => bandTail S owner hq hR hgrid hbase N i (hN i))
    hcount ?_
  · intro i τ u _ v _ _ b hb _
    exact hpair _ _ _ (S.free_size_bounds i (S.current_not_opened i))
      (S.free_size_bounds i hb) u v
  · intro i v hv
    exact hval _ _ (S.free_size_bounds i hv)
  · intro i
    exact (div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hcount0)
      (hthreshold _) (S.free_count_ge_threshold i)).trans (hbudget _)

/-- Scale the profile interval before counting, so that the subtracted
reference and the exponential size of the card no longer enter its diameter. -/
theorem scaledProfileCount {α : Type*} [Fintype α] [DecidableEq α]
    {ψ : ℕ → ℤ} {N v : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (h : ProfileClass ψ N c Γ s) (hv : N ≤ v) (hs : 0 < s v)
    (arg : α → ℕ) (hinj : Function.Injective arg)
    (hw : ∀ i, v ≤ arg i ∧ (arg i : ℝ) ≤ v + c * Real.sqrt v)
    (F : α → ℝ) {scale ref W w : ℝ} (hsc : 0 < scale)
    (he : ∀ i, F i = scale * ((ψ (arg i) : ℝ) - ref))
    (hwid : w ≤ scale * W) (hW : 0 ≤ W) (x : ℝ) :
    ((univ.filter fun i => F i ∈ Set.Icc x (x + w)).card : ℝ) ≤
      1 + (W + 1) / (s v / Γ) := by
  let T := univ.filter fun i => F i ∈ Set.Icc x (x + w)
  rw [← card_image_of_injective T hinj]
  refine profileCard h hv hs _ hW ?_ ?_
  · intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    exact hw i
  · intro m hm n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    obtain ⟨hi1,hi2⟩ := (mem_filter.mp hi).2
    obtain ⟨hj1,hj2⟩ := (mem_filter.mp hj).2
    rw [he] at hi1 hi2 hj1 hj2
    rw [variation, abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ hsc <;> linarith

#print axioms selectedProbability
#print axioms scaledProfileCount
end LambertDigits.Resonance.Lattice
