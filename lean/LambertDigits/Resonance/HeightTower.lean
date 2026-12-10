import LambertDigits.Resonance.HeightExchange
import LambertDigits.Resonance.Geometry.Converse.IntervalTower
import LambertDigits.Resonance.Geometry.Converse.TowerSums

/-! # Word targets for card-dependent contributions -/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Resonance.Lattice
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Profiles.Adaptive

variable {κ D : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable (A : κ → Type*) [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]

/-- A card and its assigned position can both enter the residual value. -/
abbrev CardResponse := ∀ c, A c → A c → ℝ

def assignedValue (F : CardResponse A) (σ : CellPermutations A) (v : TowerCard A) : ℝ :=
  F v.1 v.2 (σ v.1 v.2)

def rowValue (owner : κ → D) (F : CardResponse A) (outer γ : D → ℝ)
    (σ : CellPermutations A) (d : D) : ℝ :=
  γ d * (outer d + ∑ v ∈ towerRowCards A owner d, assignedValue A F σ v)

def wordTarget {B : ℕ} (hB : 0 < B) (n : ℕ) (owner : κ → D)
    (F : CardResponse A) (outer γ : D → ℝ) (word : D → Fin (B ^ n))
    (σ : CellPermutations A) : Prop :=
  ∀ d, wordCodeFin hB n (rowValue A owner F outer γ σ d) = word d

theorem row_decomposition (owner : κ → D) (F : CardResponse A) (outer γ : D → ℝ)
    (opened : ∀ c, Finset (A c)) (v : TowerCard A) (hv : v.2 ∉ opened v.1)
    {σ τ : CellPermutations A} (h : SameOpened A opened σ τ) :
    rowValue A owner F outer γ σ (owner v.1) =
      γ (owner v.1) * ((outer (owner v.1) +
        ∑ u ∈ towerRowCards A owner (owner v.1) ∩ towerOpenedCards A opened,
          assignedValue A F τ u) + assignedValue A F σ v +
        ∑ u ∈ towerHiddenCards A owner opened v, assignedValue A F σ u) := by
  let R := towerRowCards A owner (owner v.1)
  let O := towerOpenedCards A opened
  have he : v ∈ R \ O := by simp [R, O, towerRowCards, towerOpenedCards, hv]
  have heq : ∑ u ∈ R ∩ O, assignedValue A F σ u =
      ∑ u ∈ R ∩ O, assignedValue A F τ u := by
    apply sum_congr rfl
    intro u hu
    unfold assignedValue
    rw [h u.1 u.2 (mem_filter.mp (mem_inter.mp hu).2).2]
  have hs := sum_inter_add_sum_sdiff R O (assignedValue A F σ)
  rw [heq, ← sum_erase_add _ _ he] at hs
  unfold rowValue towerHiddenCards
  rw [← hs]
  ring

/-- A word determines a short interval for the current card after all
opened contributions have been fixed. The hidden cards only need to be
bounded at steps where they are still hidden. -/
theorem possiblePlaces {B : ℕ} (hB : 0 < B) (n : ℕ) (owner : κ → D)
    (F : CardResponse A) (outer γ : D → ℝ) (word : D → Fin (B ^ n))
    (opened : ∀ c, Finset (A c)) (c : κ) (a : A c) (ha : a ∉ opened c)
    (τ : CellPermutations A) (cap : TowerCard A → ℝ) (tail count : ℝ)
    (hγ : γ (owner c) ≠ 0)
    (hgap : cap ⟨c,a⟩ + tail <
      1 / |γ (owner c)| - (1 / (B : ℝ) ^ n) / |γ (owner c)|)
    (hval : ∀ v : TowerCard A, v.2 ∉ opened v.1 → ∀ u,
      0 ≤ F v.1 v.2 u ∧ F v.1 v.2 u ≤ cap v)
    (htail : ∑ v ∈ towerHiddenCards A owner opened ⟨c,a⟩, cap v ≤ tail)
    (hcount : ∀ x : ℝ, ((univ.filter fun u => F c a u ∈
      Set.Icc x (x + ((1 / (B : ℝ) ^ n) / |γ (owner c)| + tail))).card : ℝ) ≤ count) :
    ((targetPotentialPlaces A opened c a (wordTarget A hB n owner F outer γ word) τ).card :
      ℝ) ≤ count := by
  let v : TowerCard A := ⟨c,a⟩
  let target := wordTarget A hB n owner F outer γ word
  let P := fun σ => SameOpened A opened σ τ ∧ target σ
  let base := outer (owner c) +
    ∑ u ∈ towerRowCards A owner (owner c) ∩ towerOpenedCards A opened, assignedValue A F τ u
  let rest := fun σ => ∑ u ∈ towerHiddenCards A owner opened v, assignedValue A F σ u
  have hide (u : TowerCard A) (hu : u ∈ towerHiddenCards A owner opened v) :
      u.2 ∉ opened u.1 := by
    have h := (mem_sdiff.mp (mem_erase.mp hu).2).2
    simpa [towerOpenedCards] using h
  obtain ⟨x, hx⟩ := scaled_word_tower_pivot_in_one_interval hB n (word (owner c)) hγ
    P (fun σ => assignedValue A F σ v) rest base (cap v) tail hgap
    (fun σ _ => hval v ha (σ c a))
    (by
      intro σ _
      refine ⟨sum_nonneg fun u hu => (hval u (hide u hu) _).1, ?_⟩
      exact (sum_le_sum (fun u hu => (hval u (hide u hu) _).2)).trans htail)
    (by
      intro σ hσ
      rw [← row_decomposition A owner F outer γ opened v ha hσ.1]
      exact hσ.2 (owner c))
  refine le_trans ?_ (hcount x)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro u hu
  obtain ⟨σ, hσ, ht, rfl⟩ := (mem_filter.mp hu).2
  exact mem_filter.mpr ⟨mem_univ _, hx σ ⟨hσ, ht⟩⟩

theorem wordProbability {B m : ℕ} (hB : 0 < B) (n : ℕ) (owner : κ → D)
    (F : CardResponse A) (outer γ : D → ℝ) (word : D → Fin (B ^ n))
    (cell : Fin m → κ) (a : ∀ i, A (cell i))
    (opened : Fin m → ∀ c, Finset (A c))
    (ha : ∀ i, a i ∉ opened i (cell i))
    (hmono : ∀ i j, j.val < i.val → ∀ c, opened j c ⊆ opened i c)
    (hexposed : ∀ i j, j.val < i.val → a j ∈ opened i (cell j))
    (p : ∀ c, A c → A c → ℝ) (hp : ∀ c u r, 0 ≤ p c u r)
    (htotal : 0 < ∑ σ : CellPermutations A, cellAssignmentProduct A p σ)
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hpair : ∀ i τ, fixedCardComparison (opened i (cell i)) τ (a i)
      (p (cell i)) (Real.exp 7))
    (cap : TowerCard A → ℝ) (tail count : Fin m → ℝ)
    (hγ : ∀ i, γ (owner (cell i)) ≠ 0)
    (hgap : ∀ i, cap ⟨cell i,a i⟩ + tail i <
      1 / |γ (owner (cell i))| - (1 / (B : ℝ) ^ n) / |γ (owner (cell i))|)
    (hval : ∀ i, ∀ v : TowerCard A, v.2 ∉ opened i v.1 → ∀ u,
      0 ≤ F v.1 v.2 u ∧ F v.1 v.2 u ≤ cap v)
    (htail : ∀ i, ∑ v ∈ towerHiddenCards A owner (opened i) ⟨cell i,a i⟩, cap v ≤ tail i)
    (hcount : ∀ i, ∀ x : ℝ, ((univ.filter fun u => F (cell i) (a i) u ∈
      Set.Icc x (x + ((1 / (B : ℝ) ^ n) / |γ (owner (cell i))| + tail i))).card : ℝ) ≤ count i)
    (hbudget : ∀ i, Real.exp 7 * count i /
      ((Fintype.card (A (cell i)) - (opened i (cell i)).card : ℕ) : ℝ) ≤ θ) :
    (∑ σ ∈ univ.filter (wordTarget A hB n owner F outer γ word), cellAssignmentProduct A p σ) /
      (∑ σ : CellPermutations A, cellAssignmentProduct A p σ) ≤ θ ^ m := by
  apply target_probability_le_of_potential_places A cell a opened ha hmono hexposed
    p hp htotal (Real.exp 7) θ (Real.one_le_exp (by norm_num)) hθ hpair
  intro i τ
  rw [card_availableLabels]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (possiblePlaces A hB n owner F outer γ word (opened i) (cell i) (a i)
    (ha i) τ cap (tail i) (count i) (hγ i) (hgap i) (hval i) (htail i) (hcount i))
    (Real.exp_pos _).le) (Nat.cast_nonneg _)).trans (hbudget i)

#print axioms wordProbability
end LambertDigits.Resonance.Lattice
