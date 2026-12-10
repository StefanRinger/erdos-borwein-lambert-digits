import LambertDigits.Resonance.CoverageGrid
import LambertDigits.MultiValue.Model.Exponential.PoissonVectorOccupancy
import LambertDigits.MultiValue.Model.Exponential.RealCoverageExpectation

/-! # Occupancy on a fixed residue class of rough sites -/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Resonance.Lattice.Grid
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Resonance.Geometry.Converse

variable (P : Grid) {rank : ℕ}

/-- A common positive lower bound on one-site probabilities before applying the mask. -/
def Hits (μ : Fin rank → ℝ) (q : ℕ → (Fin rank → ℕ) → Option ℤ)
    (reserve : ℤ → Set (Option ℤ)) (c : ℝ) : Prop :=
  ∀ u : ℤ, ∀ j : ℕ, P.b u ≤ P.M - (j : ℝ) * P.r →
    P.M - (j : ℝ) * P.r < P.b u + P.H →
    (∀ i ∈ range P.blocks, c * P.L₀ / P.H ≤ weightedEventMass (poissonProductWeight μ)
      {z | q j z ∈ modelBottom (P.b u) P.k P.t P.L₀ i}) ∧
    c ≤ weightedEventMass (poissonProductWeight μ) {z | q j z ∈ reserve u}

def modelCount {J : ℕ} (u : ℤ) (M : Finset ↥(Ioc 0 J))
    (q : ℕ → (Fin rank → ℕ) → Option ℤ) (reserve : ℤ → Set (Option ℤ))
    (x : ↥(Ioc 0 J) × Fin rank → ℕ) : ℕ :=
  cardActivePivotCount M (fun j => q j (fun i => x (j, i))) (range P.blocks)
    (modelBottom (P.b u) P.k P.t P.L₀) (reserve u) P.threshold

theorem modelCount_le {J : ℕ} (u : ℤ) (M : Finset ↥(Ioc 0 J))
    (q : ℕ → (Fin rank → ℕ) → Option ℤ) (reserve : ℤ → Set (Option ℤ))
    (x : ↥(Ioc 0 J) × Fin rank → ℕ) : P.modelCount u M q reserve x ≤ P.blocks :=
  (cardActivePivotCount_le _ _ _ _ _ _).trans_eq (card_range P.blocks)

theorem hits_sum {J D s d : ℕ} {u : ℤ} (f : ↥(Ioc 0 J) → ℝ) {a : ℝ}
    (ht : 0 < P.t) (ha : 0 ≤ a)
    (hf : ∀ j ∈ P.sites J D s d u, P.t * a ≤ f j) :
    ((P.base J D s d u).card : ℝ) * a ≤ ∑ j ∈ P.sites J D s d u, f j := by
  have hc : ((P.base J D s d u).card : ℝ) ≤ P.t * ((P.sites J D s d u).card : ℝ) := by
    exact_mod_cast P.sites_card ht J D s d u
  apply (mul_le_mul_of_nonneg_right hc ha).trans
  apply le_trans _ (sum_le_sum hf)
  rw [sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Nonmembers may depend on all coordinates. Only their one-site exclusion masses enter. -/
theorem occupancy {Ω : Type*} {J D s d : ℕ} {u : ℤ} (h : P.Valid)
    {μ : Fin rank → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (hs : HasSum p 1)
    (Z : Ω → ↥(Ioc 0 J) × Fin rank → ℕ)
    (hz : ∀ x, weightedPushforward p Z x =
      poissonProductWeight (fun jb : ↥(Ioc 0 J) × Fin rank => μ jb.2) x)
    (M : Ω → Finset ↥(Ioc 0 J)) (q : ℕ → (Fin rank → ℕ) → Option ℤ)
    (reserve : ℤ → Set (Option ℤ)) {c pout : ℝ} (hc : 0 < c) (ho : 0 ≤ pout)
    (hh : P.Hits μ q reserve (P.t * c))
    (hr : 4 * P.threshold ≤ ((P.base J D s d u).card : ℝ) * c)
    (hout : ∀ j ∈ P.sites J D s d u, weightedEventMass p {w | j ∉ M w} ≤ pout) :
    let n : ℝ := (P.base J D s d u).card
    let I : ℝ := P.blocks
    I * (1 - Real.exp (-(n * P.L₀ * c / P.H)) - 4 / (n * c)) -
      (1 + I / P.threshold) * n * pout ≤
    ∑' w, p w * (P.modelCount u (M w) q reserve (Z w) : ℝ) := by
  let S := P.sites J D s d u
  let n : ℝ := (P.base J D s d u).card
  let I : ℝ := P.blocks
  let R := poissonProductWeight (fun jb : ↥(Ioc 0 J) × Fin rank => μ jb.2)
  let Q := fun (x : ↥(Ioc 0 J) × Fin rank → ℕ) (j : ↥(Ioc 0 J)) =>
    q j (fun i => x (j, i))
  let F := modelBottom (P.b u) P.k P.t P.L₀
  have hτ := h.hτ
  have hI : 0 ≤ I := Nat.cast_nonneg _
  have hH : (0 : ℝ) < P.H := Nat.cast_pos.mpr h.hH
  have hn : 0 < n * c := (by positivity : 0 < 4 * P.threshold).trans_le hr
  have hhits (j : ↥(Ioc 0 J)) (hj : j ∈ S) :=
    let hw := (P.window_spec J u j).mp (mem_filter.mp (P.sites_subset J D s d u hj)).1
    hh u j hw.1 hw.2
  have hmiss (i : ℕ) (hi : i ∈ range P.blocks) :
      weightedEventMass R {x | ¬ ∃ j ∈ S, Q x j ∈ F i} ≤
        Real.exp (-(n * P.L₀ * c / P.H)) := by
    let E := fun j : ↥(Ioc 0 J) => {z | q j z ∈ F i}
    have he := poisson_vector_noHit_on_sites hμ S E
    have heq : {x | ¬ ∃ j ∈ S, Q x j ∈ F i} =
        {x | ∀ j ∈ S, (fun b => x (j, b)) ∉ E j} := by
      ext x
      simp only [Set.mem_ofPred_eq, not_exists, not_and, Q, E]
    rw [heq]
    refine he.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    rw [show n * P.L₀ * c / P.H = n * (c * P.L₀ / P.H) by ring]
    exact P.hits_sum (D := D) (s := s) (d := d) (u := u) _ h.ht (by positivity)
      (fun j hj => by
        rw [show (P.t : ℝ) * (c * P.L₀ / P.H) = P.t * c * P.L₀ / P.H by ring]
        exact (hhits j hj).1 i hi)
  have hfail : weightedEventMass R
      {x | ((cardReserveSites S (Q x) (reserve u)).card : ℝ) < 2 * P.threshold} ≤
        4 / (n * c) := by
    let E := fun j : ↥(Ioc 0 J) => {z | q j z ∈ reserve u}
    have hl : n * c ≤ ∑ j ∈ S, weightedEventMass (poissonProductWeight μ) (E j) :=
      P.hits_sum _ h.ht hc.le (fun j hj => (hhits j hj).2)
    exact (poisson_vector_reserve_failure hμ hτ S E (hr.trans hl)).trans
      (div_le_div_of_nonneg_left (by norm_num) hn hl)
  have hcost : (∑ j ∈ S, weightedEventMass p {w | j ∉ M w}) ≤ n * pout := by
    apply (sum_le_sum hout).trans
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (P.sites_subset J D s d u))) ho
  have hsum := sum_le_sum hmiss
  rw [sum_const, nsmul_eq_mul, card_range] at hsum
  have hcov := card_bottom_reserve_coverage_coupled hp hs R Z hz S M Q (range P.blocks)
    F (reserve u) hτ (fun _ _ _ _ hij => P.bottoms_disjoint h u hij)
  rw [card_range] at hcov
  have hres := mul_le_mul_of_nonneg_left hfail hI
  have hcost' := mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 1 + I / P.threshold)
  dsimp only [modelCount, n, I, Q, F, R, S] at *
  linarith only [hcov, hsum, hres, hcost']

end LambertDigits.Resonance.Lattice.Grid
