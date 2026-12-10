import LambertDigits.Resonance.HeightGeometry

/-! # Poisson comparison and variation within the unrevealed band -/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Resonance.Lattice
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Profiles.Adaptive

variable {α : Type*} {P : Grid} {U : Strip α P} {μ v : ℝ}

namespace Strip

variable (h : U.Regular μ v)
include h

theorem weight_pair {a b : Height} (ha : U.Central a) (hb : U.Central b)
    (m : Fin 1 → ℝ) (hm : m 0 = μ) (i j : α) :
    fullCardWeight m (U.offset i) a * fullCardWeight m (U.offset j) b ≤
    Real.exp 7 * (fullCardWeight m (U.offset j) a * fullCardWeight m (U.offset i) b) := by
  have hp : 0 < μ := h.pos
  have ht : (1 : ℝ) ≤ P.t := by exact_mod_cast h.h.ht
  have hcnt : ∀ e, U.Central e → ∀ u, μ / 2 ≤ (U.count e u : ℝ) + 1 := by
    intro e he u
    rw [U.count_cast u e (valid h he u)]
    linarith [(central_bounds h he u).1]
  have hbal : U.count a j + U.count b i = U.count a i + U.count b j := by
    have hreal : (U.count a j : ℝ) + U.count b i = (U.count a i : ℝ) + U.count b j := by
      rw [U.count_cast _ _ (valid h ha _), U.count_cast _ _ (valid h hb _),
        U.count_cast _ _ (valid h ha _), U.count_cast _ _ (valid h hb _)]
      simp only [Int.cast_add]
      ring
    exact_mod_cast hreal
  have hrow : |(U.count a i : ℝ) - U.count a j| ≤ P.H + 2 * (P.L₀ : ℝ) := by
    have hi := U.size_eq i a (valid h ha i)
    have hj := U.size_eq j a (valid h ha j)
    simp only [arg, Nat.cast_add] at hi hj
    have haux : |(U.count a i : ℝ) + U.V i - ((U.count a j : ℝ) + U.V j)| ≤ P.H := by
      apply (le_mul_of_one_le_left (abs_nonneg _) ht).trans
      rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) P.t), ← abs_mul, abs_le]
      constructor <;> linarith [(U.inside i).1, (U.inside i).2, (U.inside j).1, (U.inside j).2]
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp haux).1, (abs_le.mp haux).2,
      (abs_le.mp (h.spread i)).1, (abs_le.mp (h.spread i)).2,
      (abs_le.mp (h.spread j)).1, (abs_le.mp (h.spread j)).2]
  have hcol : |(U.count b j : ℝ) - U.count a j| ≤ 3 * (P.H : ℝ) := by
    have hi := U.size_eq j a (valid h ha j)
    have hj := U.size_eq j b (valid h hb j)
    simp only [arg, Nat.cast_add] at hi hj
    apply (le_mul_of_one_le_left (abs_nonneg _) ht).trans
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) P.t), ← abs_mul, abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hpair := poisson_balanced_four_le_exp hp (half_pos hp) _ _ _ _ hbal
    (hcnt a ha j) (hcnt a ha i) (hcnt b hb j) (hcnt b hb i) hcol hrow
  have hwt : ∀ e, U.Central e → ∀ u, fullCardWeight m (U.offset u) e =
      poissonWeight μ (U.count e u) * fullCardFactor m e := by
    intro e he u
    rw [fullCardWeight, integerPoissonWeight_of_nonneg (valid h he u), hm]
    simp [count, cardCounts]
  have hmean : ∀ l, 0 ≤ m l := by
    intro l
    rw [Subsingleton.elim l (0 : Fin 1), hm]
    exact hp.le
  rw [hwt a ha, hwt b hb, hwt a ha, hwt b hb, mul_mul_mul_comm,
    mul_mul_mul_comm (poissonWeight μ (U.count a j)), ← mul_assoc (Real.exp 7)]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (fullCardFactor_nonneg hmean _)
    (fullCardFactor_nonneg hmean _))
  refine hpair.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (mul_nonneg (poissonWeight_pos hp _).le (poissonWeight_pos hp _).le))
  exact (div_le_iff₀ (half_pos hp)).mpr (by linarith [h.scale])

end Strip

/-- The same integer origin works for all retained cards of all cells. -/
structure Origin (P : Grid) (μ v : ℝ) (n N : ℕ) (c : ℝ) : Prop where
  start : N ≤ n
  left : (n : ℝ) ≤ μ + v - 3 * P.H
  right : μ + v + P.H ≤ (n : ℝ) + 5 * P.H
  width : 5 * (P.H : ℝ) ≤ c * Real.sqrt n

def envelope (P : Grid) (Γ slope : ℝ) : ℝ :=
  Γ * slope * (5 * P.H) + 1

variable {ψ : ℕ → ℤ} {n N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}

theorem Strip.excess (hr : U.Regular μ v) (ho : Origin P μ v n N c)
    (h : ProfileClass ψ N c Γ s) (hm : MonotoneOn ψ (Set.Ici N))
    {a : Height} (ha : U.Central a) (i : α) :
    ((ψ (U.arg a i) : ℝ) - ψ n) ∈ Set.Icc 0 (envelope P Γ (s n)) := by
  have hl : n ≤ U.arg a i := by exact_mod_cast ho.left.trans (range_arg hr ha i).1
  have hu := (range_arg hr ha i).2.trans ho.right
  have hm' : 0 ≤ (ψ (U.arg a i) : ℝ) - ψ n := by
    apply sub_nonneg.mpr
    exact_mod_cast hm ho.start (ho.start.trans hl) hl
  have hmul := mul_nonneg (show 0 ≤ Γ by linarith [h.gammaGeOne]) (h.slopeNonneg _ ho.start)
  refine ⟨hm', ?_⟩
  unfold envelope
  rcases hl.eq_or_lt with he|hlt
  · rw [← he, sub_self]
    exact add_nonneg (mul_nonneg hmul (by positivity)) zero_le_one
  have hs := (h.window n ho.start n _ le_rfl hlt
    (hu.trans (add_le_add_right ho.width _))).2
  rw [variation, abs_of_nonneg hm'] at hs
  exact hs.trans (add_le_add_left (mul_le_mul_of_nonneg_left (by linarith :
    (U.arg a i : ℝ) - n ≤ 5 * P.H) hmul) _)

end LambertDigits.Resonance.Lattice
