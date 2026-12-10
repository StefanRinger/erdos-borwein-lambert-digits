import LambertDigits.Probability.Thinning

/-! Proposition / F3 and the finite collision lower value F4 / S-K.
-/

noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability
namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- With a positive cell count, the actual initial law forces L≥0. -/
theorem target_bound_nonneg (F : ReadField S J k) (hJ : 0 < J) (lam : S → Fin J → ℝ) {L : ℝ}
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L) : 0 ≤ L := by
  have hpos : 0 < ∑ s, F.π s := by rw [F.π_sum]; norm_num
  have hs : ∃ s, 0 < F.π s := by
    by_contra! h
    have hsum : (∑ s, F.π s) ≤ 0 := Finset.sum_nonpos fun s _ => h s
    linarith
  obtain ⟨s, _⟩ := hs
  exact (hlam0 s ⟨0, hJ⟩).trans (hlamL s ⟨0, hJ⟩)

/-- Proposition with a fully established F2 input.
-/
theorem stopped_cell_inequality {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) {A L : ℝ} (hA0 : 0 < A)
    (lam : S → Fin J → ℝ) (hlam0 : ∀ s a, 0 ≤ lam s a)
    (hlamL : ∀ s a, lam s a ≤ L) (hA : L + 1 < A) :
    F.stopError A L lam ≤ F.restA I c A F.S2 lam :=
  F.stopped_cell_inequality_lower_f2 I c A L lam hlam0 hlamL hA
    (F.thinning G hA0 lam)

/-- F4, still with the actual conditional square sum S₂. -/
theorem collision_lower_value {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J) {A L : ℝ}
    (lam : S → Fin J → ℝ) (hlam0 : ∀ s a, 0 ≤ lam s a)
    (hlamL : ∀ s a, lam s a ≤ L) (hA : L + 1 < A) :
    2 * F.Flambda lam - F.Qlambda lam - F.S2 - 2 * F.DV I c A ≤ F.P2 := by
  have hL := F.target_bound_nonneg hJ lam hlam0 hlamL
  exact F.collision_lower_value_lower_f2 I c A L lam hlam0 hlamL hA
    (F.thinning G (by linarith) lam)

/-- Nonnegativity of the finite remainder, without an upper pair bound. -/
theorem restA_nonneg {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J) {A L : ℝ}
    (lam : S → Fin J → ℝ) (hlam0 : ∀ s a, 0 ≤ lam s a)
    (hlamL : ∀ s a, lam s a ≤ L) (hA : L + 1 < A) :
    0 ≤ F.restA I c A F.S2 lam := by
  have h := F.collision_lower_value G hJ lam hlam0 hlamL hA
  unfold restA
  linarith

/-- Interface S-K in the required form with S₂*. -/
theorem interface_sk {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J) {eta : ℝ}
    (heta : 0 < eta) (hsmall : eta ≤ Real.exp (-6)) (hq : F.smallReference eta)
    {A L : ℝ} (lam : S → Fin J → ℝ)
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L) (hA : L + 1 < A) :
    2 * F.Flambda lam - F.Qlambda lam - F.s2Star I mStar eta -
      2 * ((c : ℝ) * F.Kbar + 2 * Real.sqrt ((c : ℝ) * A * I * F.Kbar)) ≤ F.P2 := by
  have h := F.collision_lower_value G hJ lam hlam0 hlamL hA
  have hs := F.antipinning G heta hsmall hq
  unfold DV at h
  linarith

#print axioms stopped_cell_inequality
#print axioms collision_lower_value
#print axioms interface_sk

end ReadField
end LambertDigits.Probability
