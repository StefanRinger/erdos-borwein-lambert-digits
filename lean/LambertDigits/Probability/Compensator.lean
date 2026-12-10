import LambertDigits.Probability.Collision
import LambertDigits.Probability.VoidChangeOfMeasure

/-!
# The finite compensator adapter (F4)

The stopped quadratic cell inequality gives the error in truncated L¹
distance. The random stopping set is averaged under the original joint
cell law.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability

/-- Finite variance positivity, in a form suited to the compensator. -/
theorem expectation_square_le {α : Type*} [Fintype α]
    (p : Law α) (f : α → ℝ) :
    (expectation p.mass f) ^ 2 ≤ expectation p.mass (fun x => (f x) ^ 2) := by
  let m := expectation p.mass f
  have hv := expectation_nonneg p.nonneg (fun x => sq_nonneg (f x - m))
  have he : (fun x => (f x - m) ^ 2) =
      (fun x => (f x) ^ 2 - (2 * m) * f x + m ^ 2) := by
    funext x
    ring
  rw [he, expectation_add, expectation_sub, expectation_const_mul,
    expectation_constant p] at hv
  dsimp only [m] at hv
  nlinarith

/-- The average is bounded by the square root of a quadratic budget. -/
theorem expectation_le_sqrt_budget {α : Type*} [Fintype α]
    (p : Law α) (f : α → ℝ) {R : ℝ}
    (hR : expectation p.mass (fun x => (f x) ^ 2) ≤ R) :
    expectation p.mass f ≤ Real.sqrt R :=
  Real.le_sqrt_of_sq_le ((expectation_square_le p f).trans hR)

/-- A universal finite stopping-cost adapter: the first summand pays
for the stopping probability, the second for the unstopped error. -/
theorem truncated_error_le_stopping_cost {α : Type*} [Fintype α]
    (p : Law α) (stopp : α → Prop) [DecidablePred stopp] (g : α → ℝ) {d R : ℝ}
    (hd : 0 < d)
    (hR : expectation p.mass (fun x => if stopp x then d ^ 2 else (g x) ^ 2) ≤ R) :
    expectation p.mass (fun x => min 1 |g x|) ≤ R / d ^ 2 + Real.sqrt R := by
  let b : α → ℝ := fun x => if stopp x then 1 else 0
  let f : α → ℝ := fun x => if stopp x then 0 else |g x|
  have hb : d ^ 2 * expectation p.mass b ≤ R := by
    have h := expectation_mono p.nonneg (fun x => show
        d ^ 2 * b x ≤ (if stopp x then d ^ 2 else (g x) ^ 2) from by
      dsimp only [b]
      split_ifs <;> simp [sq_nonneg])
    rw [expectation_const_mul] at h
    exact h.trans hR
  have hf : expectation p.mass (fun x => (f x) ^ 2) ≤ R := by
    apply (expectation_mono p.nonneg (fun x => show
      (f x) ^ 2 ≤ (if stopp x then d ^ 2 else (g x) ^ 2) from by
        dsimp only [f]
        split_ifs <;> simp [sq_nonneg, sq_abs])).trans hR
  have hpt : expectation p.mass (fun x => min 1 |g x|) ≤
      expectation p.mass b + expectation p.mass f := by
    rw [← expectation_add]
    apply expectation_mono p.nonneg
    intro x
    dsimp only [b, f]
    by_cases hx : stopp x
    · simpa [hx] using (min_le_left (1 : ℝ) |g x|)
    · simpa [hx] using (min_le_right (1 : ℝ) |g x|)
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
  have hb' : expectation p.mass b ≤ R / d ^ 2 := by
    apply (le_div_iff₀ hd2).mpr
    simpa only [mul_comm] using hb
  exact hpt.trans (add_le_add hb' (expectation_le_sqrt_budget p f hf))

namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- F4 with arbitrary stopping distance and explicit constants. -/
theorem compensator_lower_stop_error {A L R : ℝ} (lam : S → Fin J → ℝ)
    (hJ : 0 < J) (hA : L + 1 < A) (hR : F.stopError A L lam ≤ R) :
    F.compensatorError lam ≤ R / ((J : ℝ) * (A - 1 - L) ^ 2) +
      Real.sqrt (R / (J : ℝ)) := by
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hcost : expectation F.sharedP
      (fun u : S × Fin J × path J k =>
        if u.2.1 ∈ F.stopCells A u.1 u.2.2 then (A - 1 - L) ^ 2
          else (F.Lambda u.1 u.2.2 u.2.1 - lam u.1 u.2.1) ^ 2) ≤ R / J := by
    rw [F.expectation_shared_p, ← F.stop_error_eq]
    exact div_le_div_of_nonneg_right hR hJr.le
  have h := truncated_error_le_stopping_cost (F.sharedPLaw hJ)
    (fun u => u.2.1 ∈ F.stopCells A u.1 u.2.2)
    (fun u => F.Lambda u.1 u.2.2 u.2.1 - lam u.1 u.2.1)
    (by linarith : 0 < A - 1 - L) hcost
  change expectation F.sharedP _ ≤ _ at h
  rw [F.expectation_shared_p] at h
  simpa only [compensatorError, div_div] using h

/-- The canonical choice `A = L + 2` gives stopping distance one. -/
theorem compensator_lower_stop_error_one {L R : ℝ} (lam : S → Fin J → ℝ)
    (hJ : 0 < J) (hR : F.stopError (L + 2) L lam ≤ R) :
    F.compensatorError lam ≤ R / (J : ℝ) + Real.sqrt (R / (J : ℝ)) := by
  have h := F.compensator_lower_stop_error lam hJ (by linarith : L + 1 < L + 2) hR
  have he : L + 2 - 1 - L = (1 : ℝ) := by ring
  simpa only [he, one_pow, mul_one] using h

/-- F4 from the complete F2/F3 proof, with the actual conditional square sum. -/
theorem compensator_finite {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J) {A L : ℝ}
    (lam : S → Fin J → ℝ) (hlam0 : ∀ s a, 0 ≤ lam s a)
    (hlamL : ∀ s a, lam s a ≤ L) (hA : L + 1 < A) :
    F.compensatorError lam ≤
      F.restA I c A F.S2 lam / ((J : ℝ) * (A - 1 - L) ^ 2) +
      Real.sqrt (F.restA I c A F.S2 lam / (J : ℝ)) := by
  have hL := F.target_bound_nonneg hJ lam hlam0 hlamL
  exact F.compensator_lower_stop_error lam hJ hA
    (F.stopped_cell_inequality G (by linarith) lam hlam0 hlamL hA)

/-- Any explicit upper bound for S₂ can be inserted in the canonical rest. -/
theorem compensator_finite_one {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J) {L S2Bound : ℝ}
    (lam : S → Fin J → ℝ) (hlam0 : ∀ s a, 0 ≤ lam s a)
    (hlamL : ∀ s a, lam s a ≤ L) (hS2 : F.S2 ≤ S2Bound) :
    F.compensatorError lam ≤
      F.restA I c (L + 2) S2Bound lam / (J : ℝ) +
      Real.sqrt (F.restA I c (L + 2) S2Bound lam / (J : ℝ)) := by
  have hL := F.target_bound_nonneg hJ lam hlam0 hlamL
  apply F.compensator_lower_stop_error_one lam hJ
  have h := F.stopped_cell_inequality G (by linarith : 0 < L + 2)
    lam hlam0 hlamL (by linarith : L + 1 < L + 2)
  unfold restA at h ⊢
  linarith

/-- F4 in the common interface, after antipinning supplies S₂*. -/
theorem compensator_interface {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J) {eta L : ℝ}
    (heta : 0 < eta) (hsmall : eta ≤ Real.exp (-6)) (hq : F.smallReference eta)
    (lam : S → Fin J → ℝ) (hlam0 : ∀ s a, 0 ≤ lam s a)
    (hlamL : ∀ s a, lam s a ≤ L) :
    F.compensatorError lam ≤
      F.restA I c (L + 2) (F.s2Star I mStar eta) lam / (J : ℝ) +
      Real.sqrt (F.restA I c (L + 2) (F.s2Star I mStar eta) lam / (J : ℝ)) :=
  F.compensator_finite_one G hJ lam hlam0 hlamL (F.antipinning G heta hsmall hq)

#print axioms compensator_finite
#print axioms compensator_interface

end ReadField
end LambertDigits.Probability
