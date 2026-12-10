import LambertDigits.Probability.VoidDV
import LambertDigits.Probability.VoidFreeze
import LambertDigits.Probability.EntropyVoid

/-! # Proposition, finite formulation F5, and interface S-V

Normalization uses the exact common cell count J. Measure-change costs
are KL(Q‖P); geometry, budget and conditional square sum come exclusively
from the original law. Both freezing mechanisms are paid for.
-/
noncomputable section
open scoped BigOperators Classical
open Finset Real
namespace LambertDigits.Probability
namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- The void event in the common space of initial value, cell and path. -/
def emptyEvent (_F : ReadField S J k) : Finset (S × Fin J × path J k) :=
  univ.filter (fun u => N u.2.2 u.2.1 = 0)

/-- The mass of the void event under Q. -/
def emptyQ (B : ℝ) : ℝ :=
  expectation (F.sharedQ B) (fun u => if N u.2.2 u.2.1 = 0 then 1 else 0)

theorem empty_event_sum (p : S × Fin J × path J k → ℝ) :
    (∑ u ∈ F.emptyEvent, p u) =
      expectation p (fun u => if N u.2.2 u.2.1 = 0 then 1 else 0) := by
  simp only [emptyEvent, sum_filter, expectation, mul_ite, mul_one, mul_zero]

theorem shared_p_empty :
    expectation F.sharedP (fun u => if N u.2.2 u.2.1 = 0 then 1 else 0) = F.empty := by
  rw [F.expectation_shared_p]
  rfl

/-- After averaging, the second freezing mechanism costs at most 8 B S₂ / J. -/
theorem high_rate_cost_shared {B : ℝ} (hB : 1 ≤ B) :
    expectation (F.sharedQ B) (fun u => ∑ i, F.highRate u.1 u.2.1 i u.2.2) ≤
      8 * B * F.S2 / J := by
  calc
    expectation (F.sharedQ B) (fun u => ∑ i, F.highRate u.1 u.2.1 i u.2.2) =
        (∑ s, F.π s * ∑ a, ∑ i,
          expectation (F.P s) (fun x => F.L B s a k x * F.highRate s a i x)) / J := by
      rw [F.expectation_shared_q]
      simp only [mul_sum, expectation_sum]
    _ ≤ (∑ s, F.π s * (8 * B * F.s2At s)) / J :=
      div_le_div_of_nonneg_right
        (sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (F.high_rate_cost_at hB s)
          (F.π_nonneg s))) (Nat.cast_nonneg J)
    _ = 8 * B * F.S2 / J := by
      unfold S2
      rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intro s _
      ring

/-- The joint Q void event loses only the two established freezing errors. -/
theorem void_q_mass_lower_bound (hJ : 0 < J) {B : ℝ} (hB : 1 < B) :
    1 - kl (F.sharedQ B) F.sharedP / log B - 8 * B * F.S2 / J ≤ F.emptyQ B := by
  have hw : ∀ u : S × Fin J × path J k,
      F.sharedQ B u ≤ F.sharedQ B u *
        ((if N u.2.2 u.2.1 = 0 then (1 : ℝ) else 0) +
          log (F.L B u.1 u.2.1 k u.2.2) / log B +
          ∑ i, F.highRate u.1 u.2.1 i u.2.2) := by
    rintro ⟨s, a, x⟩
    by_cases hz : F.L B s a k x = 0
    · simp [sharedQ, hz]
    · have hL : 0 < F.L B s a k x := lt_of_le_of_ne (F.L_nonneg B s a k x) (Ne.symm hz)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (F.void_freeze_pointwise hB s a x hL)
          (F.shared_q_nonneg B (s, a, x))
  have h := sum_le_sum (s := univ) (fun u _ => hw u)
  rw [F.shared_q_sum B hJ] at h
  change 1 ≤ expectation (F.sharedQ B) (fun u =>
    ((if N u.2.2 u.2.1 = 0 then (1 : ℝ) else 0) +
      log (F.L B u.1 u.2.1 k u.2.2) / log B) +
      ∑ i, F.highRate u.1 u.2.1 i u.2.2) at h
  rw [expectation_add, expectation_add, expectation_div_const, ← F.kl_eq_expectation_q_log] at h
  have hhigh := F.high_rate_cost_shared hB.le
  change 1 ≤ F.emptyQ B + kl (F.sharedQ B) F.sharedP / log B + _ at h
  linarith

/-- F5 with any explicit majorant of the actual conditional square sum.
This is the common final assembly for the paper and S-V formulations. -/
theorem void_finite {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J)
    {B S2Bound : ℝ} (hB : 4 < B) (hS2 : F.S2 ≤ S2Bound)
    (hα : 1 / 2 ≤ F.alphaV I c B S2Bound) :
    exp (-(F.kappaV I c B S2Bound + binaryEntropy (F.alphaV I c B S2Bound)) /
      F.alphaV I c B S2Bound) ≤ F.empty := by
  have hB1 : 1 ≤ B := by linarith
  have hlogB : 0 < log B := log_pos (by linarith)
  have hcost := F.kl_shared_q_p_le hB1
  have hresponse := F.void_rateResponse_div_le G hB1
  have hquad : 4 * B * F.S2 / J ≤ 4 * B * S2Bound / J :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS2 (by linarith)) (Nat.cast_nonneg J)
  have hκ : kl (F.sharedQ B) F.sharedP ≤ F.kappaV I c B S2Bound := by
    unfold kappaV
    linarith
  have hmass := F.void_q_mass_lower_bound hJ (show 1 < B by linarith)
  have hκdiv := div_le_div_of_nonneg_right hκ hlogB.le
  have hquad8 : 8 * B * F.S2 / J ≤ 8 * B * S2Bound / J :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS2 (by linarith)) (Nat.cast_nonneg J)
  have hmass' : F.alphaV I c B S2Bound ≤ F.emptyQ B := by
    unfold alphaV
    linarith
  have hBmass : F.alphaV I c B S2Bound ≤ ∑ u ∈ F.emptyEvent, F.sharedQ B u := by
    rw [F.empty_event_sum]
    exact hmass'
  have h := void_lower_of_kl (F.shared_q_nonneg B) F.shared_p_nonneg
    (F.shared_q_sum B hJ) (F.shared_p_sum hJ) (F.shared_q_ll_p B)
    F.emptyEvent hκ hα hBmass
  rw [F.empty_event_sum, F.shared_p_empty] at h
  exact h

/-- Proposition, the explicit finite paper formulation F5 with S₂ itself.
-/
theorem proposition311_finite {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J) {B : ℝ} (hB : 4 < B)
    (hα : 1 / 2 ≤ F.alphaV I c B F.S2) :
    exp (-(F.kappaV I c B F.S2 + binaryEntropy (F.alphaV I c B F.S2)) /
      F.alphaV I c B F.S2) ≤ F.empty :=
  F.void_finite G hJ hB le_rfl hα

/-- Interface S-V exactly with S₂* from Lemma.
-/
theorem interface_sv {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (hJ : 0 < J) {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ exp (-6)) (hq : F.smallReference η)
    {B : ℝ} (hB : 4 < B)
    (hα : 1 / 2 ≤ F.alphaV I c B (F.s2Star I mStar η)) :
    exp (-(F.kappaV I c B (F.s2Star I mStar η) +
      binaryEntropy (F.alphaV I c B (F.s2Star I mStar η))) /
      F.alphaV I c B (F.s2Star I mStar η)) ≤ F.empty :=
  F.void_finite G hJ hB (F.antipinning G hη hηsmall hq) hα

#print axioms void_finite
#print axioms proposition311_finite
#print axioms interface_sv

end ReadField
end LambertDigits.Probability
