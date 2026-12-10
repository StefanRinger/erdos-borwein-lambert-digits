import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.Framework

/-!
# Marginalizing an unbounded raw protocol to its finite pivot counts

No finiteness or countability assumption is made on the raw protocol type.
The local probability masses are summed over its actual fibers, and a score
constant on each coarsened fiber is retained exactly. In the entropy adapter
only the coarsened observable alphabet, the code and the remainder are finite.
-/

namespace LambertDigits.Resonance.Geometry.Converse

open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical
noncomputable section

private theorem weightedEventMass_indicator_inter {X : Type*}
    (q : X → ℝ) (A B : Set X) :
    weightedEventMass (A.indicator q) B = weightedEventMass q (A ∩ B) := by
  unfold weightedEventMass
  apply tsum_congr
  intro x
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
    simp [Set.indicator, hA, hB]

/-- An exact sum over all raw records. The source may be the full Poisson
space and the raw record range need not admit any finite bound. -/
theorem joint_mass_eq_raw_fiber_sum {X A R E : Type*} {q : X → ℝ}
    (hs : Summable q) (code : X → A) (raw : X → R) (coarse : R → E)
    (c : A) (e : E) :
    weightedEventMass q {x | code x = c ∧ coarse (raw x) = e} =
      ∑' r, if coarse r = e then
        weightedEventMass q {x | code x = c ∧ raw x = r} else 0 := by
  let p := {x | code x = c}.indicator q
  have hp (r : R) : weightedPushforward p raw r =
      weightedEventMass q {x | code x = c ∧ raw x = r} := by
    unfold weightedPushforward p
    rw [weightedEventMass_indicator_inter]
    rfl
  calc
    _ = weightedEventMass p (raw ⁻¹' {r | coarse r = e}) := by
      rw [show p = {x | code x = c}.indicator q from rfl,
        weightedEventMass_indicator_inter]
      rfl
    _ = weightedEventMass (weightedPushforward p raw) {r | coarse r = e} :=
      (weightedEventMass_pushforward (hs.indicator {x | code x = c}) raw _).symm
    _ = _ := by
      simp only [weightedEventMass, Set.indicator_apply, Set.mem_ofPred_eq, hp]

/-- Exact marginalization preserves any raw-record atom estimate whose
score depends only on the coarsened record. No finite raw alphabet is used. -/
theorem joint_atom_coarsen {X A R E : Type*} {q : X → ℝ}
    (hs : Summable q) (code : X → A) (raw : X → R) (coarse : R → E)
    (score : E → ℝ)
    (hraw : ∀ c r,
      weightedEventMass q {x | code x = c ∧ raw x = r} ≤
        weightedEventMass q {x | raw x = r} * Real.exp (-score (coarse r))) :
    ∀ c e,
      weightedEventMass q {x | code x = c ∧ coarse (raw x) = e} ≤
        weightedEventMass q {x | coarse (raw x) = e} * Real.exp (-score e) := by
  intro c e
  let p := {x | code x = c}.indicator q
  have hp (r : R) : weightedPushforward p raw r =
      weightedEventMass q {x | code x = c ∧ raw x = r} := by
    unfold weightedPushforward p
    rw [weightedEventMass_indicator_inter]
    rfl
  have hleft : Summable (fun r => if coarse r = e then
      weightedEventMass q {x | code x = c ∧ raw x = r} else 0) := by
    have h := (hasSum_weightedPushforward (hs.indicator {x | code x = c}).hasSum
      raw).summable.indicator {r | coarse r = e}
    apply h.congr
    intro r
    change (if coarse r = e then weightedPushforward p raw r else 0) = _
    rw [hp]
  have hright : Summable (fun r => if coarse r = e then
      weightedEventMass q {x | raw x = r} else 0) := by
    have h := (hasSum_weightedPushforward hs.hasSum raw).summable.indicator
      {r | coarse r = e}
    apply h.congr
    intro r
    rfl
  have hmarg : weightedEventMass q {x | coarse (raw x) = e} =
      ∑' r, if coarse r = e then weightedEventMass q {x | raw x = r} else 0 := by
    have h := (weightedEventMass_pushforward hs raw {r | coarse r = e}).symm
    simpa only [weightedEventMass, Set.indicator_apply, Set.mem_ofPred_eq,
      Set.mem_preimage, weightedPushforward] using h
  rw [joint_mass_eq_raw_fiber_sum hs code raw coarse c e, hmarg, ← tsum_mul_right]
  apply Summable.tsum_le_tsum _ hleft (hright.mul_right _)
  intro r
  by_cases hr : coarse r = e
  · simpa only [hr, if_true] using hraw c r
  · simp only [if_neg hr, zero_mul, le_refl]

/-- The genuine arithmetic entropy bound can therefore consume an
unbounded raw protocol directly. Only its coarsened output is finite. -/
theorem actual_entropy_ge_raw_local_atoms
    {Ω X A W E R : Type*} [DecidableEq X]
    [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (S : Sample Ω) {q : X → ℝ}
    (hq : ∀ x, 0 ≤ q x) (hsq : HasSum q 1)
    (F : Ω → X) (remainder : Ω → W) (code : W → X → A)
    (raw : W → X → R) (coarse : W → R → E)
    (actual : Ω → A)
    (hactual : ∀ ω ∈ S.s, actual ω = code (remainder ω) (F ω))
    (score : W → E → ℝ)
    (hraw : ∀ w c r,
      weightedEventMass q {x | code w x = c ∧ raw w x = r} ≤
        weightedEventMass q {x | raw w x = r} * Real.exp (-score w (coarse w r))) :
    let T := coupledObservableSample (S.referenceCoupling F q)
      (S.referenceCoupling_nonneg hq F) (S.referenceCoupling_hasSum hq hsq F)
      Prod.snd (fun z => remainder z.1) code (fun w x => coarse w (raw w x))
    T.expectation (fun v => score v.2.1 v.2.2) - S.H remainder -
      (Real.log 2 + countableTV (S.law F) q * Real.log (Fintype.card A)) ≤
        S.H actual := by
  apply actual_entropy_ge_local_atoms S hq hsq F remainder code
    (fun w x => coarse w (raw w x)) actual hactual score
  intro w c e
  exact joint_atom_coarsen hsq.summable (code w) (raw w) (coarse w) (score w)
    (hraw w) c e

#print axioms joint_mass_eq_raw_fiber_sum
#print axioms joint_atom_coarsen
#print axioms actual_entropy_ge_raw_local_atoms

end
end LambertDigits.Resonance.Geometry.Converse
