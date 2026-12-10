import LambertDigits.Profiles.Adaptive.PositiveArithmeticRead
import LambertDigits.Profiles.Adaptive.MomentTransport

/-! # The actual offset excess under the common AP mixture

Selective copy of the source-independent steep-excess entropy argument.
The moment is transported through the proved 2/N point-mass bound, not
postulated on an individual thin progression.
-/
noncomputable section
open Finset Real Filter
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveSource
open LambertDigits.Averages

/-- Paper: prop:positive (Proposition F.32), the actual unconditional shifted-source excess moment.
-/
theorem shiftedMixturePointMassBound {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (t : ℕ) (k : ℤ) :
    (progressionMixture N Q hQ hN).law (fun an => an.2 + (t : ℤ)) k ≤ 2 / N := by
  have he : (progressionMixture N Q hQ hN).law (fun an => an.2 + (t : ℤ)) k =
      (progressionMixture N Q hQ hN).law (fun an => an.2) (k - (t : ℤ)) := by
    unfold Sample.law
    congr 1
    apply filter_congr
    intro an _han
    change an.2 + (t : ℤ) = k ↔ an.2 = k - (t : ℤ)
    omega
  rw [he]
  exact mixturePointMassBound hQ hN _

/-- Paper: prop:positive (Proposition F.32), the actual unconditional shifted-source excess moment.
-/
theorem shiftedMixtureExcessMeanBound {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (t : ℕ) (ht : (t : ℝ) ≤ N) :
    (progressionMixture N Q hQ hN).mean
      (fun an => |((omegaExcess (an.2.toNat + t) : ℤ) : ℝ)|) ≤
        6 * (16 * exp 9) := by
  let S := progressionMixture N Q hQ hN
  let X : ℕ := ⌊3 * N⌋₊
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hNp : 0 < N := by linarith
  have hX : 0 < X := by
    have hx : 1 ≤ X := Nat.le_floor (by norm_num only [Nat.cast_one]; linarith)
    omega
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hXup : (X : ℝ) ≤ 3 * N := Nat.floor_le (by positivity)
  have hpoint (an : Σ _a : Fin Q, ℤ) (han : an ∈ S.s) :
      0 ≤ an.2 ∧ (an.2.toNat : ℤ) = an.2 := by
    have hb := mixtureSupportBounds hQ hN han
    have hn0 : 0 ≤ an.2 := by
      exact_mod_cast (show (0 : ℝ) ≤ an.2 by linarith [hb.1])
    exact ⟨hn0, Int.toNat_of_nonneg hn0⟩
  have hsize : ∀ an ∈ S.s, an.2 + (t : ℤ) ∈ Ico (1 : ℤ) ((X : ℤ) + 1) := by
    intro an han
    have hb := mixtureSupportBounds hQ hN han
    have hncast := (hpoint an han).2
    have hnreal : (an.2.toNat : ℝ) = (an.2 : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) hncast
    have hnpos : 0 < an.2 := by
      exact_mod_cast (show (0 : ℝ) < an.2 by linarith [hb.1])
    have hnat : an.2.toNat + t ≤ X := Nat.le_floor (by
      rw [Nat.cast_add, hnreal]
      linarith [hb.2])
    have hupper : an.2 + (t : ℤ) ≤ (X : ℤ) := by
      rw [← hncast, ← Int.natCast_add]
      exact_mod_cast hnat
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hmass : ∀ k ∈ Ico (1 : ℤ) ((X : ℤ) + 1),
      S.law (fun an => an.2 + (t : ℤ)) k ≤ 6 / (X : ℝ) := by
    intro k _hk
    apply (shiftedMixturePointMassBound hQ hN t k).trans
    apply (div_le_div_iff₀ hNp hXr).mpr
    linarith
  have hm := omegaExcessSecondMomentUnderPointMasses
    S (fun an => an.2 + (t : ℤ)) X hX 6 (by norm_num) hsize hmass
  calc
    _ = S.mean (fun an => (omegaExcess (an.2 + (t : ℤ)).natAbs : ℝ)) := by
      apply S.mean_congr
      intro an han
      have hncast := (hpoint an han).2
      have habs : (an.2 + (t : ℤ)).natAbs = an.2.toNat + t := by
        calc
          _ = (((an.2.toNat + t : ℕ) : ℤ)).natAbs := by
            rw [Int.natCast_add, hncast]
          _ = _ := Int.natAbs_natCast _
      rw [habs, Int.cast_natCast]
      exact abs_of_nonneg (Nat.cast_nonneg _)
    _ ≤ S.mean (fun an => (omegaExcess (an.2 + (t : ℤ)).natAbs : ℝ) ^ 2) := by
      apply S.mean_mono
      intro an _han
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0)
        (omegaExcess (an.2 + (t : ℤ)).natAbs)
    _ ≤ _ := hm

end LambertDigits.Profiles.Adaptive.PositiveSource
#print axioms LambertDigits.Profiles.Adaptive.PositiveSource.shiftedMixtureExcessMeanBound
