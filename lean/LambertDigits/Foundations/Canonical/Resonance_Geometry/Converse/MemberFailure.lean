import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.PaperVarianceClosure
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.FailureScales

/-! The actual arithmetic membership loss with the literal L0 and p_out. -/
namespace LambertDigits.Resonance.Geometry.Converse.ExponentialParameters

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology
noncomputable section

/-- No asymptotic loss hypothesis remains: C is supplied by actual prime
counts and Mertens, uniformly for all residues and all physical reads. -/
theorem actual_memberOutBound_eventually {a:ℕ} (d:MStarData a)
    {eta:ℝ} {B:ℕ} (heta:0<eta) (hB:2≤B) :
    ∃ C:ℝ, 0≤C ∧ ∀ᶠ Y in atTop, ∀s t:ℕ, t≤T eta B Y →
      ∀hN:2*Q Y≤N Y,
      (apSample (N Y) (Q Y) s (Q_pos Y) hN).expectation (fun n =>
        if paperMembershipBad d (D Y) (activePrimeWindow d.P₀ (w Y) (z Y))
          (vbar d Y) (L0 Y) (n+t) then 1 else 0) ≤ memberOutBound C Y := by
  obtain ⟨C,hC,hbound⟩ := paperMembershipBad_mass_eventually d heta hB
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,L0_tendsto.eventually_ge_atTop 1] with Y hb hL
  intro s t ht hN
  exact hb s t ht (L0 Y) (by omega) hN

#print axioms actual_memberOutBound_eventually
end
end LambertDigits.Resonance.Geometry.Converse.ExponentialParameters
