import LambertDigits.Certificates.NaturalDirectWindow
import LambertDigits.Certificates.PureExcessRestorationBound
import LambertDigits.Certificates.PureExcessOutsideWindowBound
import LambertDigits.Certificates.PureExcessKernelInput
import LambertDigits.Sieve.Endpoints

/-! # The complete original-slope pure input under the paper's aggregated excess

The input is exactly the fixed auxiliary encoding and its full dilation
mean of positive parts, aggregated by the original unit mark. The proof
uses the original sources, the original scale function and the original
phases. Both moments, all restoration costs and de-dilation are proved.
The sieve statement is the already proved LambertDigits.Sieve theorem.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding PureDirectModel PureDirectTargets

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The actual restored characteristic error vanishes under exactly the
paper's unit-aggregated all-scale excess assumption. -/
theorem direct_sourceError_tendsto_of_paper {c r t : ℕ} [NeZero c]
    (d : GeneralLocalData (c^t)) (sites : Finset ℕ) (k : ℕ)
    (tags : PrimeTags (ValuationActiveTag sites d.S₀ k) c)
    (hc : 2 ≤ c) (hr : 0 < r) (ht : 0 < t)
    (hprime : ∀ p ∈ sites, Nat.Prime p)
    (hex : PureEncodedExcessAllScales tags r t)
    (R : ℕ) (hR : 0 < R)
    (θ : ℝ → Fin (R*size (r:=r) (t:=t) d sites k) → ℝ) :
    Tendsto (fun Y => PureDirectWindows.sourceError d sites k Y R (θ Y))
      atTop (𝓝 0) := by
  have hq : 0 < phasePeriod r t :=
    Nat.div_pos (Nat.gcd_le_right r ht) (Nat.gcd_pos_of_pos_right r ht)
  let F := fun Y => PureDirectWindows.modelFamily r ht Y
    (sourceLabel d sites k hq Y (1/2))
  have hF : ∀ᶠ Y in atTop, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y=PureDirectLoss.field d sites k ht hq Y (1/2) (goodClass Y) K :=
    PureDirectWindows.modelFamily_eventually r ht LambertDigits.Sieve.model_lemma26
      (fun Y => sourceLabel d sites k hq Y (1/2))
  have hπ : ∀ᶠ Y in atTop, ∀ s, (F Y).π s=initialWeight Y s := by
    filter_upwards [hF] with Y hY
    obtain ⟨K,hK⟩ := hY
    rw [hK]
    intro s
    rfl
  apply PureDirectWindows.sourceError_tendsto_of_restoration_and_kernel d sites k R F hπ θ
  · exact PureDirectRestoration.restorationError_tendsto_of_outside d sites k hr ht hq
      F hF R hR θ
      (PureDirectRestoration.outsideWindowMean_tendsto d sites k hq hr hprime R hR θ)
  · exact PureDirectMoments.finite_window_error_of_paper d sites k tags hc hr ht hq
      hprime LambertDigits.Sieve.model_lemma26 hex R hR θ

/-- Proposition for the finite pure encoding with arbitrary original
positive r,t. No finer positive-excess hypothesis is used.
-/
theorem finiteProxyHittingAllScales_of_paper {c r t : ℕ} [NeZero c]
    (d : GeneralLocalData (c^t)) (sites : Finset ℕ) (k : ℕ)
    (tags : PrimeTags (ValuationActiveTag sites d.S₀ k) c)
    (hc : 2 ≤ c) (hr : 0 < r) (ht : 0 < t)
    (hprime : ∀ p ∈ sites, Nat.Prime p)
    (hex : PureEncodedExcessAllScales tags r t) :
    FiniteProxyHittingAllScales (r:=r) d sites k := by
  apply PureDirectNatural.finiteProxyHittingAllScales_of_sourceError d sites k hr ht hprime
  intro R hR θ
  exact direct_sourceError_tendsto_of_paper d sites k tags hc hr ht hprime hex R hR
    (fun _ => θ)

/-- The precise general finite-input contract is now a theorem, including the
paper's fixed P,k encoding and without any extra literature hypothesis. -/
theorem general_pure_all_scale_input :
    ∀ (c r t : ℕ) [NeZero c], 2 ≤ c → 0 < r → 0 < t →
      ∀ (d : GeneralLocalData (c^t)) (P k : ℕ),
        2 ≤ P → 2 ≤ k → (∀ p ∈ d.S₀, p ≤ P) →
          ∀ tags : PrimeTags (ValuationActiveTag P.primesLE d.S₀ k) c,
            PureEncodedExcessAllScales tags r t →
              FiniteProxyHittingAllScales (r:=r) d P.primesLE k := by
  intro c r t inst hc hr ht d P k hP hk hS tags hex
  exact finiteProxyHittingAllScales_of_paper d P.primesLE k tags hc hr ht
    (fun p hp => Nat.prime_of_mem_primesLE hp) hex

#print axioms direct_sourceError_tendsto_of_paper
#print axioms finiteProxyHittingAllScales_of_paper
#print axioms general_pure_all_scale_input

end LambertDigits.Certificates
