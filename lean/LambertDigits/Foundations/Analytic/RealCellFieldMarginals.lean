import LambertDigits.Foundations.Analytic.RealCellPhysicalSites
import LambertDigits.Foundations.Analytic.ArbitraryCouplingMarginals
import LambertDigits.Foundations.Analytic.RealAPPrimeMeans

/-! Full genuine Ecap and Poisson field marginals at the exact physical
cell coordinates, over a real arithmetic source. -/
namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical

/-- Paper: lem:coverage (Lemma F.18), a true cell read is positive on the original real source.
-/
theorem realCellSourceBounds {angle μ N : ℝ} {vbar c : ℤ} {D r n L J H : ℕ}
    (s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D))
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hc : c ∈ paperCellNumbers angle μ L H)
    (hLJ : L ≤ J) (hr : r ∈ Ioc (D / 2) D)
    (hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ N)
    (hn : n ∈ probe N (LambertDigits.Foundations.Entropy.frameworkModulus D) s)
    (i : Fin (cellWindowLength angle μ vbar H c)) :
    0 < activeRowsValue r n (realCellPosition angle μ vbar H c i) ∧
      2 ≤ (n : ℤ) + activeRowsOffset r s (realCellPosition angle μ vbar H c i) := by
  have hj := (realCellPositionBounds hangle hμ hv0 hvμ hH hc i).1
  have ht := (realCellPhysicalOffsetBounds (s := s.val) hangle hμ hv0 hvμ hH hc hLJ hr i).1
  have hQ : (1 : ℝ) ≤ LambertDigits.Foundations.Entropy.frameworkModulus D := by
    exact_mod_cast (show 1 ≤ LambertDigits.Foundations.Entropy.frameworkModulus D by
      have := LambertDigits.Foundations.Entropy.framework_modulus_pos D
      omega)
  have hnR : N < (n : ℝ) := LambertDigits.Sieve.sample_source_gt_scale hn
  have hnZ : (2 : ℤ) ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  constructor
  · unfold activeRowsValue
    have : (0 : ℤ) ≤ LambertDigits.Foundations.Entropy.Roughness.ceilIndex r n := Int.natCast_nonneg _
    omega
  · omega

/-- Paper: lem:coverage (Lemma F.18), the actual Ecap cell coordinate has its exact source marginal under every coupling.
-/
theorem realCellRemainderCoordinateLaw {Ω : Type*} {a D r L J H : ℕ}
    {angle μ N : ℝ} {vbar c : ℤ}
    (data : MStarDataDiv a) (P : Finset ℕ)
    (hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ N)
    (s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D))
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hc : c ∈ paperCellNumbers angle μ L H)
    (hLJ : L ≤ J) (hr : r ∈ Ioc (D / 2) D)
    (p : Ω → ℝ) (hp : HasSum p 1)
    (W : Ω → (↥(realCellReadWindow D J) → LambertDigits.Normality.Divergence.Exponential.PaperEcapRestRecord D))
    (hW : ∀ w, weightedPushforward p W w =
      (realAPSample N (LambertDigits.Foundations.Entropy.frameworkModulus D) s (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN).law
        (Pisot.signedPaperRemainderField data D P (LambertDigits.Foundations.Entropy.frameworkModulus D)
          (realCellReadWindow D J) s.val) w)
    (i : Fin (cellWindowLength angle μ vbar H c)) (w : LambertDigits.Normality.Divergence.Exponential.PaperEcapRestRecord D) :
    weightedPushforward p
      (fun ω => W ω (realCellPhysicalSite s.val hangle hμ hv0 hvμ hH hc hLJ hr i)) w =
      (realAPSample N (LambertDigits.Foundations.Entropy.frameworkModulus D) s (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN).law
        (Pisot.signedPaperRemainder data D P (LambertDigits.Foundations.Entropy.frameworkModulus D) s.val
          (activeRowsOffset r s.val (realCellPosition angle μ vbar H c i))) w := by
  have he := arbitraryCouplingRemainderObservable
    (realAPSample N (LambertDigits.Foundations.Entropy.frameworkModulus D) s (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN)
    (Pisot.signedPaperRemainderField data D P (LambertDigits.Foundations.Entropy.frameworkModulus D)
      (realCellReadWindow D J) s.val) p hp W hW
    (fun z => z (realCellPhysicalSite s.val hangle hμ hv0 hvμ hH hc hLJ hr i)) w
  have heq :
      (fun n => (Pisot.signedPaperRemainderField data D P (LambertDigits.Foundations.Entropy.frameworkModulus D)
        (realCellReadWindow D J) s.val n)
          (realCellPhysicalSite s.val hangle hμ hv0 hvμ hH hc hLJ hr i)) =
      Pisot.signedPaperRemainder data D P (LambertDigits.Foundations.Entropy.frameworkModulus D) s.val
        (activeRowsOffset r s.val (realCellPosition angle μ vbar H c i)) := by
    funext n
    unfold Pisot.signedPaperRemainderField
    rw [if_pos (realCellPhysicalSiteInReadMask s.val hangle hμ hv0 hvμ hH hc hLJ hr i)]
    rfl
  rw [heq] at he
  exact he

/-- Paper: lem:coverage (Lemma F.18), the true cell Poisson projection retains the complete product law.
-/
theorem realCellPoissonProjectionLaw {Ω : Type*} {D r L J H : ℕ}
    {angle μ : ℝ} {vbar c : ℤ} (s : ℕ)
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hc : c ∈ paperCellNumbers angle μ L H)
    (hLJ : L ≤ J) (hr : r ∈ Ioc (D / 2) D)
    (p : Ω → ℝ) (hp : HasSum p 1) (Z : Ω → (↥(realCellReadWindow D J) → ℕ))
    (hZ : ∀ x, weightedPushforward p Z x =
      poissonProductWeight (fun _ : ↥(realCellReadWindow D J) => μ) x)
    (y : Fin (cellWindowLength angle μ vbar H c) → ℕ) :
    weightedPushforward p (fun ω i => Z ω
      (realCellPhysicalSite s hangle hμ hv0 hvμ hH hc hLJ hr i)) y =
      poissonProductWeight (fun _ : Fin (cellWindowLength angle μ vbar H c) => μ) y :=
  arbitraryCouplingPoissonRow hμ p hp Z hZ _
    (realCellPhysicalSiteMapInjective s hangle hμ hv0 hvμ hH hc hLJ hr) y

end
end LambertDigits.Foundations.Analytic
