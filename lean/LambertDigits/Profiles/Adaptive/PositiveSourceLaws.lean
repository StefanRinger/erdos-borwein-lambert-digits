import LambertDigits.Profiles.Adaptive.ArithmeticCoupling
import LambertDigits.Profiles.Adaptive.PositiveFrameworkMixture
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ResidueClassesPositions

/-! # Exact arithmetic-source laws for the profile frame

The natural first coordinate of the countable coupling is transported to
its actual integer progression sample. All observations, including the
remainder and both recovery names, use this same marginal.
-/
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveSource
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Foundations.Entropy LambertDigits.Averages

/-- Paper: prop:positive (Proposition F.32), the source finite sets coincide
including their real-scale endpoints.
-/
theorem counterProbeEqFrameworkProbe (N : ℝ) (Q : ℕ) (a : Fin Q) :
    probe N Q a = residueClassesSample N Q a := by
  unfold probe initialClass sample residueClassesSample positions
  apply filter_congr
  intro n _
  change n % Q = a.val % Q ↔ n % Q = a.val
  rw [Nat.mod_eq_of_lt a.isLt]

/-- Paper: prop:positive (Proposition F.32), every actual natural AP source
point belongs to the corresponding residue-labelled finite mixture.
-/
theorem natSourceInMixture {N : ℝ} {Q : ℕ} {a : Fin Q} {n : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hn : n ∈ probe N Q a) :
    (⟨a,(n : ℤ)⟩ : Σ _a : Fin Q, ℤ) ∈ (progressionMixture N Q hQ hN).s := by
  change (⟨a,(n : ℤ)⟩ : Σ _a : Fin Q, ℤ) ∈
    (univ : Finset (Fin Q)).sigma (fun b => progressionSet N Q b.val)
  apply mem_sigma.mpr
  refine ⟨mem_univ _, ?_⟩
  have hN0 : 0 ≤ N := (by positivity : 0 ≤ 2 * (Q : ℝ)).trans hN
  rw [← residue_classes_sample_int_image hN0 hQ a]
  apply mem_image_of_mem
  exact (counterProbeEqFrameworkProbe N Q a) ▸ hn

/-- Paper: prop:positive (Proposition F.32), identity observations preserve
the entire mass, including points outside its support.
-/
theorem identityPushforward {Ω : Type*} (p : Ω → ℝ) :
    imageMass p id = p := by
  funext x
  unfold imageMass
  rw [tsum_eq_single x]
  · simp
  · intro y hy
    simp only [id_eq, if_neg hy]

/-- Paper: prop:positive (Proposition F.32), exact observation law on an AP.
-/
theorem arithmeticSourceObservation {N ξ : ℝ} {Q : ℕ} {T P : Finset ℕ}
    {a : Fin Q} (C : ArithmeticCoupling N ξ Q T P a)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    {α : Type*} [DecidableEq α] (X : ℤ → α) (b : α) :
    imageMass C.law.mass (fun nz => X (nz.1 : ℤ)) b =
      (progressionSample N Q a.val hQ hN).law X b := by
  rw [image_mass_concatenation C.law.sum.summable Prod.fst
    (fun n : ℕ => X (n : ℤ)) b]
  have hsource : imageMass C.law.mass Prod.fst =
      uniformMass (residueClassesSample N Q a) := by
    funext n
    simpa only [DiscreteDistribution.image_mass, imageMass,
      ← counterProbeEqFrameworkProbe N Q a] using C.source n
  rw [hsource, image_mass_residue_classes_sample hQ hN a]
  apply Sample.law_congr
  intro n hn
  have hNp : 0 ≤ N := by
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    linarith
  have hnR : N < (n : ℝ) :=
    ((mem_progressionSet_iff hQ a.val n).mp hn).1
  have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast (show (0 : ℝ) ≤ n by linarith)
  rw [Int.toNat_of_nonneg hn0]

/-- Paper: prop:positive (Proposition F.32), the literal integer source
marginal is the finite AP sample mass.
-/
theorem arithmeticSourceLaw {N ξ : ℝ} {Q : ℕ} {T P : Finset ℕ}
    {a : Fin Q} (C : ArithmeticCoupling N ξ Q T P a)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) :
    imageMass C.law.mass (fun nz => (nz.1 : ℤ)) =
      samplesMass (progressionSample N Q a.val hQ hN) := by
  funext n
  have h := arithmeticSourceObservation C hQ hN id n
  rw [← image_mass_sample, identityPushforward] at h
  exact h

/-- Paper: prop:positive (Proposition F.32), exact remainder entropy on an AP.
-/
theorem arithmeticSourceEntropy {N ξ : ℝ} {Q : ℕ} {T P : Finset ℕ}
    {a : Fin Q} (C : ArithmeticCoupling N ξ Q T P a)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    {α : Type*} [DecidableEq α] (R : ℤ → α) :
    discreteEntropyBit C.law.mass (fun nz => R (nz.1 : ℤ)) =
      (progressionSample N Q a.val hQ hN).H R := by
  rw [← discrete_entropy_bit_sample]
  unfold discreteEntropyBit
  congr 1
  apply tsum_congr
  intro b
  rw [image_mass_sample, arithmeticSourceObservation C hQ hN R b]

/-- Paper: prop:positive (Proposition F.32), exact observation law on the
single common residue mixture, retaining the residue label.
-/
theorem arithmeticMixtureObservation {N ξ : ℝ} {Q : ℕ} {T P : Finset ℕ}
    (C : ∀ a : Fin Q, ArithmeticCoupling N ξ Q T P a)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    {α : Type*} [DecidableEq α] (X : (Σ _a : Fin Q, ℤ) → α) (b : α) :
    imageMass (uniformMixedMass (fun a => (C a).law.mass))
      (fun x => X ⟨x.1,(x.2.1 : ℤ)⟩) b =
      (progressionMixture N Q hQ hN).law X b := by
  rw [image_mass_mixture hQ _ (fun a => (C a).law.nonneg)
    (fun a => (C a).law.sum)]
  rw [progressionMixture, Sample.mixture_law]
  simp only [Sample.uniformOn, card_univ, Fintype.card_fin]
  rw [sum_div]
  apply sum_congr rfl
  intro a _
  rw [arithmeticSourceObservation (C a) hQ hN (fun n => X ⟨a,n⟩) b]
  ring

/-- Paper: prop:positive (Proposition F.32), the full arithmetic mixture
has exactly the finite ReadSample source law.
-/
theorem arithmeticMixtureSourceLaw {N ξ : ℝ} {Q : ℕ} {T P : Finset ℕ}
    (C : ∀ a : Fin Q, ArithmeticCoupling N ξ Q T P a)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) :
    imageMass (uniformMixedMass (fun a => (C a).law.mass))
      (fun x => (⟨x.1,(x.2.1 : ℤ)⟩ : Σ _a : Fin Q, ℤ)) =
      samplesMass (progressionMixture N Q hQ hN) := by
  funext n
  have h := arithmeticMixtureObservation C hQ hN id n
  rw [← image_mass_sample, identityPushforward] at h
  exact h

/-- Paper: prop:positive (Proposition F.32), conditional entropy depends only
on the exact joint source law. Selective copy of the general source-law
lemma from the mixed arithmetic example facade.
-/
theorem conditionalEntropyFromSourceLaw {Ω ι α β : Type*} {p : Ω → ℝ}
    (hs : Summable p) (source : Ω → ι) (S : Sample ι)
    (hsource : imageMass p source = samplesMass S) (U : ι → α) (V : ι → β) :
    conditionalEntropyBit p (fun ω => U (source ω)) (fun ω => V (source ω)) =
      conditionalEntropyBit (samplesMass S) U V := by
  unfold conditionalEntropyBit discreteEntropyBit
  simp_rw [image_mass_concatenation hs source (fun i => (U i,V i)),
    image_mass_concatenation hs source V,hsource]

/-- Paper: prop:positive (Proposition F.32), exact recovery entropy of the
common source. No further AP averaging or concavity step occurs.
-/
theorem arithmeticMixtureConditionalEntropy
    {N ξ : ℝ} {Q : ℕ} {T P : Finset ℕ}
    (C : ∀ a : Fin Q, ArithmeticCoupling N ξ Q T P a)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    {α β : Type*} (U : (Σ _a : Fin Q, ℤ) → α) (V : (Σ _a : Fin Q, ℤ) → β) :
    conditionalEntropyBit (uniformMixedMass (fun a => (C a).law.mass))
      (fun x => U ⟨x.1,(x.2.1 : ℤ)⟩) (fun x => V ⟨x.1,(x.2.1 : ℤ)⟩) =
        conditionalEntropyBit (samplesMass (progressionMixture N Q hQ hN)) U V := by
  apply conditionalEntropyFromSourceLaw
    (uniform_mixed_mass_has_sum hQ _ (fun a => (C a).law.nonneg)
      (fun a => (C a).law.sum)).summable
    (fun x => (⟨x.1,(x.2.1 : ℤ)⟩ : Σ _a : Fin Q, ℤ))
    (progressionMixture N Q hQ hN)
  exact arithmeticMixtureSourceLaw C hQ hN

end LambertDigits.Profiles.Adaptive.PositiveSource
