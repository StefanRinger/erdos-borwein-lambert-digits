import LambertDigits.Profiles.Adaptive.PositiveAtomAdapter
import LambertDigits.Profiles.Adaptive.PositiveFrameworkCode
import LambertDigits.Profiles.Adaptive.PositiveGainCoverage

/-! # The single concrete frame scale for the diverging profile

The full coupled arithmetic/Poisson source is encoded once. Only the rest
observation is extended by a dummy code off the finite arithmetic support;
therefore the finite-rest clause holds even at zero-mass source points.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport PositiveFramework PositiveTower
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the actual common source state.
-/
abbrev FrameState (B : ℕ) (s : ℕ → ℝ) (Y : ℝ) :=
  ℕ × (Offset (offsets B s Y) → ℕ)

/-- Paper: prop:positive (Proposition F.32), one lossless code of the common source.
-/
def frameSourceCode (B : ℕ) (s : ℕ → ℝ) (Y : ℝ) : SourceCode (FrameState B s Y) :=
  naturalSourceCode _

/-- Paper: prop:positive (Proposition F.32), lossless coding of the count vector.
-/
def frameCounterCode (B : ℕ) (s : ℕ → ℝ) (Y : ℝ) :
    SourceCode (Offset (offsets B s Y) → ℕ) := naturalSourceCode _

/-- Paper: prop:positive (Proposition F.32), lossless coding of the genuine rest.
-/
def frameRestCode (B : ℕ) (s : ℕ → ℝ) (Y : ℝ) :
    SourceCode (FullRecordValue B s Y) := naturalSourceCode _

/-- Paper: prop:positive (Proposition F.32), lossless coding of the coarse record.
-/
def frameCoarseCode (B : ℕ) (s : ℕ → ℝ) (Y : ℝ) :
    SourceCode (Offset (offsets B s Y) → Option ℕ) := naturalSourceCode _

/-- Paper: prop:positive (Proposition F.32), the actual rest on the source support,
with an arbitrary finite extension at zero-mass arithmetic inputs.
-/
def frameRest (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ) (s : ℕ → ℝ) (Y : ℝ)
    (a : Fin (frameworkModulus (dilation s Y))) (n : ℕ) : ℕ :=
  if n ∈ probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a then
    (frameRestCode B s Y).encode (fullRestRecord ψ f B s Y ⟨a,(n : ℤ)⟩)
  else 0

/-- Paper: prop:positive (Proposition F.32), a single finite rest alphabet across APs.
-/
def frameRestAlphabet (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ) (s : ℕ → ℝ) (Y : ℝ) : Finset ℕ :=
  {0} ∪ univ.biUnion (fun a : Fin (frameworkModulus (dilation s Y)) =>
    (probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a).image
      (fun n : ℕ => (frameRestCode B s Y).encode (fullRestRecord ψ f B s Y ⟨a,(n : ℤ)⟩)))

/-- Paper: prop:positive (Proposition F.32), the finite-rest clause is unconditional
in the source coordinate, including every zero-mass point.
-/
theorem frameRestInAlphabet (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ) (s : ℕ → ℝ) (Y : ℝ)
    (a : Fin (frameworkModulus (dilation s Y))) (n : ℕ) :
    frameRest ψ f B s Y a n ∈ frameRestAlphabet ψ f B s Y := by
  unfold frameRest frameRestAlphabet
  split_ifs with hn
  · exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,mem_image.mpr ⟨n,hn,rfl⟩⟩)
  · exact mem_union_left _ (mem_singleton_self _)

/-- Paper: prop:positive (Proposition F.32), no change to the genuine rest on support.
-/
theorem frameRestAtSource {ψ : ℕ → ℤ} {f : ℕ → ℕ} {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    {a : Fin (frameworkModulus (dilation s Y))} {n : ℕ}
    (hn : n ∈ probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a) :
    (frameRestCode B s Y).decode (frameRest ψ f B s Y a n) =
      fullRestRecord ψ f B s Y ⟨a,(n : ℤ)⟩ := by
  rw [frameRest,if_pos hn,(frameRestCode B s Y).leftInverse]

/-- Paper: prop:positive (Proposition F.32), the concrete frame scale with all
observations of the same original coupling and the literal model names.
-/
def positiveFrameScale (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ) (c Γ : ℝ)
    (s : ℕ → ℝ) (Y : ℝ)
    (C : ∀ a : Fin (frameworkModulus (dilation s Y)),
      ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a) : FrameworkScale Unit where
  D := dilation s Y
  ell := ell Y
  p a := ((frameSourceCode B s Y).naturalLaw (C a).law).mass
  source _ k := ((frameSourceCode B s Y).decode k).1
  Z _ k := (frameCounterCode B s Y).encode
    (count (offsets B s Y) (primeWindow s Y) ((frameSourceCode B s Y).decode k).1)
  zStar _ k := (frameCounterCode B s Y).encode ((frameSourceCode B s Y).decode k).2
  W a k := frameRest ψ f B s Y a ((frameSourceCode B s Y).decode k).1
  restAlphabet := frameRestAlphabet ψ f B s Y
  modelName _ a w z := recordModelNames B f ψ a
    ((frameRestCode B s Y).decode w) ((frameCounterCode B s Y).decode z)
  eta a w z := (frameCoarseCode B s Y).encode (candidateCoarseRecord f B c Γ s Y a
    ((frameRestCode B s Y).decode w) ((frameCounterCode B s Y).decode z))
  gain _ _ e := pivotGainBits (intervalCap c Γ s Y)
    (Fintype.card (hiddenCoordinate ((frameCoarseCode B s Y).decode e)))

/-- Paper: prop:positive (Proposition F.32), normalization of every encoded source AP.
-/
theorem positiveFrameScaleLaws (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ) (c Γ : ℝ)
    (s : ℕ → ℝ) (Y : ℝ)
    (C : ∀ a : Fin (frameworkModulus (dilation s Y)),
      ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a) :
    ∀ a, (∀ k, 0 ≤ (positiveFrameScale ψ f B c Γ s Y C).p a k) ∧
      HasSum ((positiveFrameScale ψ f B c Γ s Y C).p a) 1 := by
  intro a
  exact ⟨((frameSourceCode B s Y).naturalLaw (C a).law).nonneg,
    ((frameSourceCode B s Y).naturalLaw (C a).law).sum⟩

/-- Paper: prop:positive (Proposition F.32), the concrete scale's finite-rest field.
-/
theorem positiveFrameScaleFiniteRest (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ) (c Γ : ℝ)
    (s : ℕ → ℝ) (Y : ℝ)
    (C : ∀ a : Fin (frameworkModulus (dilation s Y)),
      ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a) :
    ∀ a k, (positiveFrameScale ψ f B c Γ s Y C).W a k ∈
      (positiveFrameScale ψ f B c Γ s Y C).restAlphabet := by
  intro a k
  exact frameRestInAlphabet ψ f B s Y a ((frameSourceCode B s Y).decode k).1

end LambertDigits.Profiles.Adaptive.Adaptive
