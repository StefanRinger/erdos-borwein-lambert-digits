import LambertDigits.Additive.ActiveColoredPoissonAtoms
import LambertDigits.Additive.ActiveCountTestExterior
import LambertDigits.Additive.ActiveColoredExistence
import LambertDigits.Additive.PhaseAtomCountAlgebra

/-! # Genuine all-scale phase atom laws for a fixed prime-preserving cut

The original AP source is restored for the atom and its complementary
test.  Their common height-phase mass then gives both sides of the actual
dyadic count limit.  No independence of the remainder is used.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual source collision limit of a fixed prime-preserving truncation
implies its literal conditional phase atom law at every real scale. -/
theorem truncatedPhaseDyadicAtomsOfCollisionLimit (w : ℕ → ℕ) (C P k : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) (hk : 1 ≤ k)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    (hlimit : Tendsto (C_f (primePreservingTruncation w P k)) atTop
      (𝓝 ((g : ℝ)/2 * ∑ b : Fin g,
        (shiftResidueDensity (primePreservingTruncation w P k) g b)^2)))
    (b : Fin g) (v : ℕ) :
    Tendsto (fun Y : ℝ =>
      (g : ℝ)/Y*(phaseDyadicAtomCount (primePreservingTruncation w P k) g b v Y : ℝ))
      atTop (𝓝 (phasePoissonAtom (primePreservingTruncation w P k) g b v)) := by
  let f := primePreservingTruncation w P k
  let B := primePreservingBound w C P k
  have hprime : ∀ p : ℕ, p.Prime → f p=w p :=
    fun p hp => primePreservingTruncationPrime w P hk hp
  have hf : additive f := primePreservingTruncationAdditive w P k
  have hfC : ∀ p : ℕ, p.Prime → f p ≤ C :=
    fun p hp => (hprime p hp).trans_le (hC p hp)
  have hdivf := primePreservingDivergence hprime hdiv
  have hsf : Summable (primeResidueErrorWeight f g) := by
    rw [primePreservingResidueError hprime g]
    exact hs
  have hpow : ∀ p u : ℕ, p.Prime → 1 ≤ u → f (p^u) ≤ B*u :=
    primePreservingTruncationLinearBound w C P k hC
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := ε/16
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let η : ℝ := min (1/4) (ε/(64*(g : ℝ)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηhalf : η ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  have hηeps : 4*(g : ℝ)*η ≤ ε/16 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (1/4 : ℝ)
      (ε/(64*(g : ℝ)))) (show 0 ≤ 4*(g : ℝ) by positivity)
    have he : 4*(g : ℝ)*(ε/(64*(g : ℝ)))=ε/16 := by field_simp; ring
    exact h.trans_eq he
  let φ : ℕ → ℝ := fun m => if m=v then 1 else 0
  have hφ0 : ∀ m, 0 ≤ φ m := by intro m; dsimp [φ]; split_ifs <;> norm_num
  have hφ1 : ∀ m, φ m ≤ 1 := by intro m; dsimp [φ]; split_ifs <;> norm_num
  have hχ0 : ∀ m, 0 ≤ 1-φ m := fun m => sub_nonneg.mpr (hφ1 m)
  have hχ1 : ∀ m, 1-φ m ≤ 1 := fun m => sub_le_self _ (hφ0 m)
  have hphase := (Metric.tendsto_nhds.mp (phaseDyadicOneTendsto hg b)) δ hδ
  filter_upwards [coloredFieldAtomEventually hf hdivf C B hfC hCpos
      (primePreservingBoundLower w C P k).2 hpow hg hsf hη hηhalf hlimit b v δ hδ,
    truncatedColoredFieldOutputTestEventually hdiv C P k hC hk hg hη hηhalf δ hδ,
    phaseOutputSampleUpperEventually hdiv (Nat.cast_nonneg B) hg (δ/(g : ℝ))
      (div_pos hδ hgR),
    phaseFieldCellCountPositiveEventually hdivf (B : ℝ) hg hη (by linarith),
    coloredFieldCouplingsEventually f C B hfC hdivf hg,hphase]
      with Y hatom hrestore hposition hJ hK hphase
  obtain ⟨K⟩ := hK
  let F := coloredField f C B hfC hg η Y K
    (fun a => ¬smallSaturationFailure f B g Y a.val) b
  have hA := hrestore K b φ hφ0 hφ1
  have hB := hrestore K b (fun m => 1-φ m) hχ0 hχ1
  rw [singleCellTestMeanComplement _ hJ,singleCellTestAtom] at hB
  rw [singleCellTestAtom] at hA
  have hposA := hposition η hη (by linarith) (fun m => φ (H f m))
    (fun m => hφ0 _) (fun m => hφ1 _) b
  have hposB := hposition η hη (by linarith) (fun m => 1-φ (H f m))
    (fun m => hχ0 _) (fun m => hχ1 _) b
  rw [phaseDyadicTestComplement] at hposB
  have hdivcancel : (g : ℝ)*(δ/(g : ℝ))=δ := by field_simp
  rw [hdivcancel] at hposA hposB
  rw [Real.dist_eq] at hphase ⊢
  have hm := abs_le.mp (hatom K)
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  have hp := abs_lt.mp hphase
  rw [←phaseAtomDyadicTest]
  change |(g : ℝ)*dyadicMean (phaseOutputTest (fun m => φ (H f m)) g b) Y-
    phasePoissonAtom f g b v| < ε
  apply abs_lt.mpr
  constructor
  · dsimp only [δ] at *
    change _ ≤ (g : ℝ)*dyadicMean (phaseOutputTest (fun m => φ (H f m)) g b) Y+
      4*(g : ℝ)*η+ε/16 at hposA
    dsimp only [f,B,phaseWordSet] at hm hA' hB' hposA hposB ⊢
    linarith
  · dsimp only [δ] at *
    change _ ≤ (g : ℝ)*(dyadicMean (phaseOutputTest (fun _ => 1) g b) Y-
      dyadicMean (phaseOutputTest (fun m => φ (H f m)) g b) Y)+
      4*(g : ℝ)*η+ε/16 at hposB
    dsimp only [f,B,phaseWordSet] at hm hA' hB' hposA hposB ⊢
    nlinarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The same fixed truncation has the stated actual phase Poisson atom law
on every real positive prefix, with its exact g/X normalization. -/
theorem truncatedPhasePrefixAtomsOfCollisionLimit (w : ℕ → ℕ) (C P k : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) (hk : 1 ≤ k)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    (hlimit : Tendsto (C_f (primePreservingTruncation w P k)) atTop
      (𝓝 ((g : ℝ)/2 * ∑ b : Fin g,
        (shiftResidueDensity (primePreservingTruncation w P k) g b)^2)))
    (b : Fin g) (v : ℕ) :
    Tendsto (fun X : ℝ =>
      (g : ℝ)/X*(phasePrefixAtomCount (primePreservingTruncation w P k) g b v X : ℝ))
      atTop (𝓝 (phasePoissonAtom (primePreservingTruncation w P k) g b v)) :=
  phaseAtomPrefixOfDyadic _ hg b v _
    (truncatedPhaseDyadicAtomsOfCollisionLimit w C P k hC hCpos hk hdiv hg hs hlimit b v)

end LambertDigits.Additive.Active
