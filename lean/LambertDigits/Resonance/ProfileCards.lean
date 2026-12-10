import LambertDigits.Resonance.ProfileDecoder
import LambertDigits.Resonance.ProfileEntropy

/-! # Reduction to the one- and two-class card estimates -/

noncomputable section
open Filter
open scoped Classical Topology

namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence
open LambertDigits.Profiles.Adaptive
open LambertDigits.Digits.Foundation.BinaryObstruction
open LambertDigits.Resonance.ZeroBlocks

variable {rank B : ℕ} {a : Fin rank → ℕ}

/-- Choose pivots on the common protocol before specifying any reading function. -/
def CardInputs (d : MultiValueData a) (hB : 2 ≤ B) (b : Fin rank) (ψ : ℕ → ℤ) : Prop :=
  ∃ (θ : ℕ → ℝ) (pivot : PaperSelection d B θ),
    (∀ᶠ Y in atTop, 0 < θ Y ∧ θ Y < 1) ∧
    (paperData d B θ pivot).CardCoverage B ∧
    ∀ F : SiteFunction (paperData d B θ pivot),
      OnCleanSites d B θ pivot b ψ F →
        LocalAtoms (paperData d B θ pivot) F (by omega : 0 < B)

def ProfileCards : Prop :=
  ∀ {c r t : ℕ}, 2 ≤ c → 1 ≤ r → 1 ≤ t →
    ∀ (hB : 2 ≤ c ^ r) (d : MultiValueData (fun _ : Fin 1 => c ^ t))
      {δ : ℝ}, 0 < δ → δ ≤ 1/4 →
    ∀ {ψ : ℕ → ℤ} {N : ℕ} {w Γ : ℝ} {s : ℕ → ℝ},
      1 ≤ N → ProfileClass ψ N w Γ s → MonotoneOn ψ (Set.Ici N) →
      (∀ v : ℕ, N ≤ v → (v : ℝ) ^ (δ - 1/2) ≤ s v) →
        CardInputs d hB 0 ψ

def SplitCards : Prop :=
  ∀ {c r t : ℕ}, 2 ≤ c → 1 ≤ r → 1 ≤ t →
    ∀ (hB : 2 ≤ c ^ r) (d : MultiValueData (fun _ : Fin 2 => c ^ t))
      {δ : ℝ}, 0 < δ → δ ≤ 1/4 → SplitMass d.P₀ (d.P 0) δ →
        CardInputs d hB 0 (fun n => (n : ℤ))

theorem CardInputs.deficit {d : MultiValueData a} {hB : 2 ≤ B} {b : Fin rank}
    {ψ u : ℕ → ℤ} (h : CardInputs d hB b ψ) (hu : Admissible d b ψ u) :
    WordDeficit d.majorantModel hB u := by
  obtain ⟨θ,pivot,hθ,hcover,hlocal⟩ := h
  exact wordDeficit_of_cards d hB θ pivot _ u hθ (hu.reads hB hθ)
    (hlocal _ siteDecoder_clean) hcover

theorem WordDeficit.congr {k l : ℕ} {e : MStarDataDiv k} {f : MStarDataDiv l}
    {hB : 2 ≤ B} {u : ℕ → ℤ} (h : WordDeficit e hB u)
    (hP : e.P₀ = f.P₀) (hK : e.K = f.K) : WordDeficit f hB u := by
  open MStarDataDiv in
    simpa only [WordDeficit, modulusNat, truncationLengthNat, tailPaddingNat, tailExponent,
      wordLengthNat, dilationNat, activeWordLength, activeSampleSizeNat, activeDilation,
      activeScale, hP, hK] using h

/-- Changing the growth parameter changes the padding of the word, preserving every coefficient. -/
def raiseBound (d : MultiValueData a) (K : ℝ) (hK : d.K ≤ K) : MultiValueData a :=
  { d with
    K := K
    two_le_K := d.two_le_K.trans hK
    value_le_K := fun i => (d.value_le_K i).trans hK
    G_growth := by
      intro p hp hS v
      exact (d.G_growth p hp hS v).trans
        (pow_le_pow_left₀ (by linarith [d.two_le_K]) hK _)
    H_growth := by
      intro p hp v
      exact (d.H_growth p hp v).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [d.two_le_K]) hK _)
          (by linarith [d.one_le_C p hp])) }

theorem normal_of_cards {d : MultiValueData a} {b : Fin rank} {ψ u : ℕ → ℤ}
    (hB : 2 ≤ B) (hu : Admissible d b ψ u) (he : HasEnvelope d.P₀ u)
    (h : ∀ d' : MultiValueData a, d'.P = d.P → CardInputs d' hB b ψ) :
    IsNormal B (seriesValue B u) := by
  apply he.normal_of_limits hB d.K
  intro k e hP hK
  exact ((h (raiseBound d e.K hK) rfl).deficit hu).congr hP.symm rfl

end LambertDigits.Resonance.Lattice
