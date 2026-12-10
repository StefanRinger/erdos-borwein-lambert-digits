import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonFiberLaw
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CountableObservables
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonProduct

/-!
# Exact conditional masses of literal safe exponent fibers

The original source here is countably infinite. Its recorded multiset
fiber is proved equivalent to the actual finite exponent state already
used by the swap theorem. The normalization is derived from the original
Poisson atoms. Thus the finite safe-cell law is the genuine conditional
law, rather than an independently introduced finite surrogate.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset LambertDigits.Digits.Foundation.PoissonCells
open scoped Classical
noncomputable section

variable {Ω γ : Type*} [DecidableEq γ]

theorem weightedEventMass_subtype_event (w : Ω → ℝ) (E : Set Ω)
    (code : Ω → γ) (b : γ) :
    weightedEventMass w {x | x ∈ E ∧ code x = b} =
      ∑' x : E, if code x = b then w x else 0 := by
  rw [_root_.tsum_subtype E (fun x => if code x = b then w x else 0)]
  unfold weightedEventMass
  apply tsum_congr
  intro x
  by_cases he : x ∈ E <;> by_cases hc : code x = b <;>
    simp [Set.indicator, he, hc]

theorem weightedEventMass_subtype (w : Ω → ℝ) (E : Set Ω) :
    weightedEventMass w E = ∑' x : E, w x := by
  exact (_root_.tsum_subtype E w).symm

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (A : κ → Type*) [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]

abbrev RawCellExponents := ∀ c, A c → ℕ

def safeRawCellEvent (F : ∀ c, SafePoissonCell (A c)) : Set (RawCellExponents A) :=
  {x | ∀ c, valueMultiset (fun u => (F c).A u - (x c u : ℤ)) = valueMultiset (F c).q}

def forgetSafeExponents (F : ∀ c, SafePoissonCell (A c))
    (z : CellExponentState A F) : RawCellExponents A := fun c => (z c).val

def safeRawCellEquiv (F : ∀ c, SafePoissonCell (A c)) :
    CellExponentState A F ≃ ↥(safeRawCellEvent A F) where
  toFun z := ⟨forgetSafeExponents A F z, fun c => (z c).property⟩
  invFun x := fun c => ⟨x.val c, x.property c⟩
  left_inv z := by funext c; rfl
  right_inv x := by apply Subtype.ext; rfl

def rawCellPoissonWeight (mu : κ → ℝ) (x : RawCellExponents A) : ℝ :=
  ∏ c, poissonProductWeight (fun _ : A c => mu c) (x c)

theorem hasSum_rawCellPoissonWeight {mu : κ → ℝ} (hmu : ∀ c, 0 ≤ mu c) :
    HasSum (rawCellPoissonWeight A mu) 1 :=
  hasSum_finiteProductWeight (fun c => poissonProductWeight_nonneg fun _ => hmu c)
    (fun c => hasSum_poissonProductWeight fun _ : A c => hmu c)

theorem rawCellPoissonWeight_forget (F : ∀ c, SafePoissonCell (A c))
    (z : CellExponentState A F) :
    rawCellPoissonWeight A (fun c => (F c).μ) (forgetSafeExponents A F z) =
      poissonExponentWeight A F z := rfl

def poissonSafeNormalizer (F : ∀ c, SafePoissonCell (A c)) : ℝ :=
  ∑ z : CellExponentState A F, poissonExponentWeight A F z

theorem poissonSafeNormalizer_pos (F : ∀ c, SafePoissonCell (A c)) :
    0 < poissonSafeNormalizer A F :=
  positive_total_weight (poissonExponentWeight A F) (poissonExponentWeight_pos A F)

/-- The mass of the actual recorded multiset event is exactly its finite
Poisson normalizer, including every multiplicity and every exponent array. -/
theorem poisson_safe_fiber_mass (F : ∀ c, SafePoissonCell (A c)) :
    weightedEventMass (rawCellPoissonWeight A (fun c => (F c).μ)) (safeRawCellEvent A F) =
      poissonSafeNormalizer A F := by
  rw [weightedEventMass_subtype]
  rw [← (safeRawCellEquiv A F).tsum_eq]
  simp only [tsum_fintype]
  rfl

theorem poisson_safe_fiber_joint_mass (F : ∀ c, SafePoissonCell (A c))
    (code : RawCellExponents A → γ) (b : γ) :
    weightedEventMass (rawCellPoissonWeight A (fun c => (F c).μ))
      {x | x ∈ safeRawCellEvent A F ∧ code x = b} =
      poissonSafeNormalizer A F *
        (poissonExponentSample A F).law (fun z => code (forgetSafeExponents A F z)) b := by
  rw [weightedEventMass_subtype_event, ← (safeRawCellEquiv A F).tsum_eq, tsum_fintype]
  simp only [poissonExponentSample, positiveFiniteSample, Sample.law_ofWeights,
    sum_filter, poissonSafeNormalizer]
  have he : (∑ z : CellExponentState A F,
      if code ((safeRawCellEquiv A F) z).val = b then
        rawCellPoissonWeight A (fun c => (F c).μ) ((safeRawCellEquiv A F) z).val else 0) =
      ∑ z : CellExponentState A F,
        if code (forgetSafeExponents A F z) = b then poissonExponentWeight A F z else 0 := rfl
  rw [he]
  symm
  exact mul_div_cancel₀ _ (poissonSafeNormalizer_pos A F).ne'

/-- Any proved finite safe-cell atom bound immediately becomes the actual
conditional reference atom estimate on the full countable source. -/
theorem poisson_safe_fiber_joint_le (F : ∀ c, SafePoissonCell (A c))
    (code : RawCellExponents A → γ) (cap : ℝ)
    (hlocal : ∀ b,
      (poissonExponentSample A F).law (fun z => code (forgetSafeExponents A F z)) b ≤ cap)
    (b : γ) :
    weightedEventMass (rawCellPoissonWeight A (fun c => (F c).μ))
      {x | code x = b ∧ x ∈ safeRawCellEvent A F} ≤
      weightedEventMass (rawCellPoissonWeight A (fun c => (F c).μ))
        (safeRawCellEvent A F) * cap := by
  have he : {x | code x = b ∧ x ∈ safeRawCellEvent A F} =
      {x | x ∈ safeRawCellEvent A F ∧ code x = b} := by ext x; exact and_comm
  rw [he, poisson_safe_fiber_joint_mass, poisson_safe_fiber_mass]
  exact mul_le_mul_of_nonneg_left (hlocal b) (poissonSafeNormalizer_pos A F).le

end
end LambertDigits.Digits.Foundation.EntropyTransfer
