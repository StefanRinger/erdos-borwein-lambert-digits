import LambertDigits.NumberFields.Binary.LawFoundations
import LambertDigits.Arithmetic.Model.ArrayParameter
import LambertDigits.Arithmetic.Model.Globalization

/-! the actual weighted exponent and original mark are retained.
# Actual lower-bound targets of Theorem

Collisions are counted at their original sources. Natural heights are
not truncated by natural-number subtraction: the height is an integer.
The complete field construction and its lower bounds appear in
the resonance collision-closure module and the resonance empty-cell closure module.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Binary.Law
namespace PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- The integer height from Definition.
-/
def height (r n : ℕ) : ℤ := (n : ℤ) - (d.exponent n / r : ℕ)

def subcell (r n : ℕ) : ℕ := d.exponent n % r

/-- Actual density of a remainder mark and source phase. -/
def classDensity (r R γ φ : ℕ) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.supportDensity (fun n =>
    if d.unitMark n ≠ 0 ∧ d.unitMark n % ((c ^ r) ^ R : ℕ) = γ ∧
      ((d.exponent n : ℤ) - (r : ℤ) * n) % t = φ then 1 else 0)

def collisionConstant (r R γ : ℕ) : ℝ :=
  (t : ℝ) / (2 * r) * ∑ φ ∈ Finset.range t, (d.classDensity r R γ φ) ^ 2

/-- A pair is counted exactly once through the order n<n'. -/
def IsClassPair (r R γ n n' : ℕ) : Prop :=
  n < n' ∧ d.unitMark n ≠ 0 ∧ d.unitMark n' ≠ 0 ∧
  d.unitMark n % ((c ^ r) ^ R : ℕ) = γ ∧
  d.unitMark n' % ((c ^ r) ^ R : ℕ) = γ ∧
  (d.exponent n' : ℤ) - d.exponent n = (r : ℤ) * ((n' : ℤ) - n)

def collisionCount (r R γ : ℕ) (Y : ℝ) : ℕ :=
  (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).product (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)).filter
    (fun nn => d.IsClassPair r R γ nn.1 nn.2)).card

def collision (r R γ : ℕ) (Y : ℝ) : ℝ := (d.collisionCount r R γ Y : ℝ) / Y

def cumulativePairs (r R γ : ℕ) (X : ℝ) : ℕ :=
  (((Finset.Icc 1 ⌊X⌋₊).product (Finset.Icc 1 ⌊X⌋₊)).filter
    (fun nn => d.IsClassPair r R γ nn.1 nn.2)).card

/-- η=1/2 gives the full dilation average; 0<η<1/4 gives the nearby one. -/
def collisionMean (r R γ : ℕ) (η Y : ℝ) : ℝ :=
  (∑ q ∈ LambertDigits.Arithmetic.Model.PaperArray.words Y η,
    d.collision r R γ ((LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) * Y / q)) /
      (LambertDigits.Arithmetic.Model.PaperArray.words Y η).card

def EmptyHeight (r m : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → d.unitMark n ≠ 0 → d.height r n ≠ (m : ℤ)

def supportDensity : ℝ := LambertDigits.Resonance.ZeroBlocks.supportDensity d.factors.coeff

def dyadicEmptySitesLowerBound (r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
    (Real.exp (-d.supportDensity) - ε) * Y ≤
      (LambertDigits.Arithmetic.Model.dyadicCount (d.EmptyHeight r) Y : ℝ)

def naturalEmptySitesLowerBound (r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    (Real.exp (-d.supportDensity) - ε) * X ≤
      (LambertDigits.Arithmetic.Model.prefixCount (d.EmptyHeight r) X : ℝ)

def collisionLowerBounds (r : ℕ) : Prop :=
  ∀ R γ : ℕ, 1 ≤ R → γ < (c ^ r) ^ R → Nat.Coprime γ c →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop,
      d.collisionConstant r R γ - ε ≤ d.collisionMean r R γ (1 / 2) Y) ∧
    (∀ η : ℝ, 0 < η → η < 1 / 4 → ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop,
      d.collisionConstant r R γ - ε ≤ d.collisionMean r R γ η Y) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      (d.collisionConstant r R γ - ε) * X ≤ (d.cumulativePairs r R γ X : ℝ))

/-- Part (iii), including the lower natural density of empty cells
for the actual data.
-/
def lowerBounds (r : ℕ) : Prop :=
  d.collisionLowerBounds r ∧ d.dyadicEmptySitesLowerBound r ∧
    d.naturalEmptySitesLowerBound r

/-- The natural-density lower bound is an independent consequence
adapter of the existing dyadic argument on all scales; no import or pair
upper bound is needed. -/
theorem natural_empty_sites_of_dyadic (r : ℕ)
    (h : d.dyadicEmptySitesLowerBound r) :
    d.naturalEmptySitesLowerBound r := by
  apply LambertDigits.Arithmetic.Model.global_lower_of_dyadic_increment
    (fun X => (LambertDigits.Arithmetic.Model.prefixCount (d.EmptyHeight r) X : ℝ))
    (Real.exp (-d.supportDensity)) (fun X => Nat.cast_nonneg _)
  intro ε hε
  obtain ⟨Y₀, hY₀, hbound⟩ := h ε hε
  refine ⟨Y₀, hY₀, ?_⟩
  intro Y hY
  have heq : (LambertDigits.Arithmetic.Model.prefixCount (d.EmptyHeight r) Y : ℝ) +
      LambertDigits.Arithmetic.Model.dyadicCount (d.EmptyHeight r) Y =
      LambertDigits.Arithmetic.Model.prefixCount (d.EmptyHeight r) (2 * Y) := by
    exact_mod_cast LambertDigits.Arithmetic.Model.prefixCount_add_dyadicCount (d.EmptyHeight r) Y
      (by linarith)
  have hb := hbound Y hY
  linarith

end PartiallyActiveData

end LambertDigits.NumberFields.Binary.Law
