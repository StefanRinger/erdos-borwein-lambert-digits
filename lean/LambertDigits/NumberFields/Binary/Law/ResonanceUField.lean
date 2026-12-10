import LambertDigits.NumberFields.Binary.Law.PartiallyActiveMarksField
import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Galois.ResonanceUShared
import LambertDigits.NumberFields.Binary.Law.ResonanceMarksField
import LambertDigits.NumberFields.Binary.Law.ResonanceFTargetBound

/-! # A single actual field of all original U residue classes

The mark is `U(smallPartial/a)` modulo B^R and is determined before reading.
Zero marks are removed in advance. All residue classes share the same
joint source distribution; no product of marginal class fields is formed.
-/
noncomputable section
open LambertDigits.NumberFields.Galois
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveUField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def sourceUnit (r C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k C Y))
    (a : Fin (cellCount r C Y η)) : ℤ :=
  d.unitMark (smallPartial Y s i.val / (PartiallyActiveClassField.physicalCell r C Y η a).1)

def keepSupport (r C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k C Y))
    (a : Fin (cellCount r C Y η)) : Prop := sourceUnit d r C Y η s i a ≠ 0

include d in
theorem modulus_pos (r R : ℕ) : 0 < (c ^ r) ^ R :=
  pow_pos (pow_pos (by have := d.two_le_c; omega : 0 < c) r) R

def residueLabel (r C R : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k C Y))
    (a : Fin (cellCount r C Y η)) : Fin ((c ^ r) ^ R) :=
  ⟨(sourceUnit d r C Y η s i a % ((c ^ r) ^ R : ℕ)).toNat, by
    have hm : (0 : ℤ) < ((c ^ r) ^ R : ℕ) := by exact_mod_cast modulus_pos d r R
    have hnon := Int.emod_nonneg (sourceUnit d r C Y η s i a) (ne_of_gt hm)
    have hlt := Int.emod_lt_of_pos (sourceUnit d r C Y η s i a) hm
    exact_mod_cast (show ((sourceUnit d r C Y η s i a % ((c ^ r) ^ R : ℕ)).toNat : ℤ) <
        ((c ^ r) ^ R : ℕ) by rw [Int.toNat_of_nonneg hnon]; exact hlt)⟩

theorem residueLabel_eq (r C R : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k C Y))
    (a : Fin (cellCount r C Y η)) (γ : Fin ((c ^ r) ^ R)) :
    residueLabel d r C R Y η s i a = γ ↔
      sourceUnit d r C Y η s i a % ((c ^ r) ^ R : ℕ) = (γ.val : ℤ) := by
  have hm : ((c ^ r) ^ R : ℤ) ≠ 0 := by exact_mod_cast (modulus_pos d r R).ne'
  have hcast : ((residueLabel d r C R Y η s i a).val : ℤ) =
      sourceUnit d r C Y η s i a % ((c ^ r) ^ R : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hm)
  constructor
  · intro h
    rw [h] at hcast
    exact hcast.symm
  · intro h
    apply Fin.ext
    exact_mod_cast hcast.trans h

def data (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    ListData (Fin (Q Y)) (cellCount r C Y η) (k C Y) :=
  (PartiallyActiveMarkField.data d r C Y η good K).filtered (keepSupport d r C Y η)

def field (r C R : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    ReadField (Fin (Q Y)) (cellCount r C Y η * ((c ^ r) ^ R)) (k C Y) :=
  ((data d r C Y η good K).marked (residueLabel d r C R Y η)).field

theorem classSlice_field_eq (r C R : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    (γ : Fin ((c ^ r) ^ R)) :
    ((PartiallyActiveMarkField.data d r C Y η good K).classSlice
      (keepSupport d r C Y η) (residueLabel d r C R Y η) γ).field =
      PartiallyActiveClassField.field d r C R γ.val Y η good K := by
  have hpred : (fun s i a => keepSupport d r C Y η s i a ∧
      residueLabel d r C R Y η s i a = γ) =
      PartiallyActiveClassField.keepClass d r C R γ.val Y η := by
    funext s i a
    apply propext
    rw [residueLabel_eq]
    rfl
  unfold ListData.classSlice
  rw [hpred]
  rfl

def target (r C R P k₀ : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (a : Fin (cellCount r C Y η * ((c ^ r) ^ R))) : ℝ :=
  ListData.jointTarget
    (fun s (γ : Fin ((c ^ r) ^ R)) b =>
      PartiallyActiveClassField.target d r C R γ.val P k₀ Y η s b) s a

theorem f_target_sum (r C R P k₀ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    (field d r C R Y η good K).fTarget (target d r C R P k₀ Y η) =
      ∑ γ : Fin ((c ^ r) ^ R),
        (PartiallyActiveClassField.field d r C R γ.val Y η good K).fTarget
          (PartiallyActiveClassField.target d r C R γ.val P k₀ Y η) := by
  have hh := (PartiallyActiveMarkField.data d r C Y η good K).joint_f_target_sum
    (keepSupport d r C Y η) (residueLabel d r C R Y η)
    (fun s (γ : Fin ((c ^ r) ^ R)) b =>
      PartiallyActiveClassField.target d r C R γ.val P k₀ Y η s b)
  simp only [classSlice_field_eq] at hh
  convert hh using 1
  rfl

theorem q_target_sum (r C R P k₀ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    (field d r C R Y η good K).qTarget (target d r C R P k₀ Y η) =
      ∑ γ : Fin ((c ^ r) ^ R),
        (PartiallyActiveClassField.field d r C R γ.val Y η good K).qTarget
          (PartiallyActiveClassField.target d r C R γ.val P k₀ Y η) := by
  have hh := (PartiallyActiveMarkField.data d r C Y η good K).joint_q_target_sum
    (keepSupport d r C Y η) (residueLabel d r C R Y η)
    (fun s (γ : Fin ((c ^ r) ^ R)) b =>
      PartiallyActiveClassField.target d r C R γ.val P k₀ Y η s b)
  simp only [classSlice_field_eq] at hh
  convert hh using 1
  rfl

theorem Ptwo_sum (r C R : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    (field d r C R Y η good K).Ptwo =
      ∑ γ : Fin ((c ^ r) ^ R),
        (PartiallyActiveClassField.field d r C R γ.val Y η good K).Ptwo := by
  have hh := (PartiallyActiveMarkField.data d r C Y η good K).joint_Ptwo_sum
    (keepSupport d r C Y η) (residueLabel d r C R Y η)
  simpa only [field, data, classSlice_field_eq] using hh

theorem field_geometry (r C R : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (Y η : ℝ) (hη : η ≤ 1 / 2) (hS : ∀ p ∈ d.factors.S₀, p ≤ D Y)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    Geometry (field d r C R Y η good K) (LambertDigits.Additive.Model.TameParameters.I C Y η)
      (2 * (d.initialExponent + C * smallBudget Y) + 1) (mStar Y)
      (LambertDigits.Additive.Model.TameModel.arrayMultiplicity C Y η good) :=
  (data d r C Y η good K).marked_geometry (residueLabel d r C R Y η)
    ((PartiallyActiveMarkField.data d r C Y η good K).filtered_geometry
      (keepSupport d r C Y η)
      (PartiallyActiveField.field_geometry d r C hr hC Y η hη hS hdQ good K))

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveUField
