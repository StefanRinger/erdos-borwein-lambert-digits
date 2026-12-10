import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RawMarginalization

/-! # A lossless cell and raw-record interface to a larger source index -/

noncomputable section
open Finset LambertDigits.Resonance.Geometry.Converse LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

namespace LambertDigits.Pisot.Transfer

variable {κ D I Ifull : Type} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable [Fintype I] [DecidableEq I] [Fintype Ifull] [DecidableEq Ifull]
variable {Cards : κ → Type} [∀ c, Fintype (Cards c)] [∀ c, DecidableEq (Cards c)]
variable {Lprime : ℕ}

def liftCellReadGeometry (Read : CellReadGeometry Cards D I Lprime)
    (embedding : I ↪ Ifull) : CellReadGeometry Cards D Ifull Lprime where
  owner := Read.owner
  site := fun d j => embedding (Read.site d j)
  loc := fun t => embedding (Read.loc t)
  jmap := Read.jmap
  loc_injective := embedding.injective.comp Read.loc_injective
  loc_eq := fun c u => congrArg embedding (Read.loc_eq c u)
  unshared := fun d j c u h => Read.unshared d j c u (embedding.injective h)

theorem liftCellReadGeometry_actualRowValue (Read : CellReadGeometry Cards D I Lprime)
    (embedding : I ↪ Ifull) (a β : ℝ) (coefficient : D → ↥(Ioc 0 Lprime) → ℝ)
    (x : Ifull → ℕ) (d : D) :
    (liftCellReadGeometry Read embedding).actualRowValue a β coefficient x d =
      Read.actualRowValue a β coefficient (fun i => x (embedding i)) d := rfl

theorem mem_cellSiteMask_embedding_iff (loc : TowerCard Cards → I)
    (embedding : I ↪ Ifull) (i : I) :
    embedding i ∈ cellSiteMask Cards (fun t => embedding (loc t)) ↔
      i ∈ cellSiteMask Cards loc := by
  simp only [cellSiteMask, mem_image]
  constructor
  · rintro ⟨t, ht, heq⟩
    exact ⟨t, ht, embedding.injective heq⟩
  · rintro ⟨t, ht, heq⟩
    exact ⟨t, ht, congrArg embedding heq⟩

/-- Revealing all excluded coordinates in the full field also reveals
all excluded coordinates of the smaller forward field. -/
theorem rawCellProtocol_project_eq (loc : TowerCard Cards → I)
    (embedding : I ↪ Ifull) (offset : ∀ c, Cards c → ℤ)
    {x y : Ifull → ℕ}
    (h : rawCellProtocol Cards (fun t => embedding (loc t)) offset x =
      rawCellProtocol Cards (fun t => embedding (loc t)) offset y) :
    rawCellProtocol Cards loc offset (fun i => x (embedding i)) =
      rawCellProtocol Cards loc offset (fun i => y (embedding i)) := by
  apply Prod.ext
  · have hp := congrArg Prod.fst h
    exact hp
  · funext i
    have hi : embedding i.val ∉ cellSiteMask Cards (fun t => embedding (loc t)) :=
      fun hh => i.property ((mem_cellSiteMask_embedding_iff loc embedding i.val).mp hh)
    have hp := congrArg Prod.snd h
    exact congrFun hp ⟨embedding i.val, hi⟩

/-- Any already proved finite coarse record on the forward source remains
constant on the actual larger raw fibers. -/
theorem coarseRecord_const_on_lifted_raw {E : Type}
    (loc : TowerCard Cards → I) (embedding : I ↪ Ifull) (offset : ∀ c, Cards c → ℤ)
    (coarse : (I → ℕ) → E)
    (hcoarse : ∀ x y, rawCellProtocol Cards loc offset x = rawCellProtocol Cards loc offset y →
      coarse x = coarse y) {x y : Ifull → ℕ}
    (h : rawCellProtocol Cards (fun t => embedding (loc t)) offset x =
      rawCellProtocol Cards (fun t => embedding (loc t)) offset y) :
    coarse (fun i => x (embedding i)) = coarse (fun i => y (embedding i)) :=
  hcoarse _ _ (rawCellProtocol_project_eq loc embedding offset h)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.rawCellProtocol_project_eq
#print axioms LambertDigits.Pisot.Transfer.coarseRecord_const_on_lifted_raw
