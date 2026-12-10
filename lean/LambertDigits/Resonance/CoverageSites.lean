import LambertDigits.Resonance.CoverageGrid
import LambertDigits.MultiValue.Model.Exponential.RoughSites
import LambertDigits.Resonance.Geometry.Converse.RowsIdentity

/-! # The selected residue classes use disjoint read offsets -/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Resonance.Lattice.Grid
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential

variable (P : Grid) {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)
  (Y s : ℕ) (W : C.Dilation Y → ↥(Ioc 0 (C.J Y)) → PaperRestRecord rank (C.D Y))
  (center : Fin rank → ℤ)

abbrev Member (c : P.Cell (C.D Y) (C.L Y)) :=
  ↥(P.members s c.1 c.2 (W c.1) center)

def location (u : Σ c : P.Cell (C.D Y) (C.L Y), P.Member C Y s W center c) : C.ReadOffset Y :=
  C.site Y s u.1.1 u.2.val

theorem location_injective (hH : 0 < P.H) :
    Function.Injective (P.location C Y s W center) := by
  rintro ⟨⟨r, k⟩, u⟩ ⟨⟨r', k'⟩, u'⟩ he
  have hu := mem_filter.mp (P.members_base u.property)
  have hu' := mem_filter.mp (P.members_base u'.property)
  have he' : C.site Y s r u.val = C.site Y s r' u'.val := he
  obtain ⟨hr, hj⟩ := C.rough_site_unshared Y s r u.val hu.2 r' u'.val he'.symm
  have hw : u'.val ∈ P.window (C.J Y) k'.val := hu'.1
  rw [hj] at hw
  have hk : k = k' := by
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (P.window_disjoint hH (C.J Y) hne) hu.1 hw
  cases hr
  cases hk
  congr 1
  apply Subtype.ext
  exact hj.symm

def readGeometry (hH : 0 < P.H) :
    CellReadGeometry (P.Member C Y s W center) (C.Dilation Y) (C.ReadOffset Y) (C.J Y) where
  owner := Prod.fst
  site := C.site Y s
  loc := P.location C Y s W center
  jmap := fun _ u => u.val
  loc_injective := P.location_injective C Y s W center hH
  loc_eq := fun _ _ => rfl
  unshared := fun r j c u he => C.rough_site_unshared Y s c.1 u.val
    (mem_filter.mp (P.members_base u.property)).2 r j he

end LambertDigits.Resonance.Lattice.Grid
