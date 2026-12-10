import LambertDigits.Resonance.ColourCards
import LambertDigits.Resonance.ProfileSites
import LambertDigits.MultiValue.Model.Exponential.FullRowsIdentity

/-! # Exact contribution of a colour under a tagged exchange -/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Resonance.Lattice
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Digits.Foundation.PoissonCells

variable {r : ℕ} {d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))}

theorem colour_single_term (V z : Fin 2 → ℕ) (j : ℕ) :
    pureValue d 0 (fun n => (n : ℤ)) V z / ((2 ^ r : ℕ) : ℝ) ^ j =
      (d.coeff 1 : ℝ) * ((2 : ℝ) ^ ((z 0 : ℝ) + z 1 + V 0 + V 1 - (j : ℝ) * r) *
        ((z 0 : ℝ) + V 0)) := by
  rw [pureValue, Fin.prod_univ_two]
  push_cast
  have h : 0 < (2 : ℝ) := by norm_num
  rw [Real.rpow_sub h, show ((z 0 : ℝ) + z 1 + V 0 + V 1) =
    ((z 0 : ℝ) + V 0) + (z 1 + V 1) by ring, Real.rpow_add h,
    ← Nat.cast_add, ← Nat.cast_add, mul_comm (j : ℝ), Real.rpow_natCast_mul h.le]
  simp only [Real.rpow_natCast]
  ring

open Colour

namespace Grid

variable (P : Grid) (C : ModelData d) (Y s : ℕ)
  (W : C.Dilation Y → ↥(Ioc 0 (C.J Y)) → PaperRestRecord 2 (C.D Y))
  (center : Fin 2 → ℤ) (x : C.Source Y)

local notation "A" => P.Member C Y s W center
local notation "K" => P.Cell (C.D Y) (C.L Y)
local notation "U" => P.band C Y s W center
local notation "T" => P.colourCards C Y s W center
local notation "loc" => P.location C Y s W center

def colourResponse : CardResponse A :=
  fun c a u => (2 : ℝ) ^ trueSize (T x c a) *
    (U c).excess (center 1) (T x c a) u

def colourFixed (v : TowerCard A) : ℝ :=
  (2 : ℝ) ^ trueSize (T x v.1 v.2) * (U v.1).base (center 1) (T x v.1 v.2)

variable (F : SiteFunction C) (w : C.Remainder Y s)

def colourExcluded (B : ℕ) (l : C.Dilation Y) : ℝ :=
  ∑ j : {j : ↥(Ioc 0 (C.J Y)) // C.site Y s l j ∉ cellSiteMask A loc},
    F Y s w l j.val (fun b => x (C.site Y s l j.val, b)) / (B : ℝ) ^ (j.val : ℕ)

def colourOuter (B : ℕ) (l : C.Dilation Y) : ℝ :=
  P.colourExcluded C Y s W center x F w B l / (d.coeff 1 : ℝ) +
    ∑ v ∈ towerRowCards A Prod.fst l, P.colourFixed C Y s W center x v

local notation "R" => P.colourResponse C Y s W center x
local notation "D" => P.colourFixed C Y s W center x

theorem colour_row_identity (h : P.Valid) (hr : P.r = r)
    (hF : ∀ l j z, Clean (W l j) l → F Y s w l j z =
      pureValue d 0 (fun n => (n : ℤ)) (W l j).outsideClassCount z)
    (y : C.Source Y) (σ : CellPermutations A)
    (hout : (P.colourRaw C Y s W center y).2 = (P.colourRaw C Y s W center x).2)
    (hcard : ∀ c u, T y c (σ c u) = T x c u) (l : C.Dilation Y) :
    modelSum C F (2 ^ r) Y s w y l =
      rowValue A Prod.fst R (P.colourOuter C Y s W center x F w (2 ^ r))
        (fun _ => d.coeff 1) σ l := by
  let G := P.readGeometry C Y s W center h.hH
  let f := fun j : ↥(Ioc 0 (C.J Y)) =>
    F Y s w l j (fun b => y (C.site Y s l j, b)) / ((2 ^ r : ℕ) : ℝ) ^ (j : ℕ)
  let γ : ℝ := d.coeff 1
  have hg : γ ≠ 0 := by unfold γ; exact_mod_cast d.coeff_one_ne_zero
  have hrest : (∑ j : {j : ↥(Ioc 0 (C.J Y)) // G.site l j ∉ cellSiteMask A G.loc},
      f j.val) = P.colourExcluded C Y s W center x F w (2 ^ r) l := by
    apply sum_congr rfl
    intro j _
    have he : (fun b => y (C.site Y s l j.val, b)) =
        (fun b => x (C.site Y s l j.val, b)) := by
      funext b
      exact congrFun hout ⟨(C.site Y s l j.val, b),
        fun hm => j.property ((full_cell_mask_mem_iff loc _ b).mp hm)⟩
    dsimp only [f]
    rw [he]
  have hmembers : (∑ v ∈ towerRowCards A G.owner l, f (G.jmap v.1 v.2)) =
      γ * ∑ v ∈ towerRowCards A Prod.fst l, (D v + assignedValue A R σ v) := by
    rw [mul_sum]
    symm
    apply sum_equiv (Equiv.sigmaCongrRight σ)
    · intro v
      simp only [towerRowCards, mem_filter, mem_univ, true_and, Equiv.sigmaCongrRight_apply]
      rfl
    · rintro ⟨c,u⟩ hv
      let j := (σ c u).val
      have he : c.1 = l := (mem_filter.mp hv).2
      have hm := (mem_filter.mp (σ c u).property).2.1
      let z := fun b => y (C.site Y s c.1 j, b)
      change γ * (D ⟨c,u⟩ + R c u (σ c u)) = F Y s w l j
        (fun b => y (C.site Y s l j, b)) / ((2 ^ r : ℕ) : ℝ) ^ (j : ℕ)
      rw [← he, hF _ _ _ hm, colour_single_term]
      have hs := (U c).actual_size (σ c u) z
      have hz := (U c).actual_value (center 1) (σ c u) z
      change trueSize (T y c (σ c u)) = (z 0 : ℝ) + z 1 +
        (W c.1 j).outsideClassCount 0 + (W c.1 j).outsideClassCount 1 -
        (j : ℕ) * (P.r : ℝ) at hs
      change (U c).base (center 1) (T y c (σ c u)) +
        (U c).excess (center 1) (T y c (σ c u)) (σ c u) =
        (z 0 : ℝ) + (W c.1 j).outsideClassCount 0 at hz
      rw [hr] at hs
      unfold colourFixed colourResponse
      dsimp only
      rw [← hcard, ← mul_add, hs, hz]
  change (∑ j, f j) = _
  rw [G.row_sum_partition l, hmembers, hrest, sum_add_distrib]
  unfold rowValue colourOuter
  change γ * (_ + _) + _ = γ * (_ / γ + _ + _)
  rw [mul_add, mul_add, mul_add, mul_div_cancel₀ _ hg]
  ring

end Grid
end LambertDigits.Resonance.Lattice
