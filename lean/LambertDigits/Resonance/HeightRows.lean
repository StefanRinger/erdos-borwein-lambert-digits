import LambertDigits.Resonance.HeightCards
import LambertDigits.Resonance.ProfileSites
import LambertDigits.MultiValue.Model.Exponential.FullRowsIdentity

/-! # Reading the exact-height tower in the original rows -/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Resonance.Lattice
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Digits.Foundation.PoissonCells

variable {q r t : ℕ} {d : MultiValueData (fun _ : Fin 1 => q ^ t)}

theorem single_term (hq : 0 < q) (ψ : ℕ → ℤ) (V z : Fin 1 → ℕ) (j : ℕ) :
    pureValue d 0 ψ V z / ((q ^ r : ℕ) : ℝ) ^ j =
      (d.coeff 1 : ℝ) * ((q : ℝ) ^ ((t : ℝ) * ((z 0 : ℝ) + V 0) - (j : ℝ) * r) *
        ψ (z 0 + V 0)) := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [pureValue, Fin.prod_univ_one, Real.rpow_sub hp, mul_comm (j : ℝ),
    ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul, Real.rpow_natCast, Real.rpow_natCast,
    Nat.cast_pow, Nat.cast_pow, pow_mul, pow_mul]
  ring

namespace Grid

variable (P : Grid) (C : ModelData d) (Y s : ℕ)
  (W : C.Dilation Y → ↥(Ioc 0 (C.J Y)) → PaperRestRecord 1 (C.D Y))
  (center : Fin 1 → ℤ) (ψ : ℕ → ℤ) (n : ℕ) (x : C.Source Y)

local notation "A" => P.Member C Y s W center
local notation "K" => P.Cell (C.D Y) (C.L Y)
local notation "U" => P.strip C Y s W center
local notation "T" => P.cards C Y s W center
local notation "loc" => P.location C Y s W center

def response : CardResponse A :=
  fun c a u => (q : ℝ) ^ (U c).size (T x c a) *
    ((ψ ((U c).arg (T x c a) u) : ℝ) - ψ n)

def fixedTerm (v : TowerCard A) : ℝ :=
  (q : ℝ) ^ (U v.1).size (T x v.1 v.2) * ψ n

variable (F : SiteFunction C) (w : C.Remainder Y s)

def excluded (B : ℕ) (l : C.Dilation Y) : ℝ :=
  ∑ j : {j : ↥(Ioc 0 (C.J Y)) // C.site Y s l j ∉ cellSiteMask A loc},
    F Y s w l j.val (fun b => x (C.site Y s l j.val, b)) / (B : ℝ) ^ (j.val : ℕ)

def outer (B : ℕ) (l : C.Dilation Y) : ℝ :=
  P.excluded C Y s W center x F w B l / (d.coeff 1 : ℝ) +
    ∑ v ∈ towerRowCards A Prod.fst l, P.fixedTerm C Y s W center ψ n x v

local notation "R" => P.response C Y s W center ψ n x
local notation "D" => P.fixedTerm C Y s W center ψ n x

theorem row_identity (h : P.Valid) (hq : 0 < q) (hr : P.r = r) (ht : P.t = t)
    (hF : ∀ l j z, Clean (W l j) l → F Y s w l j z =
      pureValue d 0 ψ (W l j).outsideClassCount z)
    (y : C.Source Y) (σ : CellPermutations A)
    (hout : (P.raw C Y s W center y).2 = (P.raw C Y s W center x).2)
    (hcard : ∀ c u, T y c (σ c u) = T x c u) (l : C.Dilation Y) :
    modelSum C F (q ^ r) Y s w y l =
      rowValue A Prod.fst R (P.outer C Y s W center ψ n x F w (q ^ r))
        (fun _ => d.coeff 1) σ l := by
  let G := P.readGeometry C Y s W center h.hH
  let f := fun j : ↥(Ioc 0 (C.J Y)) =>
    F Y s w l j (fun b => y (C.site Y s l j, b)) / ((q ^ r : ℕ) : ℝ) ^ (j : ℕ)
  let γ : ℝ := d.coeff 1
  have hg : γ ≠ 0 := by unfold γ; exact_mod_cast d.coeff_one_ne_zero
  have hrest : (∑ j : {j : ↥(Ioc 0 (C.J Y)) // G.site l j ∉ cellSiteMask A G.loc},
      f j.val) = P.excluded C Y s W center x F w (q ^ r) l := by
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
        (fun b => y (C.site Y s l j, b)) / ((q ^ r : ℕ) : ℝ) ^ (j : ℕ)
      rw [← he, hF _ _ _ hm, single_term hq]
      have hz : (U c).arg (T y c (σ c u)) (σ c u) =
          z 0 + (W c.1 j).outsideClassCount 0 := by
        simp only [Strip.arg, Strip.count, cards, cardCounts_cardOfCounts]
        rfl
      have hs := (U c).actual_size (σ c u) z
      change (U c).size (T y c (σ c u)) =
        (P.t : ℝ) * ((z 0 : ℝ) + (W c.1 j).outsideClassCount 0) - (j : ℕ) * (P.r : ℝ) at hs
      rw [hr, ht] at hs
      simp only [fixedTerm, response, ← hcard, hs, hz]
      change γ * (_ + _) = γ * ((q : ℝ) ^
        ((t : ℝ) * ((z 0 : ℝ) + (W c.1 j).outsideClassCount 0) - (j : ℕ) * (r : ℝ)) *
          ψ (z 0 + (W c.1 j).outsideClassCount 0))
      ring
  change (∑ j, f j) = _
  rw [G.row_sum_partition l, hmembers, hrest, sum_add_distrib]
  unfold rowValue outer
  change γ * (_ + _) + _ = γ * (_ / γ + _ + _)
  rw [mul_add, mul_add, mul_add, mul_div_cancel₀ _ hg]
  ring

end Grid
end LambertDigits.Resonance.Lattice
