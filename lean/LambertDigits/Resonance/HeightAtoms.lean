import LambertDigits.Resonance.HeightRows
import LambertDigits.Resonance.HeightBudget
import LambertDigits.MultiValue.Model.Exponential.RawMarginalization

/-! # The word atom on a recorded exact-height fiber -/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Resonance.Lattice.Grid
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Profiles.Adaptive

variable {q r t : ℕ} {d : MultiValueData (fun _ : Fin 1 => q ^ t)}
  (P : Grid) (C : ModelData d) (Y s : ℕ)
  (W : C.Dilation Y → ↥(Ioc 0 (C.J Y)) → PaperRestRecord 1 (C.D Y))
  (center : Fin 1 → ℤ) {ψ : ℕ → ℤ} {N n : ℕ} {w Γ : ℝ} {m : ℕ → ℝ}
  (x : C.Source Y)

local notation "A" => P.Member C Y s W center
local notation "U" => P.strip C Y s W center
local notation "T" => P.cards C Y s W center x
local notation "R" => P.response C Y s W center ψ n x
local notation "γ" => (d.coeff 1 : ℝ)
local notation "M" => fullCellAssignmentProduct A (C.mean Y) (fun c => Strip.offset (U c)) T

theorem finite_atom (hB : 0 < q ^ r)
    (h : P.Regular (C.mean Y 0) (center 0))
    (ho : Origin P (C.mean Y 0) (center 0) n N w)
    (hb : P.Budget q (q ^ r) (C.J Y) (C.L Y) γ Γ (m n) (C.theta Y))
    (hp : ProfileClass ψ N w Γ m) (hm : MonotoneOn ψ (Set.Ici N))
    (out : C.Dilation Y → ℝ) (word : JointWordAlphabet (q ^ r) (C.L Y) (C.D Y))
    (htotal : 0 < ∑ σ : CellPermutations A, M σ) :
    (∑ σ ∈ univ.filter (wordTarget A hB (C.L Y) Prod.fst R out (fun _ => γ) word), M σ) /
      (∑ σ : CellPermutations A, M σ) ≤
      Real.exp (-C.score Y (P.pivots C Y s W center h.valid x)) := by
  let S := P.selection C Y s W center h.valid x
  have heq : (C.theta Y) ^ S.ordered.length =
      Real.exp (-C.score Y (P.pivots C Y s W center h.valid x)) := by
    have he : (∑ l : C.Dilation Y, ((P.pivots C Y s W center h.valid x l : ℕ) : ℝ)) =
        (S.ordered.length : ℝ) := by
      rw [← Nat.cast_sum, ← P.selection_length C Y s W center h.valid x]
    rw [ModelData.score, he, one_div, Real.log_inv, mul_neg, neg_neg,
      Real.exp_nat_mul, Real.exp_log hb.hθ]
  rw [← heq]
  have hc := P.in_band C Y s W center h.valid x
  have hu := P.strip_regular C Y s W center h
  have hz := P.selection_bounds C Y s W center h.valid x
  refine selectedProbability S Prod.fst hB (C.L Y) R out (fun _ => γ) word
    (fun c i a => fullCardWeight (C.mean Y) ((U c).offset i) (T c a))
    (fun _ _ _ => fullCardWeight_nonneg (C.mean_nonneg Y) _ _) htotal
    (C.theta Y) hb.hθ.le ?_ hb.hq hb.cap (fun _ => dvd_mul_right _ _) ?_
    (C.J Y) ?_ (fun _ => by exact_mod_cast d.coeff_one_ne_zero)
    (fun i => hb.short (hz i).2) ?_ (P.places q Γ (m n)) hb.places_nonneg ?_
    (fun _ => h.valid.hτ) (fun _ => hb.cost)
  · intro c a b ha hb' i j
    exact Strip.weight_pair (hu c) (hc c a ha) (hc c b hb') _ rfl i j
  · intro c c' hl he
    apply Prod.ext hl
    apply Subtype.ext
    exact mul_left_cancel₀ (show (P.H : ℤ) ≠ 0 by exact_mod_cast h.valid.hH.ne') he
  · intro i
    let G := P.readGeometry C Y s W center h.valid.hH
    exact (card_le_card inter_subset_left).trans (G.rowCards_card_le (S.ordered.get i).1.1)
  · intro c a ha u
    have he := Strip.excess (hu c) ho hp hm (hc c a ha) u
    have hsc := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) q) ((U c).size (T c a))
    exact ⟨mul_nonneg hsc he.1, mul_le_mul_of_nonneg_left he.2 hsc⟩
  · intro i z
    let c := (S.ordered.get i).1
    let a := (S.ordered.get i).2
    have ha := hc c a (S.free_size_bounds i (S.current_not_opened i))
    refine scaledProfileCount hp ho.start hb.hs _ (Strip.arg_injective (hu c) ha)
      ?_ _ (ref := ψ n) (scale := (q : ℝ) ^ S.sizeOf (S.ordered.get i))
      (Real.rpow_pos_of_pos (by linarith [hb.hq]) _) (fun _ => rfl)
      (hb.width_le (hz i).1) hb.span_nonneg z
    intro u
    have hr := Strip.range_arg (hu c) ha u
    exact ⟨by exact_mod_cast ho.left.trans hr.1,
      hr.2.trans (ho.right.trans (add_le_add_right ho.width _))⟩

variable (F : SiteFunction C) (b : C.Remainder Y s)

theorem marginal_atom (hB : 0 < q ^ r) (hq : 0 < q) (hr : P.r = r) (ht : P.t = t)
    (h : P.Regular (C.mean Y 0) (center 0))
    (ho : Origin P (C.mean Y 0) (center 0) n N w)
    (hb : P.Budget q (q ^ r) (C.J Y) (C.L Y) γ Γ (m n) (C.theta Y))
    (hp : ProfileClass ψ N w Γ m) (hm : MonotoneOn ψ (Set.Ici N))
    (hF : ∀ l j z, Clean (W l j) l → F Y s b l j z =
      pureValue d 0 ψ (W l j).outsideClassCount z)
    (word : JointWordAlphabet (q ^ r) (C.L Y) (C.D Y)) (e : C.PivotRecord Y) :
    weightedEventMass (C.reference Y)
      {y | modelCode C F hB Y s b y = word ∧ P.pivots C Y s W center h.valid y = e} ≤
    weightedEventMass (C.reference Y)
      {y | P.pivots C Y s W center h.valid y = e} * Real.exp (-C.score Y e) := by
  apply raw_fiber_marginal_le (C.reference_hasSum Y).summable
    (P.raw C Y s W center) (modelCode C F hB Y s b)
    (P.pivots C Y s W center h.valid)
    (fun _ _ he => P.pivots_eq C Y s W center h.valid he)
    (fun e => Real.exp (-C.score Y e)) word _ e
  intro x
  let loc := P.location C Y s W center
  have hl := P.location_injective C Y s W center h.valid.hH
  let offset := fun c => (U c).offset
  let outside := (P.raw C Y s W center x).2
  let out := P.outer C Y s W center ψ n x F b (q ^ r)
  let code := fun (σ : CellPermutations A) l =>
    wordCodeFin hB (C.L Y) (rowValue A Prod.fst (P.response C Y s W center ψ n x) out (fun _ => γ) σ l)
  refine fullCardFiber_joint_le_of_supported_probability A (C.mean_nonneg Y) loc hl
    offset (P.cards C Y s W center x) outside (modelCode C F hB Y s b) code ?_ word
    (Real.exp (-C.score Y (P.pivots C Y s W center h.valid x))) ?_
  · intro σ hσ
    funext l
    unfold modelCode code
    congr 1
    apply P.row_identity C Y s W center ψ n x F b h.valid hq hr ht hF
    · exact insertCellCounts_outside _ _ (fullCellLoc_injective A loc hl) _ outside
    · intro c u
      have he := fullCellInsert_card_of_weight_ne_zero A (C.mean Y) loc hl
        offset (P.cards C Y s W center x) outside σ hσ c (σ c u)
      rw [Equiv.symm_apply_apply] at he
      exact he
  · intro hpos
    have he : (fun σ => code σ = word) =
        wordTarget A hB (C.L Y) Prod.fst (P.response C Y s W center ψ n x) out (fun _ => γ) word := by
      funext σ
      exact propext funext_iff
    rw [Finset.filter_congr (s := (univ : Finset (CellPermutations A)))
      (fun σ _ => Iff.of_eq (congrFun he σ))]
    exact P.finite_atom C Y s W center x hB h ho hb hp hm out word hpos

end LambertDigits.Resonance.Lattice.Grid
