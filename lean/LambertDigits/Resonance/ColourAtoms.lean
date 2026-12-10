import LambertDigits.Resonance.ColourRows
import LambertDigits.Resonance.ColourWeights
import LambertDigits.MultiValue.Model.Exponential.RawMarginalization

/-! # The word atom on a recorded exact-height fiber -/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Resonance.Lattice.Grid
open Colour
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Profiles.Adaptive

variable {r : ℕ} {d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))}
  (P : Grid) (C : ModelData d) (Y s : ℕ)
  (W : C.Dilation Y → ↥(Ioc 0 (C.J Y)) → PaperRestRecord 2 (C.D Y))
  (center : Fin 2 → ℤ)
  (x : C.Source Y)

local notation "A" => P.Member C Y s W center
local notation "U" => P.band C Y s W center
local notation "T" => P.colourCards C Y s W center x
local notation "R" => P.colourResponse C Y s W center x
local notation "γ" => (d.coeff 1 : ℝ)
local notation "M" => fullCellAssignmentProduct A (C.mean Y) (fun c => Band.offset (U c)) T

theorem colour_finite_atom (hB : 0 < 2 ^ r)
    (h : P.Valid)
    (hu : ∀ c, (U c).Regular (C.mean Y 0 + C.mean Y 1) (C.mean Y 1) (center 0) (center 1))
    (hb : P.Budget 2 (2 ^ r) (C.J Y) (C.L Y) γ 2 1 (C.theta Y))
    (hspace : (P.L₀ : ℝ) ≤ P.H * (2 : ℝ) ^ (-P.k))
    (out : C.Dilation Y → ℝ) (word : JointWordAlphabet (2 ^ r) (C.L Y) (C.D Y))
    (htotal : 0 < ∑ σ : CellPermutations A, M σ) :
    (∑ σ ∈ univ.filter (wordTarget A hB (C.L Y) Prod.fst R out (fun _ => γ) word), M σ) /
      (∑ σ : CellPermutations A, M σ) ≤
      Real.exp (-C.score Y (P.colourPivots C Y s W center h x)) := by
  let S := P.colourSelection C Y s W center h x
  have heq : (C.theta Y) ^ S.ordered.length =
      Real.exp (-C.score Y (P.colourPivots C Y s W center h x)) := by
    have he : (∑ l : C.Dilation Y, ((P.colourPivots C Y s W center h x l : ℕ) : ℝ)) =
        (S.ordered.length : ℝ) := by
      rw [← Nat.cast_sum, ← P.colourSelection_length C Y s W center h x]
    rw [ModelData.score, he, one_div, Real.log_inv, mul_neg, neg_neg,
      Real.exp_nat_mul, Real.exp_log hb.hθ]
  rw [← heq]
  have hc := P.in_colour_band C Y s W center h x
  have hz := P.colourSelection_bounds C Y s W center h x
  refine selectedProbability S Prod.fst hB (C.L Y) R out (fun _ => γ) word
    (fun c i a => fullCardWeight (C.mean Y) ((U c).offset i) (T c a))
    (fun _ _ _ => fullCardWeight_nonneg (C.mean_nonneg Y) _ _) htotal
    (C.theta Y) hb.hθ.le ?_ hb.hq hb.cap (fun _ => dvd_mul_right _ _) ?_
    (C.J Y) ?_ (fun _ => by exact_mod_cast d.coeff_one_ne_zero)
    (fun i => hb.short (hz i).2) ?_ (P.places 2 2 1) hb.places_nonneg ?_
    (fun _ => h.hτ) (fun _ => hb.cost)
  · intro c a b ha hb' i j
    exact Band.weight_pair (hu c) (hc c a ha) (hc c b hb') _ (by ring) (C.mean_nonneg Y 1) i j
  · intro c c' hl he
    apply Prod.ext hl
    apply Subtype.ext
    exact mul_left_cancel₀ (show (P.H : ℤ) ≠ 0 by exact_mod_cast h.hH.ne') he
  · intro i
    let G := P.readGeometry C Y s W center h.hH
    exact (card_le_card inter_subset_left).trans (G.rowCards_card_le (S.ordered.get i).1.1)
  · intro c a ha u
    have he := Band.excess_bound (hu c) (T c a) u
    have hsc := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (trueSize (T c a))
    change 0 ≤ _ ∧ _ ≤ (2 : ℝ) ^ (U c).size (C.mean Y 0 + C.mean Y 1) (C.mean Y 1)
      (T c a) * envelope P 2 1
    rw [Band.size_eq (hc c a ha)]
    exact ⟨mul_nonneg hsc he.1, mul_le_mul_of_nonneg_left he.2 hsc⟩
  · intro i z
    let c := (S.ordered.get i).1
    let a := (S.ordered.get i).2
    have ha := hc c a (S.free_size_bounds i (S.current_not_opened i))
    have he : S.sizeOf (S.ordered.get i) = trueSize (T c a) := Band.size_eq ha
    have hw := hb.width_le (hz i).1
    conv_rhs at hw => rw [he]
    exact Band.places (hu c) hspace (T c a)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) hw z

variable (F : SiteFunction C) (b : C.Remainder Y s)

theorem colour_marginal_atom (hB : 0 < 2 ^ r) (hr : P.r = r)
    (h : P.Valid)
    (hu : ∀ c, (U c).Regular (C.mean Y 0 + C.mean Y 1) (C.mean Y 1) (center 0) (center 1))
    (hb : P.Budget 2 (2 ^ r) (C.J Y) (C.L Y) γ 2 1 (C.theta Y))
    (hspace : (P.L₀ : ℝ) ≤ P.H * (2 : ℝ) ^ (-P.k))
    (hF : ∀ l j z, Clean (W l j) l → F Y s b l j z =
      pureValue d 0 (fun n => (n : ℤ)) (W l j).outsideClassCount z)
    (word : JointWordAlphabet (2 ^ r) (C.L Y) (C.D Y)) (e : C.PivotRecord Y) :
    weightedEventMass (C.reference Y)
      {y | modelCode C F hB Y s b y = word ∧ P.colourPivots C Y s W center h y = e} ≤
    weightedEventMass (C.reference Y)
      {y | P.colourPivots C Y s W center h y = e} * Real.exp (-C.score Y e) := by
  apply raw_fiber_marginal_le (C.reference_hasSum Y).summable
    (P.colourRaw C Y s W center) (modelCode C F hB Y s b)
    (P.colourPivots C Y s W center h)
    (fun _ _ he => P.colourPivots_eq C Y s W center h he)
    (fun e => Real.exp (-C.score Y e)) word _ e
  intro x
  let loc := P.location C Y s W center
  have hl := P.location_injective C Y s W center h.hH
  let offset := fun c => (U c).offset
  let outside := (P.colourRaw C Y s W center x).2
  let out := P.colourOuter C Y s W center x F b (2 ^ r)
  let code := fun (σ : CellPermutations A) l =>
    wordCodeFin hB (C.L Y) (rowValue A Prod.fst (P.colourResponse C Y s W center x) out (fun _ => γ) σ l)
  refine fullCardFiber_joint_le_of_supported_probability A (C.mean_nonneg Y) loc hl
    offset (P.colourCards C Y s W center x) outside (modelCode C F hB Y s b) code ?_ word
    (Real.exp (-C.score Y (P.colourPivots C Y s W center h x))) ?_
  · intro σ hσ
    funext l
    unfold modelCode code
    congr 1
    apply P.colour_row_identity C Y s W center x F b h hr hF
    · exact insertCellCounts_outside _ _ (fullCellLoc_injective A loc hl) _ outside
    · intro c u
      have he := fullCellInsert_card_of_weight_ne_zero A (C.mean Y) loc hl
        offset (P.colourCards C Y s W center x) outside σ hσ c (σ c u)
      rw [Equiv.symm_apply_apply] at he
      exact he
  · intro hpos
    have he : (fun σ => code σ = word) =
        wordTarget A hB (C.L Y) Prod.fst (P.colourResponse C Y s W center x) out (fun _ => γ) word := by
      funext σ
      exact propext funext_iff
    rw [Finset.filter_congr (s := (univ : Finset (CellPermutations A)))
      (fun σ _ => Iff.of_eq (congrFun he σ))]
    exact P.colour_finite_atom C Y s W center x hB h hu hb hspace out word hpos

end LambertDigits.Resonance.Lattice.Grid
