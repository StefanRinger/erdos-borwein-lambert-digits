import LambertDigits.Resonance.LinearProbability
import LambertDigits.Resonance.LinearRows
import LambertDigits.MultiValue.Model.Exponential.RawMarginalization

/-! # From conditional assignments to the marginal word atom -/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Profiles.Adaptive

variable {d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))}
  (C : ModelData d) (Y s : ℕ) (w : C.Remainder Y s) (P : SelectionParameters 2)
  {B : ℕ} {κ c₀ : ℝ}


local notation "Sites" => C.ActualCellSites Y s w P
variable (V : ∀ c : C.ActualCell Y P, C.ActualCellSites Y s w P c → ℕ)

theorem marginal (F : SiteFunction C) (hB : 0 < B) (K : Budget C B Y P κ c₀)
    (hV : ∀ c u, |(V c u : ℝ) - (P.center 0 : ℝ)| ≤ P.L0)
    (hF : ∀ c u z, F Y s w c.1 u.val z =
      ((z 0 : ℝ) + V c u) * (C.coefficient Y s w c.1 u.val * ∏ b, (2 : ℝ) ^ z b))
    (word : JointWordAlphabet B (C.L Y) (C.D Y)) (e : C.PivotRecord Y) :
    weightedEventMass (C.reference Y)
      {y | modelCode C F hB Y s w y = word ∧ pivots C Y s w P y = e} ≤
    weightedEventMass (C.reference Y)
      {y | pivots C Y s w P y = e} * Real.exp (-C.score Y e) := by
  have hH : 0 < P.H := by exact_mod_cast (by linarith [K.height_large] : (0 : ℝ) < P.H)
  apply raw_fiber_marginal_le (C.reference_hasSum Y).summable
    (C.actualRawProtocol Y s w P) (modelCode C F hB Y s w)
    (pivots C Y s w P) (fun _ _ he => pivots_eq C Y s w P he)
    (fun e => Real.exp (-C.score Y e)) word _ e
  intro y
  let loc := C.actualCellLocation Y s w P
  have hl := C.actualCellLocation_injective Y s w P hH
  let offset := position C Y s w P
  let outside := (C.actualRawProtocol Y s w P y).2
  let out := outer C Y s w P y F B
  let g := fun _ : C.Dilation Y => (d.coeff 1 : ℝ)
  let code := fun (σ : CellPermutations Sites) l =>
    wordCodeFin hB (C.L Y) (rowValue Sites Prod.fst (response C Y s w P y V) out g σ l)
  refine fullCardFiber_joint_le_of_supported_probability Sites (C.mean_nonneg Y) loc hl
    offset (C.actualFullCard Y s w P y) outside (modelCode C F hB Y s w) code ?_ word
    (Real.exp (-C.score Y (pivots C Y s w P y))) ?_
  · intro σ hσ
    funext l
    unfold modelCode code
    congr 1
    apply row_identity C Y s w P y V F hH K hF
    · exact insertCellCounts_outside _ _ (fullCellLoc_injective Sites loc hl) _ outside
    · intro c u
      have he := fullCellInsert_card_of_weight_ne_zero Sites (C.mean Y) loc hl
        offset (C.actualFullCard Y s w P y) outside σ hσ c (σ c u)
      rw [Equiv.symm_apply_apply] at he
      exact he
  · intro hpos
    have he : (fun σ => code σ = word) =
        wordTarget Sites hB (C.L Y) Prod.fst (response C Y s w P y V) out g word := by
      funext σ
      exact propext funext_iff
    rw [Finset.filter_congr (s := (univ : Finset (CellPermutations Sites)))
      (fun σ _ => Iff.of_eq (congrFun he σ))]
    exact finite_atom C Y s w P y V hB K hV out word hpos

end LambertDigits.Resonance.Lattice.Linear
