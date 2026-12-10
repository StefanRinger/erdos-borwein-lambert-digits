import LambertDigits.Resonance.LinearPlaces
import LambertDigits.Resonance.LinearTower

/-! # The selected word probability for a marked linear count -/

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
  (x : C.Source Y) {B : ℕ} {κ c₀ : ℝ}

local notation "S" => selection C Y s w P x
local notation "Sites" => C.ActualCellSites Y s w P
local notation "T" => C.actualFullCard Y s w P x
local notation "R" => D (C.mean Y 0) (P.center 0)
local notation "U" => P.rhoMax (fun _ : Fin 2 => (2 : ℕ))
local notation "E" => error (C.mean Y 0) P.L0

variable (V : ∀ c : C.ActualCell Y P, C.ActualCellSites Y s w P c → ℕ)

def position (c : C.ActualCell Y P) (u : Sites c) : ℤ :=
  siteOffset P.angle (P.center P.pivot) (u.val : ℕ)

local notation "mass" => fullCellAssignmentProduct Sites (C.mean Y) (position C Y s w P) (T)
local notation "cost" => (2 * R * U)

theorem gap (K : Budget C B Y P κ c₀) (hH : 0 < P.H)
    (i : Fin (S).ordered.length) :
    (2 : ℝ) ^ (S).sizeOf ((S).ordered.get i) * cost +
        (S).hiddenBound 2 cost (C.J Y) i <
        1 / |(d.coeff 1 : ℝ)| - (1 / (B : ℝ) ^ C.L Y) / |(d.coeff 1 : ℝ)| := by
  have hp := Real.rpow_le_rpow_of_exponent_le (C.pivotValue_one_lt P).le
    (selection_bounds C Y s w P x hH i).2
  have ht : 0 ≤ 1 + P.tailFactor 2 (C.J Y) :=
    add_nonneg zero_le_one (P.tailFactor_nonneg (by norm_num) _)
  have hR := K.one_le_D
  have hU : 0 ≤ U := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < (2 : ℕ)) _).le
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (show 0 ≤ cost from
      mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hR)) hU)) ht
  apply lt_of_le_of_lt _ K.linear_gap
  simpa only [Nat.cast_ofNat, RealCellSelection.hiddenBound, RealCellSelection.tailFactor,
    SelectionParameters.tailFactor, mul_add, mul_one, mul_comm (2 ^ (S).sizeOf ((S).ordered.get i) : ℝ)]
    using! hm

theorem comparison (K : Budget C B Y P κ c₀) (c : C.ActualCell Y P)
    (u : Sites c) (s₀ : Finset (Sites c)) (τ : Equiv.Perm (Sites c)) (hu : u ∉ s₀)
    (hm : ∀ a, a ∉ s₀ → a ∈ (S).members c)
    (hb : ∀ a, a ∉ s₀ → inBand (S) c a) :
    fixedCardComparison s₀ τ u
      (fun i a => fullCardWeight (C.mean Y) (position C Y s w P c i) (T c a))
      (Real.exp (5 * (P.L0 : ℝ))) := by
  have hL : (16 : ℝ) ≤ P.L0 := by exact_mod_cast K.radius_large
  have hμ : 0 < C.mean Y P.pivot := by nlinarith [K.height_square, K.height_large]
  refine fixedCardComparison_full_of_multi_cell (theta := P.theta) (α := P.angle)
    (b := ((S).base c : ℝ)) P.center (C.mean_nonneg Y) hμ K.height_large hL
    K.height_square K.pivot_bulk (fun i : Sites c => ((i.val : ℕ) : ℤ)) (T c)
    s₀ τ u hu (fun i _ => site_window C Y s w P x c i) ?_ hb
  intro a ha
  exact (show eligible C Y P (T c a) from (mem_filter.mp (hm a ha)).2).1

theorem finite_atom (hB : 0 < B) (K : Budget C B Y P κ c₀)
    (hV : ∀ c u, |(V c u : ℝ) - (P.center 0 : ℝ)| ≤ P.L0)
    (out : C.Dilation Y → ℝ) (word : JointWordAlphabet B (C.L Y) (C.D Y))
    (htotal : 0 < ∑ σ : CellPermutations Sites, mass σ) :
    (∑ σ ∈ univ.filter (wordTarget Sites hB (C.L Y) Prod.fst
      (response C Y s w P x V) out (fun _ => d.coeff 1) word), mass σ) /
      (∑ σ : CellPermutations Sites, mass σ) ≤
      Real.exp (-C.score Y (pivots C Y s w P x)) := by
  have hH : 0 < P.H := by
    exact_mod_cast (by linarith [K.height_large] : (0 : ℝ) < P.H)
  have hU : 0 ≤ U := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < (2 : ℕ)) _).le
  rw [← pivotScore_pow C Y s w P x K.probability_pos]
  refine probability S Prod.fst hB (C.L Y) (response C Y s w P x V) out
    (fun _ => d.coeff 1) word
    (fun c u a => fullCardWeight (C.mean Y) (position C Y s w P c u) (T c a))
    (fun _ _ _ => fullCardWeight_nonneg (C.mean_nonneg Y) _ _) htotal (C.theta Y)
    K.probability_pos.le ?_ (by norm_num : (1 : ℝ) < 2)
    (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans K.one_le_D)) hU)
    (fun _ => dvd_mul_right _ _) (C.actualCardSelection_base_injective Y s w P x hH)
    (C.J Y) ?_ (fun _ => by exact_mod_cast d.coeff_one_ne_zero)
    (gap C Y s w P x K hH) (bounds C Y s w P x V K hV)
    (count C Y P κ) ?_ (places C Y s w P x V K hV hB hH)
    (fun _ => K.threshold_pos) K.budget_bound
  · intro i τ
    exact comparison C Y s w P x K _ _ _ τ ((S).current_not_opened i)
      (fun a ha => (S).free_mem i ha) (fun a ha => (S).free_size_bounds i ha)
  · intro i
    let G := C.actualCellReadGeometry Y s w P hH
    exact (card_le_card inter_subset_left).trans (G.rowCards_card_le ((S).ordered.get i).1.1)
  · intro c
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _)

end LambertDigits.Resonance.Lattice.Linear
