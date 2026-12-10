import LambertDigits.Resonance.LinearResponse
import LambertDigits.Resonance.LinearIntervals

/-! # Absorbing the variable cofactor in the mantissa interval -/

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

def valueAt (c : C.ActualCell Y P) (a u : Sites c) : ℝ :=
  factor (siteOffset P.angle (P.center P.pivot) (u.val : ℕ)) (T c a) (V c u)

theorem site_window (c : C.ActualCell Y P) (u : Sites c) :
    InMultiCell (pivot := P.pivot) P.theta (C.mean Y) P.center P.angle
      ((S).base c) P.H (u.val : ℕ) := by
  have hc := ((C.mem_actualCellMembers Y s w P c.1 c.2 u.val).mp u.property).1
  simpa only [selection, ModelData.actualCardSelection, gridCellLower, Int.cast_mul, Int.cast_natCast]
    using hc

theorem close (K : Budget C B Y P κ c₀) (c : C.ActualCell Y P) (a : Sites c)
    (ha : a ∈ (S).members c) (hb : inBand (S) c a) (u : Sites c)
    (hv : |(V c u : ℝ) - (P.center 0 : ℝ)| ≤ P.L0) :
    |valueAt C Y s w P x V c a u - R| ≤ E * R := by
  have hd : eligible C Y P (T c a) := (mem_filter.mp ha).2
  exact factor_deviation (by linarith [K.height_large] : (1 : ℝ) ≤ P.H)
    K.height_square K.one_le_mean K.mean_le_D
    (site_window C Y s w P x c u) hd.1 hd.2 hb hv

theorem bounds (K : Budget C B Y P κ c₀)
    (hV : ∀ c u, |(V c u : ℝ) - (P.center 0 : ℝ)| ≤ P.L0)
    (c : C.ActualCell Y P) (a : Sites c) (ha : a ∈ (S).members c)
    (hb : inBand (S) c a) (u : Sites c) :
    0 ≤ response C Y s w P x V c a u ∧
      response C Y s w P x V c a u ≤ (2 : ℝ) ^ (S).size c a * (2 * R * U) := by
  have hf := factor_range (zero_lt_one.trans_le K.one_le_D) K.error_le
    (close C Y s w P x V K c a ha hb u (hV c u))
  have hr := (C.actualMemberMantissa_pos Y s w P c u).le
  have hu := (C.actualMemberMantissa_bounds Y s w P K.theta_nonneg c u).2.le
  unfold response
  refine ⟨mul_nonneg (by positivity) (mul_nonneg hr hf.1), ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm (2 * R)]
  exact mul_le_mul hu hf.2 hf.1 (hr.trans hu)

def length (c : C.ActualCell Y P) : ℕ :=
  cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c.2

def count (κ : ℝ) (c : C.ActualCell Y P) : ℝ :=
  4 * (length C Y P c : ℝ) * cellWidth κ (length C Y P c) *
    ((2 * P.L0 + 1) ^ (2 - 1) : ℕ)

theorem places (K : Budget C B Y P κ c₀)
    (hV : ∀ c u, |(V c u : ℝ) - (P.center 0 : ℝ)| ≤ P.L0)
    (hB : 0 < B) (hH : 0 < P.H) (c : C.ActualCell Y P) (a : Sites c)
    (ha : a ∈ (S).members c) (hb : inBand (S) c a)
    (i : Fin (S).ordered.length) (hi : (S).ordered.get i = ⟨c,a⟩) (z : ℝ) :
    ((univ.filter fun u => response C Y s w P x V c a u ∈ Set.Icc z
      (z + ((1 / (B : ℝ) ^ C.L Y) / |(d.coeff 1 : ℝ)| +
        (S).hiddenBound 2 (2 * R * U) (C.J Y) i))).card : ℝ) ≤ count C Y P κ c := by
  have hlow := (selection_bounds C Y s w P x hH i).1
  rw [hi] at hlow
  have hiota := real_normalized_target_bound (C.pivotValue_one_lt P) (Nat.cast_pos.mpr hB)
    K.base_log (show 0 ≤ 1 / |(d.coeff 1 : ℝ)| by positivity) (C.L Y)
    (iota := (1 / (B : ℝ) ^ C.L Y) / |(d.coeff 1 : ℝ)|) (by ring_nf; exact le_rfl) hlow
  have hw := expanded_width (by positivity) K.one_le_D (by positivity) hiota (K.linear_width c)
  refine interval_count (C.actualMemberMantissa Y s w P c) (valueAt C Y s w P x V c a)
    (A := (2 : ℝ) ^ (S).size c a) (by positivity) (zero_lt_one.trans_le K.one_le_D)
    (fun u => ⟨(C.actualMemberMantissa_pos Y s w P c u).le,
      (C.actualMemberMantissa_bounds Y s w P K.theta_nonneg c u).2.le⟩)
    (fun u => close C Y s w P x V K c a ha hb u (hV c u))
    ?_ (C.actualMemberMantissa_interval_count_le Y s w P K.angle_pos K.theta_nonneg
      K.theta_pivot K.kappa_ge_two K.c_pos K.finite_type c
      (C.pivotValue_one_lt P) (K.window_large c)) z
  unfold RealCellSelection.hiddenBound
  rw [hi]
  simpa only [Nat.cast_ofNat] using! hw

end LambertDigits.Resonance.Lattice.Linear
