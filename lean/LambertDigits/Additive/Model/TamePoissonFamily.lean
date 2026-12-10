import LambertDigits.Additive.Model.TameModelStart
import LambertDigits.Poisson.Hits.MomentsPlusWindow

/-!
# A total model family and actual half-word windows for f

Small scales are made total by an empty field. Once the actual coupling
exists, the family is by definition the unchanged f-field with all
initial weights. The existing general plus-window framework accepts
the actual height f(A_t/d).
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped Topology BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

abbrev poissonField (C : ℕ) (Y : ℝ) :=
  LambertDigits.Arithmetic.Model.ReadField (Fin (Q Y)) (TameParameters.J C Y (1 / 2)) (k C Y)

def isPoissonModel (f : ℕ → ℕ) (C : ℕ) (Y : ℝ) (F : poissonField C Y) : Prop :=
  ∃ K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s,
    F = modelField f C Y (1 / 2) (goodClass C Y) K

def poissonZeroField (C : ℕ) (Y : ℝ) : poissonField C Y where
  π := initialWeight Y
  admissible := fun _ _ => {∅}
  P := fun _ x => if x = (fun _ => ∅) then 1 else 0
  q := fun _ _ z => if z = ∅ then 1 else 0
  π_nonneg := initial_weight_nonneg Y
  π_sum := initial_weight_sum Y
  P_nonneg := by intro s x; split_ifs <;> norm_num
  P_sum := by intro s; simp
  pAdmissible := by
    intro s x hx i
    by_cases h : x = (fun _ => ∅)
    · rw [h]; simp
    · simp [h] at hx
  q_nonneg := by intro s i z; split_ifs <;> norm_num
  q_sum := by intro s i; simp
  qAdmissible := by
    intro s i z hz
    simp only [mem_singleton] at hz
    simp [hz]
  P_ll_q := by
    intro s x hx i
    by_cases h : x = (fun _ => ∅)
    · rw [h]; simp
    · simp [h] at hx

def poissonModelFamily (f : ℕ → ℕ) (C : ℕ) (Y : ℝ) : poissonField C Y :=
  if h : Nonempty (∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s) then
    modelField f C Y (1 / 2) (goodClass C Y) (Classical.choice h)
  else poissonZeroField C Y

theorem poisson_model_family_eventually (f : ℕ → ℕ) (C : ℕ) :
    ∀ᶠ Y : ℝ in atTop, isPoissonModel f C Y (poissonModelFamily f C Y) := by
  obtain ⟨Y0, _, hY0⟩ := TameParameters.model_coupling_threshold C
  filter_upwards [eventually_ge_atTop Y0] with Y hY
  have h : Nonempty (∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s) :=
    ⟨fun s => Classical.choice (hY0 Y hY s)⟩
  refine ⟨Classical.choice h, ?_⟩
  simp only [poissonModelFamily, dif_pos h]

theorem poisson_incidence_cell_ratio (C : ℕ) :
    Tendsto (fun Y => (TameParameters.I C Y (1 / 2) : ℝ) /
      TameParameters.J C Y (1 / 2)) atTop (𝓝 1) :=
  TameParameters.I_div_J_tendsto C (by norm_num) (by norm_num)

theorem poisson_cell_pos (C : ℕ) :
    ∀ᶠ Y : ℝ in atTop, 0 < TameParameters.J C Y (1 / 2) := by
  filter_upwards [TameParameters.eventually_x0_lt_ell C] with Y hm
  exact TameParameters.J_pos C Y (by norm_num) (by norm_num) hm

theorem poisson_window_width_eventually (C R : ℕ) :
    ∀ᶠ Y : ℝ in atTop, 2 * R ≤ ell Y - TameParameters.x0 C Y := by
  have hr := (tendsto_order.mp (TameParameters.x0_div_ell_tendsto C)).2
    (1 / 2) (by norm_num)
  filter_upwards [ell_tendsto.eventually_ge_atTop (4 * R + 1), hr] with Y he hrY
  have hepos : (0 : ℝ) < ell Y := by exact_mod_cast (show 0 < ell Y by omega)
  have hx : (TameParameters.x0 C Y : ℝ) < (1 / 2 : ℝ) * ell Y :=
    (div_lt_iff₀ hepos).mp hrY
  have heR : (4 * R + 1 : ℝ) ≤ ell Y := by exact_mod_cast he
  have hsum : TameParameters.x0 C Y + 2 * R ≤ ell Y := by
    exact_mod_cast (show (TameParameters.x0 C Y : ℝ) + 2 * R ≤ ell Y by nlinarith)
  omega

def modelWindowScheme (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (R : ℕ) (hR : 0 < R)
    (hbreit : 2 * R ≤ ell Y - TameParameters.x0 C Y)
    (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s) :
    LambertDigits.Probability.WindowScheme (arithToKernel (modelField f C Y η gut K)) R (1 / 2) R :=
  plusWindowScheme (words Y η) (TameParameters.x0 C Y) (ell Y) R
    (TameParameters.LPrime C Y) (k C Y) hR hbreit
    (fun _ hd => dilations_pos hd) Fin.val (kappa f Y) (retained Y gut)
    (arithToKernel (modelField f C Y η gut K)) (fun _ _ => rfl)

theorem kernel_window_scheme_eventually (f : ℕ → ℕ) (C : ℕ)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y : ℝ, poissonField C Y)
    (hF : ∀ᶠ Y in l, isPoissonModel f C Y (F Y)) (R : ℕ) (hR : 0 < R) :
    ∀ᶠ Y in l, ∃ W : LambertDigits.Probability.WindowScheme (arithToKernel (F Y)) R (1 / 2) R,
      W.window = fun _ => windowFamily (words Y (1 / 2))
        (TameParameters.x0 C Y) (ell Y) R := by
  filter_upwards [hF, (poisson_window_width_eventually C R).filter_mono hl]
    with Y hFY hbreit
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  refine ⟨modelWindowScheme f C Y (1 / 2) R hR hbreit (goodClass C Y) K, ?_⟩
  rfl

#print axioms poisson_model_family_eventually
#print axioms modelWindowScheme
#print axioms kernel_window_scheme_eventually

end LambertDigits.Additive.Model.TameModel
