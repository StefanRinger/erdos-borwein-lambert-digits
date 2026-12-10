import LambertDigits.Poisson.Hits.MarksProjectivity
import LambertDigits.Poisson.Hits.VectorSelection
import LambertDigits.Foundations.Canonical.Poisson_Hits.Endpoints

/-!
# Independent choice of mark resolution and fixed integer height shifts

This additional conclusion uses the established projectivity of marks
and a fixed translation of injective integer height patterns.
The original set of scales remains unchanged.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Poisson.Hits
set_option backward.isDefEq.respectTransparency false

/-- The product target depends on the chosen mark resolution and the
selected coordinates; the height itself does not change its intensity. -/
def tauCoordinatesProduct (pi : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ) {r : ℕ}
    (theta : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℝ) : ℂ :=
  ∏ i : Fin r, tauPoissonMarksProduct pi R (theta i)

/-- A marked characteristic-function test at arbitrary natural offsets. -/
def tauCoordinatesTest (R : ℕ) {r : ℕ}
    (theta : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℝ)
    (a : Fin r → ℕ) (m : ℕ) : ℂ :=
  LambertDigits.Digits.Laws.expI (∑ i : Fin r, ∑ gamma : LambertDigits.Digits.Laws.OddResidue R,
    theta i gamma * (LambertDigits.Digits.Laws.hitTau R (a i) gamma m : ℝ))

theorem norm_tau_coordinates_test (R : ℕ) {r : ℕ}
    (theta : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℝ)
    (a : Fin r → ℕ) (m : ℕ) : ‖tauCoordinatesTest R theta a m‖ = 1 :=
  LambertDigits.Digits.Laws.norm_expI _

/-- Finer marks carry the frequency of their coarse class; unselected
heights carry zero. Both steps are purely deterministic. -/
def tauMarksLift (R : ℕ) {r T : ℕ} (e : Fin r ↪ Fin T)
    (theta : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    Fin T → LambertDigits.Digits.Laws.OddResidue T → ℝ :=
  fun j delta => selectionParameter e
    (fun i => tauMarksObservable R (theta i) delta.val.val) j

theorem test_tau_resolution_selection (R T : ℕ) (hR : 1 ≤ R) (hRT : R ≤ T)
    {r : ℕ} (e : Fin r ↪ Fin T)
    (theta : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℝ) (m : ℕ) :
    LambertDigits.Digits.Laws.testTau T (tauMarksLift R e theta) m =
      tauCoordinatesTest R theta (fun i => (e i).val + 1) m := by
  unfold LambertDigits.Digits.Laws.testTau tauCoordinatesTest tauMarksLift
  congr 1
  calc
    _ = ∑ delta : LambertDigits.Digits.Laws.OddResidue T, ∑ j : Fin T,
        selectionParameter e
          (fun i => tauMarksObservable R (theta i) delta.val.val) j *
          (LambertDigits.Digits.Laws.hitTau T (j.val + 1) delta m : ℝ) := sum_comm
    _ = ∑ delta : LambertDigits.Digits.Laws.OddResidue T, ∑ i : Fin r,
        tauMarksObservable R (theta i) delta.val.val *
          (LambertDigits.Digits.Laws.hitTau T ((e i).val + 1) delta m : ℝ) := by
      apply sum_congr rfl
      intro delta _
      exact sum_selection_parameter e _ _
    _ = ∑ i : Fin r, ∑ delta : LambertDigits.Digits.Laws.OddResidue T,
        tauMarksObservable R (theta i) delta.val.val *
          (LambertDigits.Digits.Laws.hitTau T ((e i).val + 1) delta m : ℝ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      exact tau_hits_frequencies_coarsen R T hR hRT ((e i).val + 1) m (theta i)

theorem poisson_tau_resolution_selection {pi : LambertDigits.Digits.Laws.MarkDensity}
    (hpi : LambertDigits.Digits.Laws.marksDensities pi) (R T : ℕ) (hR : 1 ≤ R) (hRT : R ≤ T)
    {r : ℕ} (e : Fin r ↪ Fin T)
    (theta : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    LambertDigits.Digits.Laws.poissonTau pi T (tauMarksLift R e theta) =
      tauCoordinatesProduct pi R theta := by
  unfold LambertDigits.Digits.Laws.poissonTau tauCoordinatesProduct
  calc
    _ = ∏ j ∈ univ.image e, ∏ delta : LambertDigits.Digits.Laws.OddResidue T,
        Complex.exp ((pi T delta : ℂ) *
          (LambertDigits.Digits.Laws.expI (tauMarksLift R e theta j delta) - 1)) := by
      symm
      apply prod_subset (subset_univ _)
      intro j _ hj
      have hz (delta : LambertDigits.Digits.Laws.OddResidue T) :
          tauMarksLift R e theta j delta = 0 :=
        selection_parameter_outside e _ j hj
      simp [hz, LambertDigits.Digits.Laws.expI]
    _ = ∏ i : Fin r, tauPoissonMarksProduct pi T
        (fun delta => tauMarksObservable R (theta i) delta.val.val) := by
      rw [prod_image e.injective.injOn]
      simp only [tauMarksLift, selection_parameter_image, tauPoissonMarksProduct]
    _ = _ := by
      apply prod_congr rfl
      intro i _
      exact tau_poisson_marks_product_coarsen hpi R T hR hRT (theta i)

/-- The existing joint law contains every injective height selection
at every independently chosen coarser mark resolution. -/
theorem hits_tau_resolution_selection {pi : LambertDigits.Digits.Laws.MarkDensity}
    (hpi : LambertDigits.Digits.Laws.marksDensities pi) {Ys : Set ℝ} (h : hitsTauOn pi Ys)
    (R T : ℕ) (hR : 1 ≤ R) (hRT : R ≤ T)
    {r : ℕ} (e : Fin r ↪ Fin T)
    (theta : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean
      (tauCoordinatesTest R theta (fun i => (e i).val + 1)))
      (atTop ⊓ 𝓟 Ys) (𝓝 (tauCoordinatesProduct pi R theta)) := by
  have ht := h T (hR.trans hRT) (tauMarksLift R e theta)
  have he : LambertDigits.Digits.Laws.testTau T (tauMarksLift R e theta) =
      tauCoordinatesTest R theta (fun i => (e i).val + 1) :=
    funext (test_tau_resolution_selection R T hR hRT e theta)
  rwa [he, poisson_tau_resolution_selection hpi R T hR hRT e theta] at ht

/-- The number of consecutive heights and the mark resolution are independent choices. -/
theorem hits_tau_rectangular_window {pi : LambertDigits.Digits.Laws.MarkDensity}
    (hpi : LambertDigits.Digits.Laws.marksDensities pi) {Ys : Set ℝ} (h : hitsTauOn pi Ys)
    (R H : ℕ) (hR : 1 ≤ R)
    (theta : Fin H → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean
      (tauCoordinatesTest R theta (fun i => i.val + 1)))
      (atTop ⊓ 𝓟 Ys) (𝓝 (tauCoordinatesProduct pi R theta)) := by
  let e : Fin H ↪ Fin (max H R) :=
    ⟨fun i => ⟨i.val, i.isLt.trans_le (le_max_left H R)⟩, by
      intro i j hij
      exact Fin.ext (congrArg (fun z : Fin (max H R) => z.val) hij)⟩
  exact hits_tau_resolution_selection hpi h R (max H R) hR (le_max_right H R) e theta

/-- The finitely many initially negative heights are totalized by Int.toNat.
After the fixed positive translation chosen below, all heights are positive. -/
def tauIntegerTest (R : ℕ) {r : ℕ} (rho : Fin r → ℤ)
    (theta : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℝ) (m : ℕ) : ℂ :=
  LambertDigits.Digits.Laws.expI (∑ i : Fin r, ∑ gamma : LambertDigits.Digits.Laws.OddResidue R,
    theta i gamma *
      (LambertDigits.Digits.Laws.hitTau R 0 gamma (((m : ℤ) + rho i).toNat) : ℝ))

theorem norm_tau_integer_test (R : ℕ) {r : ℕ} (rho : Fin r → ℤ)
    (theta : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℝ) (m : ℕ) :
    ‖tauIntegerTest R rho theta m‖ = 1 := LambertDigits.Digits.Laws.norm_expI _

/-- Theorem in the binary case with an independently chosen mark
resolution and arbitrary fixed distinct integer height shifts.
The same set of scales is retained.
-/
theorem hits_tau_integer_valued_heights {pi : LambertDigits.Digits.Laws.MarkDensity}
    (hpi : LambertDigits.Digits.Laws.marksDensities pi) {Ys : Set ℝ} (h : hitsTauOn pi Ys)
    (R : ℕ) (hR : 1 ≤ R) {r : ℕ} (rho : Fin r → ℤ)
    (hrho : Function.Injective rho)
    (theta : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (tauIntegerTest R rho theta))
      (atTop ⊓ 𝓟 Ys) (𝓝 (tauCoordinatesProduct pi R theta)) := by
  obtain ⟨s, H, hH, e, he⟩ := exists_shifted_window_embedding rho hrho
  let T := max H R
  let e' : Fin r ↪ Fin T :=
    ⟨fun i => ⟨(e i).val, (e i).isLt.trans_le (le_max_left H R)⟩, by
      intro i j hij
      exact e.injective (Fin.ext (congrArg (fun z : Fin T => z.val) hij))⟩
  apply scales_limit_of_shift (tauIntegerTest R rho theta)
    (fun m => (norm_tau_integer_test R rho theta m).le) inf_le_left s
  have he' (i : Fin r) : (s : ℤ) + rho i = ((e' i).val : ℤ) + 1 := he i
  have hcount (m : ℕ) (i : Fin r) (gamma : LambertDigits.Digits.Laws.OddResidue R) :
      LambertDigits.Digits.Laws.hitTau R 0 gamma ((((m + s : ℕ) : ℤ) + rho i).toNat) =
        LambertDigits.Digits.Laws.hitTau R ((e' i).val + 1) gamma m := by
    have hheight : ((((m + s : ℕ) : ℤ) + rho i).toNat) =
        m + ((e' i).val + 1) := by
      have := he' i
      omega
    simp only [LambertDigits.Digits.Laws.hitTau, hheight, Nat.add_zero]
  have hf : (fun m => tauIntegerTest R rho theta (m + s)) =
      tauCoordinatesTest R theta (fun i => (e' i).val + 1) := by
    funext m
    simp only [tauIntegerTest, tauCoordinatesTest, hcount]
  rw [hf]
  exact hits_tau_resolution_selection hpi h R T hR (le_max_right H R) e' theta

/-- The extended tests hold simultaneously on a single scale domain. -/
def hitsTauGeneralOn (pi : LambertDigits.Digits.Laws.MarkDensity) (Ys : Set ℝ) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ r : ℕ, ∀ rho : Fin r → ℤ, Function.Injective rho →
    ∀ theta : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℝ,
      Tendsto (LambertDigits.Digits.Laws.scaleMean (tauIntegerTest R rho theta))
        (atTop ⊓ 𝓟 Ys) (𝓝 (tauCoordinatesProduct pi R theta))

theorem hits_tau_general_from_hits_tau {pi : LambertDigits.Digits.Laws.MarkDensity}
    (hpi : LambertDigits.Digits.Laws.marksDensities pi) {Ys : Set ℝ} (h : hitsTauOn pi Ys) :
    hitsTauGeneralOn pi Ys := by
  intro R hR r rho hrho theta
  exact hits_tau_integer_valued_heights hpi h R hR rho hrho theta

/-- Additional excess conclusion; the original witness is retained literally. -/
theorem excess_tau_imp_general_hitting_laws
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hV : LambertDigits.Arithmetic.Model.kernelContractEmpty) (hK : LambertDigits.Arithmetic.Model.kernelContractCollision)
    (hB : LambertDigits.Arithmetic.Model.kernelContractBudget) (hP : LambertDigits.Arithmetic.Model.kernelContractProjection) :
    LambertDigits.Sieve.Shared.hasVanishingTauExcess LambertDigits.Digits.Laws.elementaryMarkDensity →
      ∃ Ys : Set ℝ, LambertDigits.Digits.Laws.LogFullScaleSet Ys ∧
        hitsTauGeneralOn LambertDigits.Digits.Laws.elementaryMarkDensity Ys := by
  rintro ⟨Ys, hYs, hEx⟩
  refine ⟨Ys, hYs, ?_⟩
  exact hits_tau_general_from_hits_tau LambertDigits.Digits.Laws.elementaryMarkDensity_spec
    (hits_tau_on_same_set h26 hV hK hB hP Ys hEx)

#print axioms test_tau_resolution_selection
#print axioms poisson_tau_resolution_selection
#print axioms hits_tau_integer_valued_heights
#print axioms excess_tau_imp_general_hitting_laws

end LambertDigits.Poisson.Hits
