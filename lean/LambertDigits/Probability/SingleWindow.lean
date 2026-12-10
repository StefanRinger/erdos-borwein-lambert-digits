import LambertDigits.Probability.WindowCharacteristic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Singleton windows and an explicit nonzero Poisson error. -/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability

/-- An ordered singleton window around the fixed cell. -/
def singleWindow {J : ℕ} (a : Fin J) : Fin 1 → Fin J := fun _ => a

/-- A family of singleton windows deterministically fixed in advance. -/
def singleWindowFamily {J : ℕ} (T : Finset (Fin J)) : Finset (Fin 1 → Fin J) :=
  T.image singleWindow

theorem single_window_injective {J : ℕ} :
    Function.Injective (singleWindow (J := J)) := by
  intro a b h
  exact congrFun h 0

@[simp] theorem single_window_family_card {J : ℕ} (T : Finset (Fin J)) :
    (singleWindowFamily T).card = T.card := by
  exact Finset.card_image_of_injective T single_window_injective

/-- Each cell belongs to at most one such singleton window. -/
theorem single_window_overlap {J : ℕ} (T : Finset (Fin J)) (a : Fin J) :
    ((singleWindowFamily T).filter fun w => ∃ j, w j = a).card ≤ 1 := by
  have hs : (singleWindowFamily T).filter (fun w => ∃ j, w j = a) ⊆
      {singleWindow a} := by
    intro w hw
    obtain ⟨_, j, hj⟩ := Finset.mem_filter.mp hw
    apply Finset.mem_singleton.mpr
    funext l
    have hl : l = j := Subsingleton.elim _ _
    simpa only [hl, singleWindow] using hj
  exact (Finset.card_le_card hs).trans_eq (Finset.card_singleton _)

/-- The density is exactly |T|/J; no fixed positive lower density bound is asserted here. -/
def singleWindowScheme {J k : ℕ} (F : ReadField Unit J k)
    (T : Finset (Fin J)) (hJ : 0 < J) :
    WindowScheme F 1 ((T.card : ℝ) / J) 1 where
  window := fun _ => singleWindowFamily T
  distinct := by intro s w hw a b hab; exact Subsingleton.elim _ _
  density := by
    intro s
    rw [single_window_family_card]
    exact le_of_eq (div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hJ)))
  overlap := by
    intro s a
    exact_mod_cast single_window_overlap T a
  singleHits := by
    intro s i z hz w hw
    exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin 1)

namespace ReadField
variable {J k : ℕ} (F : ReadField Unit J k)

/-- A singleton window hit once with certainty under the actual law
has exactly the characteristic function of the constant value one. -/
theorem single_window_char_one (a : Fin J)
    (hN : ∀ x, F.P () x ≠ 0 → N x a = 1) (t : ℝ) :
    F.windowChar () (singleWindow a) (fun _ => t) = Complex.exp (Complex.I * t) := by
  change LambertDigits.Probability.expectationC (F.P ())
    (fun x => Complex.exp (Complex.I *
      (∑ j : Fin 1, (t : ℂ) * (N x (singleWindow a j) : ℂ)))) = _
  calc
    _ = LambertDigits.Probability.expectationC (F.P ()) (fun _ => Complex.exp (Complex.I * t)) := by
      apply expectation_c_congr_support
      intro x hx
      simp [singleWindow, hN x hx]
    _ = _ := expectation_c_constant (F.P ()) (F.P_sum ()) _

/-- At θ=π the absolute error of a deterministic single hit against
Poisson(1) is exactly 1+exp(−2). -/
theorem single_window_poisson_error_pi (a : Fin J)
    (hN : ∀ x, F.P () x ≠ 0 → N x a = 1) :
    ‖F.windowChar () (singleWindow a) (fun _ => Real.pi) -
      F.poissonKernel () (singleWindow a) (fun _ _ => 1) (fun _ => Real.pi)‖ =
      1 + Real.exp (-2) := by
  rw [F.single_window_char_one a hN]
  have hp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]
    exact Complex.exp_pi_mul_I
  have hk : F.poissonKernel () (singleWindow a) (fun _ _ => 1) (fun _ => Real.pi) =
      (Real.exp (-2) : ℂ) := by
    simp only [poissonKernel, Fin.sum_univ_one, Complex.ofReal_one, one_mul, hp]
    norm_num
  rw [hp, hk]
  have he : (-1 : ℂ) - (Real.exp (-2) : ℂ) = -((1 + Real.exp (-2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
  positivity

/-- The same positive error persists after averaging over every nonempty
family of certain single hits fixed in advance. -/
theorem single_window_middle_error_pi (T : Finset (Fin J)) (hJ : 0 < J)
    (hT : T.Nonempty)
    (hN : ∀ a ∈ T, ∀ x, F.P () x ≠ 0 → N x a = 1) :
    F.windowError (singleWindowScheme F T hJ) (fun _ _ => 1) (fun _ => Real.pi) =
      1 + Real.exp (-2) := by
  have hpi : F.π () = 1 := by simpa using F.π_sum
  unfold windowError
  simp only [Finset.univ_unique, Finset.sum_singleton, hpi, one_mul]
  change (∑ w ∈ singleWindowFamily T,
    ‖F.windowChar () w (fun _ => Real.pi) -
      F.poissonKernel () w (fun _ _ => 1) (fun _ => Real.pi)‖) /
      (singleWindowFamily T).card = _
  have he : (∑ w ∈ singleWindowFamily T,
      ‖F.windowChar () w (fun _ => Real.pi) -
        F.poissonKernel () w (fun _ _ => 1) (fun _ => Real.pi)‖) =
      (singleWindowFamily T).card * (1 + Real.exp (-2)) := by
    calc
      _ = ∑ w ∈ singleWindowFamily T, (1 + Real.exp (-2)) := by
        apply Finset.sum_congr rfl
        intro w hw
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
        exact F.single_window_poisson_error_pi a (hN a ha)
      _ = _ := by simp; ring
  rw [he, single_window_family_card]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hT.card_pos.ne')

end ReadField
#print axioms ReadField.single_window_middle_error_pi
end LambertDigits.Probability
