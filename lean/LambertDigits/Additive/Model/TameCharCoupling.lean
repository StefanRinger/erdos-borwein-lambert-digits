import LambertDigits.Additive.Model.TameCouplingMean
import LambertDigits.Poisson.Hits.ComplexMean
import LambertDigits.Poisson.Hits.WindowCharacteristic
import LambertDigits.Poisson.Hits.WindowAdapter

/-!
# Complex tests of the actual f-model

The existing general coupling inequality is applied to the new lists.
The model error, remainder cap, and large prime squares are paid for;
all original initial weights are retained.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

theorem model_coupling_mean_c_n (C : ℕ) (Y : ℝ) (s : Fin (Q Y))
    (K : TameParameters.ModelCoupling C Y s)
    (g : ℕ → ℂ) (B : ℝ) (hg : ∀ n, ‖g n‖ ≤ B) :
    meanC K.law (fun nz => g nz.1) =
      ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) * g n := by
  have hs := mean_c_summable K.law (fun nz => g nz.1) B (fun nz => hg nz.1)
  unfold meanC
  rw [hs.tsum_prod]
  calc
    _ = ∑' n, (((K.law.image Prod.fst).mass n : ℝ) : ℂ) * g n := by
      apply tsum_congr
      intro n
      rw [K.law.image_fst_mass, Complex.ofReal_tsum]
      exact (Complex.summable_ofReal.mpr (K.law.sum.summable.prod_factor n)).tsum_mul_right (g n)
    _ = ∑' n, (sampleWeight Y s n : ℂ) * g n := by
      simp_rw [model_coupling_arith_image]
    _ = _ := tsum_eq_sum (fun n hn => by simp [sampleWeight, classSample, hn])

theorem model_coupling_test_comparison {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (K : TameParameters.ModelCoupling C Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (test : (Fin (k C Y) → Finset (Fin (TameParameters.J C Y η))) → ℂ)
    (htest : ∀ v, ‖test v‖ ≤ 1) :
    ‖meanC K.law (fun nz => test (modelListsPath f C Y η (goodClass C Y) s nz)) -
      ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) *
        test (arithList f C Y η (goodClass C Y) s n)‖ ≤
      2 * (4 / lambda Y ^ 4 +
        (∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0)) +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then 1 else 0)) := by
  have hh := mean_c_global_error K.law
    (fun nz => test (modelListsPath f C Y η (goodClass C Y) s nz))
    (fun nz => test (arithList f C Y η (goodClass C Y) s nz.1))
    (fun nz => modelError C Y nz ∨ remainderCapping C Y nz.1 ∨ squareError C Y nz.1) 1
    (fun _ => htest _) (fun _ => htest _) (fun nz hnz hgood => by
      have hrest : ∀ t ∈ TameParameters.candidates C Y, ((nz.1 + t).primeFactors.filter
          (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y := by
        intro t ht
        by_contra h
        exact hgood (Or.inr (Or.inl ⟨t, ht, Nat.lt_of_not_ge h⟩))
      have hmodel : ∀ t : TameParameters.Offset C Y,
          meanCount Y nz.1 t.val = nz.2 t := by
        intro t
        by_contra h
        exact hgood (Or.inl ⟨t, h⟩)
      have hsquare : ∀ t ∈ TameParameters.candidates C Y, ∀ p : ℕ,
          p.Prime → P Y < p → ¬p ^ 2 ∣ nz.1 + t := by
        intro t ht p hp hpP hdiv
        exact hgood (Or.inr (Or.inr ⟨t, ht, p, hp, hpP, hdiv⟩))
      congr 1
      funext i
      exact model_list_eq_arith_list hf C Y η s K nz hnz
        hdQ hdP hcover hPU hrest hsquare hmodel i)
  have hu := K.law.event_mass_or_le (modelError C Y)
    (fun nz => remainderCapping C Y nz.1 ∨ squareError C Y nz.1)
  have hv := K.law.event_mass_or_le (fun nz => remainderCapping C Y nz.1)
    (fun nz => squareError C Y nz.1)
  have hm : K.law.eventMass (modelError C Y) ≤ 4 / lambda Y ^ 4 := by
    have heq : K.law.eventMass (modelError C Y) =
        ∑' nz : ℕ × (TameParameters.Offset C Y → ℕ),
          if (∃ t : TameParameters.Offset C Y, meanCount Y nz.1 t.val ≠ nz.2 t)
          then K.law.mass nz else 0 := by
      unfold DiscreteDistribution.eventMass modelError
      apply tsum_congr
      intro nz
      by_cases h : ∃ t : TameParameters.Offset C Y, meanCount Y nz.1 t.val ≠ nz.2 t <;>
        simp only [h, if_true, if_false]
    rw [heq]
    exact K.error
  have hc : K.law.eventMass (fun nz => remainderCapping C Y nz.1) =
      ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact model_coupling_mean_n C Y s K
      (fun n => if remainderCapping C Y n then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  have hq : K.law.eventMass (fun nz => squareError C Y nz.1) =
      ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then 1 else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact model_coupling_mean_n C Y s K
      (fun n => if squareError C Y n then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  rw [model_coupling_mean_c_n C Y s K
    (fun n => test (arithList f C Y η (goodClass C Y) s n)) 1 (fun _ => htest _)] at hh
  rw [hc, hq] at hv
  linarith

def retainedWindowCharF (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (s : Fin (Q Y)) {R : ℕ} (v : Fin R → Fin (TameParameters.J C Y η))
    (theta : Fin R → ℝ) : ℂ :=
  ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) *
    windowVectorTest theta (fun j =>
      ReadField.hits (arithList f C Y η (goodClass C Y) s n) (v j))

theorem model_window_char_eq_mean_c (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s) (s : Fin (Q Y))
    {R : ℕ} (v : Fin R → Fin (TameParameters.J C Y η)) (theta : Fin R → ℝ) :
    (arithToKernel (modelField f C Y η (goodClass C Y) K)).windowChar s v theta =
      meanC (K s).law (fun nz => windowVectorTest theta
        (fun j => ReadField.hits (modelListsPath f C Y η (goodClass C Y) s nz) (v j))) := by
  rw [kernel_window_char_eq_vector_test]
  change (∑ x, ((modelField f C Y η (goodClass C Y) K).P s x : ℂ) *
    windowVectorTest theta (fun j => ReadField.hits x (v j))) = _
  simp_rw [model_field_p_image]
  exact mean_c_image_fintype (K s).law (modelListsPath f C Y η (goodClass C Y) s)
    (fun x => windowVectorTest theta (fun j => ReadField.hits x (v j)))

theorem model_window_char_coupling_le {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (s : Fin (Q Y)) {R : ℕ} (v : Fin R → Fin (TameParameters.J C Y η))
    (theta : Fin R → ℝ) :
    ‖(arithToKernel (modelField f C Y η (goodClass C Y) K)).windowChar s v theta -
      retainedWindowCharF f C Y η s v theta‖ ≤
      2 * (4 / lambda Y ^ 4 +
        (∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0)) +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if squareError C Y n then 1 else 0)) := by
  rw [model_window_char_eq_mean_c]
  exact model_coupling_test_comparison hf C Y η s (K s) hdQ hdP hcover hPU
    (fun x => windowVectorTest theta (fun j => ReadField.hits x (v j)))
    (fun x => (norm_window_vector_test theta _).le)

#print axioms model_coupling_test_comparison
#print axioms model_window_char_coupling_le

end LambertDigits.Additive.Model.TameModel
