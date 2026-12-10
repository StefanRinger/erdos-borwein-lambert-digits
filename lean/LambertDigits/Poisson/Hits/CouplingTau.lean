import LambertDigits.Poisson.Hits.ComplexMean
import LambertDigits.Poisson.Hits.WindowTauCharacteristic
import LambertDigits.Poisson.Hits.MarksCoupling
import LambertDigits.Arithmetic.Model.ModelAssumptions

/-!
# Absolute complex comparison of the marked model path

The norm precedes averaging over initial classes and windows. A complex
test of norm at most one costs factor two for the full model error
event, the remainder cutoff and large prime squares.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

set_option backward.isDefEq.respectTransparency false

theorem tau_model_coupling_test_comparison (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y eta, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y eta, d ≤ P Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (test : (Fin (k Y) → Finset (Fin (J Y eta * TauArray.G R))) → ℂ)
    (htest : ∀ v, ‖test v‖ ≤ 1) :
    ‖meanC K.law (fun nz => test (TauArray.modelListsPath Y eta R hR (goodClass Y) s nz)) -
      ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) *
        test (TauArray.arithList Y eta R hR (goodClass Y) s n)‖ ≤
      2 * TauArray.classesError Y s := by
  have hh := mean_c_global_error K.law
    (fun nz => test (TauArray.modelListsPath Y eta R hR (goodClass Y) s nz))
    (fun nz => test (TauArray.arithList Y eta R hR (goodClass Y) s nz.1))
    (fun nz => modelError Y nz ∨ remainderCapping Y nz.1 ∨ TauArray.squareEvent Y nz.1)
    1 (fun _ => htest _) (fun _ => htest _) (fun nz hnz hgood => by
      have hrest : ∀ t ∈ candidates Y, ((nz.1 + t).primeFactors.filter
          (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y := by
        intro t ht
        by_contra h
        exact hgood (Or.inr (Or.inl ⟨t, ht, Nat.lt_of_not_ge h⟩))
      have hlarge : ∀ t ∈ candidates Y, ∀ p : ℕ,
          p.Prime → P Y < p → ¬p ^ 2 ∣ nz.1 + t := by
        intro t ht p hp hpP hpdiv
        exact hgood (Or.inr (Or.inr ⟨t, ht, p, hp, hpP, hpdiv⟩))
      have hmodel : ∀ t : Offset Y, meanCount Y nz.1 t.val = nz.2 t := by
        intro t
        by_contra h
        exact hgood (Or.inl ⟨t, h⟩)
      exact congrArg test (TauArray.model_lists_path_eq_arith_list Y eta R hR s K nz hnz
        hdQ hdP hPU hrest hlarge hmodel))
  have hu := K.law.event_mass_or_le (modelError Y)
    (fun nz => remainderCapping Y nz.1 ∨ TauArray.squareEvent Y nz.1)
  have hu' := K.law.event_mass_or_le
    (fun nz => remainderCapping Y nz.1) (fun nz => TauArray.squareEvent Y nz.1)
  have hm : K.law.eventMass (modelError Y) ≤ 4 / lambda Y ^ 4 := by
    have heq : K.law.eventMass (modelError Y) =
        ∑' nz : ℕ × (Offset Y → ℕ),
          if (∃ t : Offset Y, meanCount Y nz.1 t.val ≠ nz.2 t)
          then K.law.mass nz else 0 := by
      unfold DiscreteDistribution.eventMass modelError
      apply tsum_congr
      intro nz
      by_cases h : ∃ t : Offset Y, meanCount Y nz.1 t.val ≠ nz.2 t <;>
        simp only [h, if_true, if_false]
    rw [heq]
    exact K.error
  have hcap : K.law.eventMass (fun nz => remainderCapping Y nz.1) =
      ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact model_coupling_mean_n Y s K
      (fun n => if remainderCapping Y n then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  have hsq : K.law.eventMass (fun nz => TauArray.squareEvent Y nz.1) =
      ∑ n ∈ probe Y, sampleWeight Y s n * (if TauArray.squareEvent Y n then 1 else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact model_coupling_mean_n Y s K
      (fun n => if TauArray.squareEvent Y n then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  have hg := model_coupling_mean_c_n Y s K
    (fun n => test (TauArray.arithList Y eta R hR (goodClass Y) s n)) 1 (fun _ => htest _)
  rw [hg] at hh
  have hevents : K.law.eventMass
      (fun nz => modelError Y nz ∨ remainderCapping Y nz.1 ∨ TauArray.squareEvent Y nz.1) ≤
        TauArray.classesError Y s := by
    unfold TauArray.classesError
    rw [hcap, hsq] at hu'
    linarith
  linarith

def retainedTauWindowChar (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) {r : ℕ} (v : Fin r → Fin (J Y eta * TauArray.G R))
    (theta : Fin r → ℝ) : ℂ :=
  ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) *
    windowVectorTest theta (fun j =>
      ReadField.hits (TauArray.arithList Y eta R hR (goodClass Y) s n) (v j))

theorem tau_window_char_eq_mean_c (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) (s : Fin (Q Y))
    {r : ℕ} (v : Fin r → Fin (J Y eta * TauArray.G R)) (theta : Fin r → ℝ) :
    (arithToKernel (TauArray.kernelField Y eta R hR (goodClass Y) K)).windowChar s v theta =
      meanC (K s).law (fun nz => windowVectorTest theta
        (fun j => ReadField.hits
          (TauArray.modelListsPath Y eta R hR (goodClass Y) s nz) (v j))) := by
  rw [kernel_window_char_eq_vector_test]
  change (∑ x, ((TauArray.kernelField Y eta R hR (goodClass Y) K).P s x : ℂ) *
    windowVectorTest theta (fun j => ReadField.hits x (v j))) = _
  simp_rw [TauArray.kernel_field_p_image]
  exact mean_c_image_fintype (K s).law (TauArray.modelListsPath Y eta R hR (goodClass Y) s)
    (fun x => windowVectorTest theta (fun j => ReadField.hits x (v j)))

theorem tau_window_char_coupling_le (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y eta, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y eta, d ≤ P Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (s : Fin (Q Y)) {r : ℕ} (v : Fin r → Fin (J Y eta * TauArray.G R))
    (theta : Fin r → ℝ) :
    ‖(arithToKernel (TauArray.kernelField Y eta R hR (goodClass Y) K)).windowChar s v theta -
      retainedTauWindowChar Y eta R hR s v theta‖ ≤ 2 * TauArray.classesError Y s := by
  rw [tau_window_char_eq_mean_c]
  exact tau_model_coupling_test_comparison Y eta R hR s (K s) hdQ hdP hPU
    (fun x => windowVectorTest theta (fun j => ReadField.hits x (v j)))
    (fun x => (norm_window_vector_test theta _).le)

theorem tau_comparison_error_tendsto : Tendsto TauArray.comparisonError atTop (𝓝 0) := by
  unfold TauArray.comparisonError
  simpa only [add_zero] using (coupling_error_tendsto.add restCapMass_tendsto).add squareMass_tendsto

#print axioms tau_model_coupling_test_comparison
#print axioms tau_window_char_coupling_le

end LambertDigits.Poisson.Hits
