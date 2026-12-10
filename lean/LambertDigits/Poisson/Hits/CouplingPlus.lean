import LambertDigits.Poisson.Hits.ComplexMean
import LambertDigits.Poisson.Hits.WindowCharacteristic
import LambertDigits.Poisson.Hits.WindowAdapter
import LambertDigits.Arithmetic.Model.RecoveryFinite

/-!
# Two sided plus coupling comparison for bounded complex tests

The comparison is on the actual raw law. It assumes no independence
of the remainder field and leaves the original initial weights
unchanged. Its bound applies to each individual window.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- Uniform complex coupling costs for every test of the entire list. -/
theorem plus_model_coupling_test_comparison (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (test : (Fin (k Y) → Finset (Fin (J Y η))) → ℂ)
    (htest : ∀ v, ‖test v‖ ≤ 1) :
    ‖meanC K.law (fun nz => test (PaperArray.modelListsPath Y η gut s nz)) -
      ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) * test (PaperArray.arithList Y η gut s n)‖ ≤
      2 * (4 / lambda Y ^ 4 +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) := by
  have hh := mean_c_global_error K.law
    (fun nz => test (PaperArray.modelListsPath Y η gut s nz))
    (fun nz => test (PaperArray.arithList Y η gut s nz.1))
    (fun nz => modelError Y nz ∨ remainderCapping Y nz.1) 1
    (fun _ => htest _) (fun _ => htest _) (fun nz hnz hgood => by
      have hrest : ∀ t ∈ candidates Y, ((nz.1 + t).primeFactors.filter
          (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y := by
        intro t ht
        by_contra h
        exact hgood (Or.inr ⟨t, ht, Nat.lt_of_not_ge h⟩)
      have hmodel : ∀ t : Offset Y, meanCount Y nz.1 t.val = nz.2 t := by
        intro t
        by_contra h
        exact hgood (Or.inl ⟨t, h⟩)
      congr 1
      funext i
      exact PaperArray.model_list_eq_arith_list Y η gut s K nz hnz
        hdQ hdP hcover hPU hrest hmodel i)
  have hu := K.law.event_mass_or_le (modelError Y) (fun nz => remainderCapping Y nz.1)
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
  have hc : K.law.eventMass (fun nz => remainderCapping Y nz.1) =
      ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact model_coupling_mean_n Y s K
      (fun n => if remainderCapping Y n then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  have hg := model_coupling_mean_c_n Y s K
    (fun n => test (PaperArray.arithList Y η gut s n)) 1 (fun _ => htest _)
  rw [hg] at hh
  rw [hc] at hu
  linarith

def retainedPlusWindowChar (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) {R : ℕ} (v : Fin R → Fin (J Y η)) (theta : Fin R → ℝ) : ℂ :=
  ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) *
    windowVectorTest theta (fun j => ReadField.hits (PaperArray.arithList Y η gut s n) (v j))

/-- The exact pushforward law, including empty lists of bad classes. -/
theorem plus_window_char_eq_mean_c (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) (s : Fin (Q Y))
    {R : ℕ} (v : Fin R → Fin (J Y η)) (theta : Fin R → ℝ) :
    (arithToKernel (PaperArray.kernelField Y η gut K)).windowChar s v theta =
      meanC (K s).law (fun nz => windowVectorTest theta
        (fun j => ReadField.hits (PaperArray.modelListsPath Y η gut s nz) (v j))) := by
  rw [kernel_window_char_eq_vector_test]
  change (∑ x, ((PaperArray.modelField Y η gut K).P s x : ℂ) *
    windowVectorTest theta (fun j => ReadField.hits x (v j))) = _
  simp_rw [PaperArray.model_field_p_image]
  exact mean_c_image_fintype (K s).law (PaperArray.modelListsPath Y η gut s)
    (fun x => windowVectorTest theta (fun j => ReadField.hits x (v j)))

theorem plus_window_char_coupling_le (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (s : Fin (Q Y)) {R : ℕ} (v : Fin R → Fin (J Y η)) (theta : Fin R → ℝ) :
    ‖(arithToKernel (PaperArray.kernelField Y η gut K)).windowChar s v theta -
      retainedPlusWindowChar Y η gut s v theta‖ ≤
      2 * (4 / lambda Y ^ 4 +
        ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) := by
  rw [plus_window_char_eq_mean_c]
  exact plus_model_coupling_test_comparison Y η gut s (K s) hdQ hdP hcover hPU
    (fun x => windowVectorTest theta (fun j => ReadField.hits x (v j)))
    (fun x => (norm_window_vector_test theta _).le)

#print axioms plus_model_coupling_test_comparison
#print axioms plus_window_char_eq_mean_c
#print axioms plus_window_char_coupling_le

end LambertDigits.Poisson.Hits
