import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.PairTransferArithmetic
import LambertDigits.Poisson.Hits.WindowCharacteristic
import LambertDigits.Poisson.Hits.ComplexMean
import LambertDigits.Additive.Model.TameCouplingMean

/-!
# Joint complex window tests under the active coupling

A test reads the complete marked path. The global coupling error is
paid exactly once. Initial and sample weights remain unchanged;
in particular, there is no conditioning on successful coupling or on
a single source mark.
-/

noncomputable section
open LambertDigits.NumberFields.Galois
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel

namespace PartiallyActiveWindowTransfer
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def keptPath (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k C Y)) :
    Finset (Fin (cellCount r C Y η * G)) :=
  marksListLift (label s i) (arithmeticList d r C Y η good s n i)

theorem model_window_char (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y)) {R : ℕ}
    (v : Fin R → Fin (cellCount r C Y η * G)) (theta : Fin R → ℝ) :
    (LambertDigits.Probability.Coupling.toCore (PartiallyActiveMarkField.field d r C Y η good K label)).windowChar
        s v theta =
      meanC (K s).law (fun nz => windowVectorTest theta (fun j =>
        ReadField.hits (PartiallyActiveMarkField.coupledPath d r C Y η good label s nz) (v j))) := by
  rw [kernel_window_char_eq_vector_test]
  change (∑ x, ((PartiallyActiveMarkField.field d r C Y η good K label).P s x : ℂ) *
    windowVectorTest theta (fun j => ReadField.hits x (v j))) = _
  have hP (x : Fin (k C Y) → Finset (Fin (cellCount r C Y η * G))) :
      (PartiallyActiveMarkField.field d r C Y η good K label).P s x =
        ((K s).law.image (PartiallyActiveMarkField.coupledPath d r C Y η good label s)).mass x :=
    DataSourceModel.read_mass d (K s) (fun i => read C Y η good s i.val)
      (PartiallyActiveMarkField.readLists d r C Y η good label s) x
  simp_rw [hP]
  exact mean_c_image_fintype (K s).law
    (PartiallyActiveMarkField.coupledPath d r C Y η good label s) _

theorem empiricalPath_eq_keptPath (r C : ℕ) (Y η : ℝ)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y) (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y)
    (hrest : ¬remainderCapping C Y n) (hsquare : ¬squareError C Y n) :
    PartiallyActiveMarkField.empiricalPath d r C Y η (goodClass C Y) label s n =
      keptPath d r C Y η (goodClass C Y) label s n := by
  funext i
  apply congrArg (marksListLift (label s i))
  apply empiricalList_eq_arithmetic_good d r C Y η s n i hn hdQ hPU
  · by_contra h
    exact hrest ⟨i.val, mem_range.mpr i.isLt, Nat.lt_of_not_ge h⟩
  · intro p hp hpP hp2
    exact hsquare ⟨i.val, mem_range.mpr i.isLt, p, hp, hpP, hp2⟩
  · exact hS

def keptWindowChar (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y)) {R : ℕ}
    (v : Fin R → Fin (cellCount r C Y η * G)) (theta : Fin R → ℝ) : ℂ :=
  ∑ n ∈ classSample Y s, (sampleWeight Y s n : ℂ) *
    windowVectorTest theta (fun j =>
      ReadField.hits (keptPath d r C Y η good label s n) (v j))

/-- Uniform in the complete joint Fourier vector, with all residues together. -/
theorem window_char_coupling_le (r C : ℕ) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y) (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) (s : Fin (Q Y)) {R : ℕ}
    (v : Fin R → Fin (cellCount r C Y η * G)) (theta : Fin R → ℝ) :
    ‖(LambertDigits.Probability.Coupling.toCore (PartiallyActiveMarkField.field d r C Y η
        (goodClass C Y) K label)).windowChar s v theta -
      keptWindowChar d r C Y η (goodClass C Y) label s v theta‖ ≤
      2 * (4 / lambda Y ^ 4 +
        (∑ n ∈ classSample Y s, sampleWeight Y s n *
          (if remainderCapping C Y n then 1 else 0)) +
        ∑ n ∈ classSample Y s, sampleWeight Y s n *
          (if squareError C Y n then 1 else 0)) := by
  rw [model_window_char]
  let f := fun n => windowVectorTest theta (fun j => ReadField.hits
    (PartiallyActiveMarkField.empiricalPath d r C Y η (goodClass C Y) label s n) (v j))
  let g := fun n => windowVectorTest theta (fun j => ReadField.hits
    (keptPath d r C Y η (goodClass C Y) label s n) (v j))
  have h1 := DataSourceModel.read_test_compare_complex d (K s)
    (fun i => read C Y η (goodClass C Y) s i.val)
    (fun ys => windowVectorTest theta (fun j => ReadField.hits
      (PartiallyActiveMarkField.readLists d r C Y η (goodClass C Y) label s ys) (v j)))
    1 (by norm_num) (fun _ => (norm_window_vector_test _ _).le)
  have h2 := norm_sum_mul_sub_sum_mul_le (classSample Y s) (sampleWeight Y s)
    (fun n _ => sample_weight_nonneg Y s n) f g
  have hb : (∑ n ∈ classSample Y s, sampleWeight Y s n * ‖f n - g n‖) ≤
      2 * ((∑ n ∈ classSample Y s, sampleWeight Y s n *
        (if remainderCapping C Y n then 1 else 0)) +
        ∑ n ∈ classSample Y s, sampleWeight Y s n *
          (if squareError C Y n then 1 else 0)) := by
    rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    have hh : ‖f n - g n‖ ≤
        2 * (if remainderCapping C Y n then 1 else 0) +
        2 * (if squareError C Y n then 1 else 0) := by
      have hfg : ‖f n - g n‖ ≤ 2 := by
        have hh := norm_sub_le (f n) (g n)
        simpa only [f, g, norm_window_vector_test, one_add_one_eq_two] using hh
      by_cases hr : remainderCapping C Y n
      · split_ifs <;> linarith
      by_cases hq : squareError C Y n
      · split_ifs <;> linarith
      · have he := empiricalPath_eq_keptPath d r C Y η label s n
          ((mem_filter.mp hn).2) hdQ hPU hS hr hq
        simp only [f, g, he, sub_self, norm_zero, if_neg hr, if_neg hq, mul_zero, zero_add, le_refl]
    have hh' := mul_le_mul_of_nonneg_left hh (sample_weight_nonneg Y s n)
    nlinarith
  have h3 := norm_sub_le_norm_sub_add_norm_sub
    (meanC (K s).law (fun nz => windowVectorTest theta (fun j =>
      ReadField.hits (PartiallyActiveMarkField.coupledPath d r C Y η
        (goodClass C Y) label s nz) (v j))))
    (∑ n ∈ classSample Y s, (sampleWeight Y s n : ℂ) * f n)
    (keptWindowChar d r C Y η (goodClass C Y) label s v theta)
  change ‖_ - (∑ n ∈ classSample Y s, (sampleWeight Y s n : ℂ) * f n)‖ ≤ _ at h1
  change ‖_ - keptWindowChar d r C Y η (goodClass C Y) label s v theta‖ ≤ _ at h2
  simp only [PartiallyActiveMarkField.coupledPath] at h3 ⊢
  linarith

end PartiallyActiveWindowTransfer
end LambertDigits.NumberFields.Binary.Law
