import LambertDigits.Collision.MarksModel
import LambertDigits.Collision.SourcesMean
import LambertDigits.Collision.PeriodicMarks

/-!
# Periodic weights and exact source masses of residue classes

Each class is
weighted by its actual source mass `card(probe_s)/u`. These masses
sum to at most two. Combining the classes therefore introduces neither
a factor Q nor a rounding error Q/u. The target coefficient is exactly
the empirical periodic pair mark average.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

theorem sum_probe_fin {A : Type*} [AddCommMonoid A] (u : ℝ) {Q : ℕ}
    (hQ : 0 < Q) (F : ℕ → A) :
    (∑ s : Fin Q, ∑ n ∈ LambertDigits.Arithmetic.Model.ModelImport.probe u Q s, F n) =
      ∑ n ∈ LambertDigits.Arithmetic.Model.sample u, F n := by
  let residue : ℕ → Fin Q := fun n => ⟨n % Q, Nat.mod_lt n hQ⟩
  have hp (s : Fin Q) : LambertDigits.Arithmetic.Model.ModelImport.probe u Q s =
      (LambertDigits.Arithmetic.Model.sample u).filter (fun n => residue n = s) := by
    ext n
    simp only [LambertDigits.Arithmetic.Model.ModelImport.probe, LambertDigits.Arithmetic.Model.initialClass,
      mem_filter, Nat.ModEq, Nat.mod_eq_of_lt s.isLt, Fin.ext_iff, residue]
  simp_rw [hp]
  exact Finset.sum_fiberwise _ residue F

theorem periodic_eq_on_probe {A : Type*} {Q : ℕ} {g : ℕ → A}
    (hperiod : Function.Periodic g Q) (u : ℝ) (s : Fin Q)
    {n : ℕ} (hn : n ∈ LambertDigits.Arithmetic.Model.ModelImport.probe u Q s) : g n = g s := by
  have hmod : n % Q = (s : ℕ) := by
    have hm := (Finset.mem_filter.mp hn).2
    change n % Q = (s : ℕ) % Q at hm
    simpa only [Nat.mod_eq_of_lt s.isLt] using hm
  rw [← hperiod.map_mod_nat n, hmod]

theorem sources_mean_of_real (u : ℝ) (g : ℕ → ℝ) :
    sourcesMean u (fun n => Complex.ofReal (g n)) =
      Complex.ofReal ((∑ n ∈ LambertDigits.Arithmetic.Model.sample u, g n) / u) := by
  unfold sourcesMean
  push_cast
  rfl

/-- A purely finite class adapter using the actual source masses. -/
theorem classes_weighted_sources_mean_error {u : ℝ} (hu : 1 ≤ u)
    {Q : ℕ} (hQ : 0 < Q) (g F : ℕ → ℂ) (B : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ n, ‖g n‖ ≤ 1) (hperiod : Function.Periodic g Q)
    (hclass : ∀ s : Fin Q,
      ‖(∑ n ∈ LambertDigits.Arithmetic.Model.ModelImport.probe u Q s, F n) -
        ((LambertDigits.Arithmetic.Model.ModelImport.probe u Q s).card : ℂ) * B‖ ≤
          ((LambertDigits.Arithmetic.Model.ModelImport.probe u Q s).card : ℝ) * ε) :
    ‖sourcesMean u (fun n => g n * F n) - sourcesMean u g * B‖ ≤ 2 * ε := by
  have hu0 : 0 < u := by linarith
  have he : sourcesMean u (fun n => g n * F n) - sourcesMean u g * B =
      (∑ s : Fin Q, ∑ n ∈ LambertDigits.Arithmetic.Model.ModelImport.probe u Q s,
        g n * (F n - B)) / (u : ℂ) := by
    rw [sum_probe_fin u hQ]
    simp only [sourcesMean, mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  have hnorm (s : Fin Q) :
      ‖∑ n ∈ LambertDigits.Arithmetic.Model.ModelImport.probe u Q s, g n * (F n - B)‖ ≤
        ((LambertDigits.Arithmetic.Model.ModelImport.probe u Q s).card : ℝ) * ε := by
    have heq : (∑ n ∈ LambertDigits.Arithmetic.Model.ModelImport.probe u Q s, g n * (F n - B)) =
        g s * ((∑ n ∈ LambertDigits.Arithmetic.Model.ModelImport.probe u Q s, F n) -
          ((LambertDigits.Arithmetic.Model.ModelImport.probe u Q s).card : ℂ) * B) := by
      calc
        _ = ∑ n ∈ LambertDigits.Arithmetic.Model.ModelImport.probe u Q s, g s * (F n - B) := by
          apply sum_congr rfl
          intro n hn
          rw [periodic_eq_on_probe hperiod u s hn]
        _ = _ := by simp only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [heq, norm_mul]
    calc
      _ ≤ 1 * ‖(∑ n ∈ LambertDigits.Arithmetic.Model.ModelImport.probe u Q s, F n) -
          ((LambertDigits.Arithmetic.Model.ModelImport.probe u Q s).card : ℂ) * B‖ :=
        mul_le_mul_of_nonneg_right (hg s) (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hclass s
  have hcard : (∑ s : Fin Q, ((LambertDigits.Arithmetic.Model.ModelImport.probe u Q s).card : ℝ)) =
      ((LambertDigits.Arithmetic.Model.sample u).card : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using sum_probe_fin u hQ (fun _ => (1 : ℝ))
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
  calc
    _ ≤ (∑ s : Fin Q, ‖∑ n ∈ LambertDigits.Arithmetic.Model.ModelImport.probe u Q s,
          g n * (F n - B)‖) / u :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) hu0.le
    _ ≤ (∑ s : Fin Q, ((LambertDigits.Arithmetic.Model.ModelImport.probe u Q s).card : ℝ) * ε) / u :=
      div_le_div_of_nonneg_right (sum_le_sum (fun s _ => hnorm s)) hu0.le
    _ = (((LambertDigits.Arithmetic.Model.sample u).card : ℝ) / u) * ε := by
      rw [← sum_mul, hcard]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (sample_normalization_factor hu).2.1 hε

/-- The coupled model test with a fixed periodic weight.
The source is never conditioned, either before or after coupling. -/
theorem model_test_periodic_weight {u xi : ℝ} (hu : 1 ≤ u)
    {Q : ℕ} (hQ : 0 < Q) {T Ps : Finset ℕ}
    (C : ∀ s : Fin Q, LambertDigits.Arithmetic.Model.ModelImport.CountCoupling u xi Q T Ps s)
    (hS : ∀ s : Fin Q, (LambertDigits.Arithmetic.Model.ModelImport.probe u Q s).Nonempty)
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (hperiod : Function.Periodic g Q)
    (F : (LambertDigits.Arithmetic.Model.ModelImport.Offset T → ℕ) → ℂ) {M : ℝ}
    (hF : ∀ z, ‖F z‖ ≤ M) :
    ‖sourcesMean u (fun n => g n * F (LambertDigits.Arithmetic.Model.ModelImport.count T Ps n)) -
      sourcesMean u g * poissonVectorMean T Ps F‖ ≤ 16 * M / xi ^ 4 := by
  have hM : 0 ≤ M := (norm_nonneg (F (fun _ => 0))).trans (hF _)
  have hh := classes_weighted_sources_mean_error hu hQ g
    (fun n => F (LambertDigits.Arithmetic.Model.ModelImport.count T Ps n))
    (poissonVectorMean T Ps F) (show 0 ≤ 8 * M / xi ^ 4 by positivity) hg hperiod
  have hclass (s : Fin Q) :
      ‖(∑ n ∈ LambertDigits.Arithmetic.Model.ModelImport.probe u Q s, F (LambertDigits.Arithmetic.Model.ModelImport.count T Ps n)) -
        ((LambertDigits.Arithmetic.Model.ModelImport.probe u Q s).card : ℂ) * poissonVectorMean T Ps F‖ ≤
          ((LambertDigits.Arithmetic.Model.ModelImport.probe u Q s).card : ℝ) * (8 * M / xi ^ 4) := by
    have hc : ((LambertDigits.Arithmetic.Model.ModelImport.probe u Q s).card : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (hS s)).ne'
    have he : (∑ n ∈ LambertDigits.Arithmetic.Model.ModelImport.probe u Q s,
        F (LambertDigits.Arithmetic.Model.ModelImport.count T Ps n)) -
        ((LambertDigits.Arithmetic.Model.ModelImport.probe u Q s).card : ℂ) * poissonVectorMean T Ps F =
        ((LambertDigits.Arithmetic.Model.ModelImport.probe u Q s).card : ℂ) *
          (arithVectorMean u Q T Ps s F - poissonVectorMean T Ps F) := by
      unfold arithVectorMean
      field_simp
    rw [he, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (model_test_error (C s) (hS s) F hF) (Nat.cast_nonneg _)
  have hn := hh hclass
  convert hn using 1 <;> ring

#print axioms model_test_periodic_weight

end LambertDigits.Collision
