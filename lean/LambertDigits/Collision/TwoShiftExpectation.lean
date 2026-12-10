import LambertDigits.Collision.TwoShiftModel
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic

/-!
# Bounded tests of the actual model coupling

Tests may be complex. Their
norm bound costs twice the entire coupling error probability, without
an additional factor counting the coordinates read. Every series used
here is actually established to be summable.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

def complexMean {A : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution A) (F : A → ℂ) : ℂ :=
  ∑' a, (p.mass a : ℂ) * F a

theorem complex_mean_summable {A : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution A)
    (F : A → ℂ) {M : ℝ} (hF : ∀ a, ‖F a‖ ≤ M) :
    Summable (fun a => (p.mass a : ℂ) * F a) := by
  apply (p.sum.summable.mul_right M).of_norm_bounded
  intro a
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg a)]
  exact mul_le_mul_of_nonneg_left (hF a) (p.nonneg a)

theorem norm_complex_mean_le {A : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution A)
    (F : A → ℂ) {M : ℝ} (hF : ∀ a, ‖F a‖ ≤ M) :
    ‖complexMean p F‖ ≤ M := by
  have hs : HasSum (fun a => p.mass a * M) M := by
    simpa only [one_mul] using p.sum.mul_right M
  apply tsum_of_norm_bounded hs
  intro a
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg a)]
  exact mul_le_mul_of_nonneg_left (hF a) (p.nonneg a)

theorem complex_mean_sub {A : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution A)
    (F G : A → ℂ) {M : ℝ} (hF : ∀ a, ‖F a‖ ≤ M) (hG : ∀ a, ‖G a‖ ≤ M) :
    complexMean p F - complexMean p G =
      complexMean p (fun a => F a - G a) := by
  unfold complexMean
  rw [← (complex_mean_summable p F hF).tsum_sub (complex_mean_summable p G hG)]
  apply tsum_congr
  intro a
  ring

/-- Any event outside which the tests agree controls their expectation
difference. The event may depend on all coupled variables. -/
theorem norm_complex_mean_sub_le_event {A : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution A)
    (F G : A → ℂ) (E : A → Prop) {M : ℝ}
    (hF : ∀ a, ‖F a‖ ≤ M) (hG : ∀ a, ‖G a‖ ≤ M)
    (heq : ∀ a, ¬ E a → F a = G a) :
    ‖complexMean p F - complexMean p G‖ ≤
      (2 * M) * p.eventMass E := by
  rw [complex_mean_sub p F G hF hG]
  have hs : HasSum (fun a => (2 * M) * (if E a then p.mass a else 0))
      ((2 * M) * p.eventMass E) :=
    (p.event_summable E).hasSum.mul_left (2 * M)
  apply tsum_of_norm_bounded hs
  intro a
  by_cases ha : E a
  · rw [if_pos ha, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (p.nonneg a)]
    calc
      p.mass a * ‖F a - G a‖ ≤ p.mass a * (M + M) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hF a) (hG a)))
          (p.nonneg a)
      _ = (2 * M) * p.mass a := by ring
  · simp only [if_neg ha, heq a ha, sub_self, mul_zero, norm_zero, le_refl]

theorem complex_mean_fst {A B : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution (A × B))
    (F : A → ℂ) {M : ℝ} (hF : ∀ a, ‖F a‖ ≤ M) :
    complexMean p (fun ab => F ab.1) =
      ∑' a, ((∑' b, p.mass (a, b) : ℝ) : ℂ) * F a := by
  unfold complexMean
  rw [(complex_mean_summable p (fun ab => F ab.1) (fun ab => hF ab.1)).tsum_prod]
  apply tsum_congr
  intro a
  dsimp only
  rw [tsum_mul_right, ← Complex.ofReal_tsum]

theorem complex_mean_snd {A B : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution (A × B))
    (F : B → ℂ) {M : ℝ} (hF : ∀ b, ‖F b‖ ≤ M) :
    complexMean p (fun ab => F ab.2) =
      ∑' b, ((∑' a, p.mass (a, b) : ℝ) : ℂ) * F b := by
  have hs := complex_mean_summable p (fun ab => F ab.2) (fun ab => hF ab.2)
  calc
    _ = ∑' b, ∑' a, (p.mass (a, b) : ℂ) * F b :=
      hs.tsum_prod.trans hs.tsum_comm.symm
    _ = _ := by
      apply tsum_congr
      intro b
      rw [tsum_mul_right, ← Complex.ofReal_tsum]

theorem complex_mean_uniform {A : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution (ℕ × A))
    (S : Finset ℕ) (hp : ∀ n, (∑' a, p.mass (n, a)) =
      if n ∈ S then (1 : ℝ) / S.card else 0)
    (F : ℕ → ℂ) {M : ℝ} (hF : ∀ n, ‖F n‖ ≤ M) :
    complexMean p (fun na => F na.1) = (∑ n ∈ S, F n) / (S.card : ℂ) := by
  rw [complex_mean_fst p F hF]
  simp_rw [hp]
  rw [tsum_eq_sum (s := S) (fun n hn => by simp [hn])]
  calc
    _ = ∑ n ∈ S, (1 / (S.card : ℂ)) * F n := by
      apply Finset.sum_congr rfl
      intro n hn
      simp only [if_pos hn, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    _ = _ := by rw [← Finset.mul_sum]; ring

def arithVectorMean (N : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (F : (LambertDigits.Arithmetic.Model.ModelImport.Offset T → ℕ) → ℂ) : ℂ :=
  (∑ n ∈ LambertDigits.Arithmetic.Model.ModelImport.probe N Q s,
    F (LambertDigits.Arithmetic.Model.ModelImport.count T P n)) /
      ((LambertDigits.Arithmetic.Model.ModelImport.probe N Q s).card : ℂ)

def poissonVectorMean (T P : Finset ℕ)
    (F : (LambertDigits.Arithmetic.Model.ModelImport.Offset T → ℕ) → ℂ) : ℂ :=
  ∑' z, ((∏ t : LambertDigits.Arithmetic.Model.ModelImport.Offset T,
    LambertDigits.Arithmetic.Model.PaperParameter.poissonMass (LambertDigits.Arithmetic.Model.ModelImport.mean P) (z t) : ℝ) : ℂ) * F z

/-- The concrete coupling gives test error `8 M / ξ⁴` under the exact
probability normalization of the actual sample. -/
theorem model_test_error {N xi : ℝ} {Q : ℕ} {T P : Finset ℕ} {s : Fin Q}
    (C : LambertDigits.Arithmetic.Model.ModelImport.CountCoupling N xi Q T P s)
    (hS : (LambertDigits.Arithmetic.Model.ModelImport.probe N Q s).Nonempty)
    (F : (LambertDigits.Arithmetic.Model.ModelImport.Offset T → ℕ) → ℂ) {M : ℝ}
    (hF : ∀ z, ‖F z‖ ≤ M) :
    ‖arithVectorMean N Q T P s F - poissonVectorMean T P F‖ ≤ 8 * M / xi ^ 4 := by
  let H := modelSourcesLift C hS
  let f := LambertDigits.Arithmetic.Model.ModelImport.count T P
  have hM : 0 ≤ M := (norm_nonneg (F (fun _ => 0))).trans (hF _)
  have hl : complexMean H.law (fun nz => F (f nz.1)) =
      arithVectorMean N Q T P s F :=
    complex_mean_uniform H.law _ H.firstMarginalDistribution (fun n => F (f n))
      (fun n => hF (f n))
  have hr : complexMean H.law (fun nz => F nz.2) = poissonVectorMean T P F := by
    rw [complex_mean_snd H.law F hF]
    simp_rw [H.second_marginal_distribution, C.poisson_marginal]
    rfl
  let E : ℕ × (LambertDigits.Arithmetic.Model.ModelImport.Offset T → ℕ) → Prop :=
    fun nz => ∃ t, f nz.1 t ≠ nz.2 t
  have he : H.law.eventMass E ≤ 4 / xi ^ 4 := by
    have hh := H.event_equal
      (fun vz : (LambertDigits.Arithmetic.Model.ModelImport.Offset T → ℕ) ×
        (LambertDigits.Arithmetic.Model.ModelImport.Offset T → ℕ) => ∃ t, vz.1 t ≠ vz.2 t)
    apply hh.trans_le
    calc
      _ = ∑' vz, if (∃ t : LambertDigits.Arithmetic.Model.ModelImport.Offset T, vz.1 t ≠ vz.2 t)
          then C.law.mass vz else 0 := by
        unfold LambertDigits.Arithmetic.Model.DiscreteDistribution.eventMass
        apply tsum_congr
        intro vz
        by_cases hv : ∃ t : LambertDigits.Arithmetic.Model.ModelImport.Offset T, vz.1 t ≠ vz.2 t
        · simp only [if_pos hv]
        · simp only [if_neg hv]
      _ ≤ 4 / xi ^ 4 := C.error
  rw [← hl, ← hr]
  calc
    _ ≤ (2 * M) * H.law.eventMass E := by
      apply norm_complex_mean_sub_le_event H.law _ _ E
        (fun nz => hF (f nz.1)) (fun nz => hF nz.2)
      intro nz hn
      apply congrArg F
      funext t
      by_contra hne
      exact hn ⟨t, hne⟩
    _ ≤ (2 * M) * (4 / xi ^ 4) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = 8 * M / xi ^ 4 := by ring

/-- The Poisson model expectation remains bounded by the same test norm;
the justification uses the actual second marginal distribution. -/
theorem norm_poisson_vector_mean_le {N xi : ℝ} {Q : ℕ} {T P : Finset ℕ} {s : Fin Q}
    (C : LambertDigits.Arithmetic.Model.ModelImport.CountCoupling N xi Q T P s)
    (hS : (LambertDigits.Arithmetic.Model.ModelImport.probe N Q s).Nonempty)
    (F : (LambertDigits.Arithmetic.Model.ModelImport.Offset T → ℕ) → ℂ) {M : ℝ}
    (hF : ∀ z, ‖F z‖ ≤ M) : ‖poissonVectorMean T P F‖ ≤ M := by
  let H := modelSourcesLift C hS
  have hr : complexMean H.law (fun nz => F nz.2) = poissonVectorMean T P F := by
    rw [complex_mean_snd H.law F hF]
    simp_rw [H.second_marginal_distribution, C.poisson_marginal]
    rfl
  rw [← hr]
  exact norm_complex_mean_le H.law _ (fun nz => hF nz.2)

#print axioms norm_complex_mean_sub_le_event
#print axioms model_test_error

end LambertDigits.Collision
