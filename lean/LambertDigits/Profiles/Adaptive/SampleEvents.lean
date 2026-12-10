import LambertDigits.Profiles.Adaptive.MomentTransport
import LambertDigits.Arithmetic.Model.ModelProductCoupling

/-! # Finite source events and exponential Markov bounds -/
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages
set_option backward.isDefEq.respectTransparency false

def sampleEvent {ι : Type*} (S : Sample ι) (E : ι → Prop) : ℝ :=
  S.mean (fun i => if E i then 1 else 0)

theorem sampleEventNonneg {ι : Type*} (S : Sample ι) (E : ι → Prop) :
    0 ≤ sampleEvent S E := S.mean_nonneg _ (by intros; split_ifs <;> norm_num)

theorem sampleEventLeOne {ι : Type*} (S : Sample ι) (E : ι → Prop) :
    sampleEvent S E ≤ 1 := by
  calc
    _ ≤ S.mean (fun _ => 1) := S.mean_mono (by intros; split_ifs <;> norm_num)
    _ = _ := S.mean_const 1

theorem sampleEventMono {ι : Type*} (S : Sample ι) (E F : ι → Prop)
    (hEF : ∀ i ∈ S.s, E i → F i) : sampleEvent S E ≤ sampleEvent S F := by
  apply S.mean_mono
  intro i hi
  by_cases h : E i
  · simp [h, hEF i hi h]
  · by_cases hf : F i <;> simp [h, hf]

theorem sampleEventOr {ι : Type*} (S : Sample ι) (E F : ι → Prop) :
    sampleEvent S (fun i => E i ∨ F i) ≤ sampleEvent S E + sampleEvent S F := by
  calc
    _ ≤ S.mean (fun i => (if E i then 1 else 0) + (if F i then 1 else 0)) :=
      S.mean_mono (by intros; split_ifs <;> simp_all)
    _ = _ := S.mean_add _ _

theorem sampleEventFiniteUnion {ι κ : Type*} (S : Sample ι)
    (J : Finset κ) (E : κ → ι → Prop) :
    sampleEvent S (fun i => ∃ j ∈ J, E j i) ≤ ∑ j ∈ J, sampleEvent S (E j) := by
  induction J using Finset.induction_on with
  | empty => simp [sampleEvent, Sample.mean]
  | @insert j J hj ih =>
    simp only [mem_insert, exists_eq_or_imp, sum_insert hj]
    exact (sampleEventOr S (E j) (fun i => ∃ k ∈ J, E k i)).trans
      (add_le_add (le_refl _) ih)

theorem sampleEventComplement {ι : Type*} (S : Sample ι) (E : ι → Prop) :
    sampleEvent S (fun i => ¬ E i) = 1 - sampleEvent S E := by
  have h : sampleEvent S E + sampleEvent S (fun i => ¬ E i) = 1 := by
    rw [sampleEvent, sampleEvent, ← S.mean_add]
    calc
      _ = S.mean (fun _ => 1) := by
        apply S.mean_congr
        intro i _
        by_cases hi : E i <;> simp [hi]
      _ = 1 := S.mean_const 1
  linarith

theorem sampleEventUniform {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (E : ι → Prop) :
    sampleEvent (Sample.uniformOn s hs) E = ((s.filter E).card : ℝ) / s.card := by
  simp only [sampleEvent, Sample.mean, Sample.uniformOn, mul_ite, mul_one, mul_zero,
    ← sum_filter, sum_const, nsmul_eq_mul]
  ring

theorem uniformLawEvent (s : Finset ℕ) (hs : s.Nonempty)
    (E : ℕ → Prop) :
    (LambertDigits.Arithmetic.Model.DiscreteDistribution.uniformFinsetLaw s hs).eventMass E =
      sampleEvent (Sample.uniformOn s hs) E := by
  rw [sampleEventUniform]
  unfold LambertDigits.Arithmetic.Model.DiscreteDistribution.eventMass
  rw [tsum_eq_sum (s := s)]
  · simp only [LambertDigits.Arithmetic.Model.DiscreteDistribution.uniform_finset_law_mass, one_div]
    have heq : (∑ i ∈ s, if E i then (if i ∈ s then (s.card : ℝ)⁻¹ else 0) else 0) =
        ∑ i ∈ s, if E i then (s.card : ℝ)⁻¹ else 0 := by
      apply sum_congr rfl
      intro i hi
      simp [hi]
    rw [heq, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul, div_eq_mul_inv]
  · intro i hi
    simp [LambertDigits.Arithmetic.Model.DiscreteDistribution.uniform_finset_law_mass, hi]

/-- Paper: lem:window (Lemma F.31(c)), an exponential Markov bound on
the actual finite source, with an arbitrary real threshold.
-/
theorem sampleExponentialTail {ι : Type*} (S : Sample ι) (F : ι → ℕ)
    {C : ℝ} (hC : S.mean (fun i => (3 / 2 : ℝ) ^ F i) ≤ C) (t : ℝ) :
    sampleEvent S (fun i => t < (F i : ℝ)) ≤ C * exp (-log (3 / 2 : ℝ) * t) := by
  have hr : 0 < log (3 / 2 : ℝ) := log_pos (by norm_num)
  have heq (n : ℕ) : exp ((n : ℝ) * log (3 / 2 : ℝ)) = (3 / 2 : ℝ) ^ n := by
    rw [exp_nat_mul, exp_log (by norm_num)]
  calc
    _ ≤ S.mean (fun i => exp (-log (3 / 2 : ℝ) * t) * (3 / 2 : ℝ) ^ F i) := by
      apply S.mean_mono
      intro i _
      by_cases hi : t < (F i : ℝ)
      · rw [if_pos hi, ← heq, ← exp_add]
        apply one_le_exp_iff.mpr
        nlinarith
      · rw [if_neg hi]
        positivity
    _ = exp (-log (3 / 2 : ℝ) * t) * S.mean (fun i => (3 / 2 : ℝ) ^ F i) :=
      S.mean_const_mul _ _
    _ ≤ _ := by nlinarith [exp_pos (-log (3 / 2 : ℝ) * t)]

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.sampleExponentialTail
