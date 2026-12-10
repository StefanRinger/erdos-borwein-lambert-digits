import LambertDigits.Arithmetic.Model.ModelData
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform maximal-atom theorem for the Poisson field

The deliberately nonsharp constant 2 suffices for every arithmetic
connection. The proofs use the mass recurrence, the mode floor μ,
and the already available lower Stirling bound.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Arithmetic.Model
open PaperParameter

theorem poisson_mass_nonneg {mu : ℝ} (hmu : 0 ≤ mu) (k : ℕ) :
    0 ≤ poissonMass mu k := by
  unfold poissonMass
  positivity

/-- Poisson masses sum to exactly one; the exponential series gives this
identity even before the nonnegativity condition is imposed. -/
theorem poisson_mass_has_sum (mu : ℝ) : HasSum (poissonMass mu) 1 := by
  have h : HasSum (fun n : ℕ => mu ^ n / (n.factorial : ℝ)) (Real.exp mu) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp mu
  have hmul := h.mul_left (Real.exp (-mu))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  change HasSum (fun n : ℕ => Real.exp (-mu) * mu ^ n / (n.factorial : ℝ)) 1
  simpa only [mul_div_assoc] using hmul

/-- The raw Poisson law for the model coupling, with established normalization. -/
def poissonDistribution (mu : ℝ) (hmu : 0 ≤ mu) : DiscreteDistribution ℕ where
  mass := poissonMass mu
  nonneg := poisson_mass_nonneg hmu
  sum := poisson_mass_has_sum mu

/-- The recurrence without division by the parameter. -/
theorem poisson_mass_succ_mul (mu : ℝ) (k : ℕ) :
    (k + 1 : ℝ) * poissonMass mu (k + 1) = mu * poissonMass mu k := by
  unfold poissonMass
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hk, hk1]

theorem poisson_mass_le_succ {mu : ℝ} (hmu : 0 ≤ mu) (k : ℕ)
    (hk : (k + 1 : ℝ) ≤ mu) :
    poissonMass mu k ≤ poissonMass mu (k + 1) := by
  have hr := poisson_mass_succ_mul mu k
  have hp := poisson_mass_nonneg hmu k
  have hm := mul_le_mul_of_nonneg_right hk hp
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  nlinarith

theorem poisson_mass_succ_le {mu : ℝ} (hmu : 0 ≤ mu) (k : ℕ)
    (hk : mu ≤ (k + 1 : ℝ)) :
    poissonMass mu (k + 1) ≤ poissonMass mu k := by
  have hr := poisson_mass_succ_mul mu k
  have hp := poisson_mass_nonneg hmu k
  have hm := mul_le_mul_of_nonneg_right hk hp
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  nlinarith

/-- The value floor μ is a mode even for an integer parameter. -/
theorem poisson_mass_le_mode {mu : ℝ} (hmu : 0 ≤ mu) (k : ℕ) :
    poissonMass mu k ≤ poissonMass mu ⌊mu⌋₊ := by
  let m := ⌊mu⌋₊
  have hup : Monotone (fun n : ℕ => poissonMass mu (min n m)) := by
    apply monotone_nat_of_le_succ
    intro n
    by_cases hn : n < m
    · have hn1 : n + 1 ≤ m := Nat.succ_le_of_lt hn
      rw [min_eq_left hn.le, min_eq_left hn1]
      apply poisson_mass_le_succ hmu
      have hnm : (n + 1 : ℝ) ≤ m := by exact_mod_cast hn1
      exact hnm.trans (Nat.floor_le hmu)
    · have hmn : m ≤ n := Nat.le_of_not_gt hn
      rw [min_eq_right hmn, min_eq_right (hmn.trans (Nat.le_succ n))]
  rcases le_total k m with hkm | hmk
  · simpa only [min_eq_left hkm, min_self] using hup hkm
  · have hdown : AntitoneOn (poissonMass mu) {n : ℕ | m ≤ n} := by
      apply antitoneOn_nat_Ici_of_succ_le
      intro n hn
      apply poisson_mass_succ_le hmu
      have hnm : (m : ℝ) ≤ n := by exact_mod_cast hn
      have hf : mu < (m : ℝ) + 1 := Nat.lt_floor_add_one mu
      linarith
    exact hdown (show m ≤ m from le_rfl) hmk hmk

/-- For fixed k, the Poisson mass as a function of its parameter is maximal at μ=k. -/
theorem poisson_mass_le_self_mean {mu : ℝ} (hmu : 0 < mu)
    {k : ℕ} (hk : 0 < k) :
    poissonMass mu k ≤ poissonMass (k : ℝ) k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog := Real.log_le_sub_one_of_pos (div_pos hmu hkR)
  rw [Real.log_div hmu.ne' hkR.ne'] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hkR.le
  have hcancel : (k : ℝ) * (mu / k - 1) = mu - k := by
    field_simp [hkR.ne']
  rw [hcancel] at hm
  have he : -mu + (k : ℝ) * Real.log mu ≤
      -(k : ℝ) + (k : ℝ) * Real.log k := by nlinarith
  have hnum := Real.exp_le_exp.mpr he
  simp only [Real.exp_add, Real.exp_nat_mul, Real.exp_log hmu, Real.exp_log hkR] at hnum
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-- Stirling at the matching mean, initially with the simple bound 1/sqrt k. -/
theorem poisson_mass_self_mean_le {k : ℕ} (hk : 0 < k) :
    poissonMass (k : ℝ) k ≤ 1 / Real.sqrt k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hfact : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hsqrt : 0 < Real.sqrt k := Real.sqrt_pos.2 hkR
  have harg : (k : ℝ) ≤ 2 * Real.pi * k := by
    have hpi := Real.pi_gt_three
    nlinarith
  have hs := Real.sqrt_le_sqrt harg
  have ha : 0 ≤ ((k : ℝ) / Real.exp 1) ^ k := by positivity
  have hbound := (mul_le_mul_of_nonneg_right hs ha).trans (Stirling.le_factorial_stirling k)
  have heq : Real.exp (-(k : ℝ)) * (k : ℝ) ^ k =
      ((k : ℝ) / Real.exp 1) ^ k := by
    rw [div_pow, Real.exp_one_pow, Real.exp_neg]
    ring
  unfold poissonMass
  rw [heq]
  apply (div_le_div_iff₀ hfact hsqrt).2
  simpa only [one_mul, mul_one, mul_comm] using hbound

/-- The uniform maximal-atom theorem sufficient for the arithmetic connection. -/
theorem poisson_mass_le_two_div_sqrt {mu : ℝ} (hmu : 2 ≤ mu) (k : ℕ) :
    poissonMass mu k ≤ 2 / Real.sqrt mu := by
  have hmu0 : 0 < mu := by linarith
  let m := ⌊mu⌋₊
  have hm : 0 < m := Nat.floor_pos.mpr (by linarith)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hm)
  have hfloor : mu < (m : ℝ) + 1 := Nat.lt_floor_add_one mu
  have hsmall : mu ≤ 4 * (m : ℝ) := by linarith
  have hsqrt : Real.sqrt mu ≤ 2 * Real.sqrt m := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hmR.le]
  calc
    poissonMass mu k ≤ poissonMass mu m := poisson_mass_le_mode hmu0.le k
    _ ≤ poissonMass (m : ℝ) m := poisson_mass_le_self_mean hmu0 hm
    _ ≤ 1 / Real.sqrt m := poisson_mass_self_mean_le hm
    _ ≤ 2 / Real.sqrt mu := by
      apply (div_le_div_iff₀ (Real.sqrt_pos.2 hmR) (Real.sqrt_pos.2 hmu0)).2
      simpa only [one_mul] using hsqrt

/-- Uniformity over all atoms, with an explicit real-scale quantifier. -/
theorem poisson_atom_threshold (mu : ℝ → ℝ) (hmu : Tendsto mu atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ k : ℕ, poissonMass (mu Y) k ≤ ε := by
  have hb : Tendsto (fun Y => 2 / Real.sqrt (mu Y)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hmu)
  have he : ∀ᶠ Y in atTop, 2 / Real.sqrt (mu Y) < ε :=
    hb.eventually (gt_mem_nhds hε)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp ((hmu.eventually_ge_atTop 2).and he)
  refine ⟨Y₀, fun Y hY k => ?_⟩
  exact (poisson_mass_le_two_div_sqrt (hY₀ Y hY).1 k).trans (hY₀ Y hY).2.le

#print axioms poisson_mass_has_sum
#print axioms poisson_mass_le_two_div_sqrt
#print axioms poisson_atom_threshold

end LambertDigits.Arithmetic.Model
