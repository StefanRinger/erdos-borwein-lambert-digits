import LambertDigits.Probability.Entropy
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # The binary entropy conclusion in the void change of measure
-/
noncomputable section
open scoped BigOperators
open Finset Real
namespace LambertDigits.Probability

/-- Our explicit formula is Mathlib binary entropy in nats. -/
theorem binary_entropy_eq_bin_entropy (u : ℝ) : binaryEntropy u = binEntropy u := by
  simp only [binaryEntropy, binEntropy, log_inv]
  ring

/-- The binary KL cost bound needed for the void conclusion. -/
theorem kl_event_cost {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1)
    (hpq : absoluteContinuous p q) (B : Finset α) :
    let u := ∑ a ∈ B, p a
    let v := ∑ a ∈ B, q a
    u * log (1 / v) - binaryEntropy u ≤ kl p q := by
  classical
  let u := ∑ a ∈ B, p a
  let v := ∑ a ∈ B, q a
  change u * log (1 / v) - binaryEntropy u ≤ kl p q
  have huI := event_mass_mem_icc hp hp1 B
  have hvI := event_mass_mem_icc hq hq1 B
  have hb := kl_binary hp hq hp1 hq1 hpq B
  change u * log (u / v) + (1 - u) * log ((1 - u) / (1 - v)) ≤ kl p q at hb
  by_cases hu0 : u = 0
  · simpa [hu0] using kl_nonneg hp hq hp1 hq1 hpq
  by_cases hu1 : u = 1
  · simpa [hu1] using hb
  have hu : 0 < u := lt_of_le_of_ne huI.1 (Ne.symm hu0)
  have huc : 0 < 1 - u := sub_pos.2 (lt_of_le_of_ne huI.2 hu1)
  have hv : 0 < v := event_mass_pos_of_ac hp hq hpq B hu
  have hvc : 0 < 1 - v := by
    let C := univ.filter (fun a => a ∉ B)
    have hfilter : univ.filter (fun a => a ∈ B) = B := by ext a; simp
    have hsplit (g : α → ℝ) : (∑ a ∈ B, g a) + (∑ a ∈ C, g a) = ∑ a, g a := by
      simpa only [hfilter] using sum_filter_add_sum_filter_not univ (fun a => a ∈ B) g
    have hpC : (∑ a ∈ C, p a) = 1 - u := by
      have h := hsplit p
      rw [hp1] at h
      dsimp only [u]
      linarith
    have hqC : (∑ a ∈ C, q a) = 1 - v := by
      have h := hsplit q
      rw [hq1] at h
      dsimp only [v]
      linarith
    rw [← hqC]
    apply event_mass_pos_of_ac hp hq hpq C
    rwa [hpC]
  rw [log_div hu.ne' hv.ne', log_div huc.ne' hvc.ne'] at hb
  have hnonpos : (1 - u) * log (1 - v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos huc.le (log_nonpos hvc.le (by have hh : 0 ≤ v := hvI.1; linarith))
  simp only [one_div, log_inv, binaryEntropy]
  nlinarith

/-- The finite binary conclusion from the costs of the measure change,
Proposition. Here `p` is the new law Q and `q` the original law P.
-/
theorem void_lower_of_kl {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1)
    (hpq : absoluteContinuous p q) (B : Finset α) {κ α₀ : ℝ}
    (hκ : kl p q ≤ κ) (hα : 1 / 2 ≤ α₀)
    (hαB : α₀ ≤ ∑ a ∈ B, p a) :
    exp (-(κ + binaryEntropy α₀) / α₀) ≤ ∑ a ∈ B, q a := by
  let u := ∑ a ∈ B, p a
  let v := ∑ a ∈ B, q a
  have huI := event_mass_mem_icc hp hp1 B
  have hvI := event_mass_mem_icc hq hq1 B
  have hαpos : 0 < α₀ := by linarith
  have hu : 0 < u := hαpos.trans_le hαB
  have hv : 0 < v := event_mass_pos_of_ac hp hq hpq B hu
  have hαone : α₀ ≤ 1 := hαB.trans huI.2
  have hEnt : binaryEntropy u ≤ binaryEntropy α₀ := by
    rw [binary_entropy_eq_bin_entropy, binary_entropy_eq_bin_entropy]
    apply binEntropy_strictAntiOn.antitoneOn
    · exact ⟨by simpa only [one_div] using hα, hαone⟩
    · exact ⟨by simpa only [one_div] using hα.trans hαB, huI.2⟩
    · exact hαB
  have hc := kl_event_cost hp hq hp1 hq1 hpq B
  change u * log (1 / v) - binaryEntropy u ≤ kl p q at hc
  have hlog : 0 ≤ log (1 / v) := by
    rw [one_div, log_inv]
    exact neg_nonneg.2 (log_nonpos hv.le hvI.2)
  have hmul := mul_le_mul_of_nonneg_right hαB hlog
  have hcost : α₀ * log (1 / v) ≤ κ + binaryEntropy α₀ := by linarith
  have hlower : -(κ + binaryEntropy α₀) / α₀ ≤ log v := by
    apply (div_le_iff₀ hαpos).2
    rw [one_div, log_inv] at hcost
    nlinarith
  exact (le_log_iff_exp_le hv).1 hlower

end LambertDigits.Probability
