import LambertDigits.Normality.Divergence.ZeroEndpoints

/-! # A common integer base for an entire dependent family

The construction requires one base common to all active values.
The pairwise common-power theorem alone does not provide that base. We
choose the smallest integer root of the fixed expansion base and prove
that it works for every dependent value, even for an infinite family.
-/

noncomputable section
open scoped Classical

namespace LambertDigits.MultiValue.Model

/-- every family of integers at least two,
each multiplicatively dependent on B, consists of powers of one common
integer base. The base is chosen from B alone.
-/
theorem dependent_family_common_base {ι : Type*} (B : ℕ) (hB : 2 ≤ B)
    (a : ι → ℕ) (ha : ∀ i, 2 ≤ a i)
    (hdep : ∀ i, ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ (a i) ^ u = B ^ v) :
    ∃ c t : ℕ, 2 ≤ c ∧ 1 ≤ t ∧ B = c ^ t ∧
      ∃ exponent : ι → ℕ, (∀ i, 1 ≤ exponent i) ∧
        (∀ i, a i = c ^ exponent i) := by
  have hex : ∃ c : ℕ, 2 ≤ c ∧ ∃ t : ℕ, 1 ≤ t ∧ B = c ^ t :=
    ⟨B, hB, 1, by decide, by simp⟩
  let c := Nat.find hex
  obtain ⟨hc, t, ht, hBc⟩ := Nat.find_spec hex
  have hc' : 2 ≤ c := hc
  have hBc' : B = c ^ t := hBc
  have hroot : ∀ i, ∃ e : ℕ, 1 ≤ e ∧ a i = c ^ e := by
    intro i
    obtain ⟨u, v, hu, hv, hav⟩ := hdep i
    have hac : (a i) ^ u = c ^ (t * v) := by
      calc
        _ = B ^ v := hav
        _ = _ := by rw [hBc', pow_mul]
    obtain ⟨d, e, s, hd, he, hs, hai, hcd⟩ :=
      LambertDigits.Normality.Divergence.commonPowerOfEqualPowers (ha i) hc' hu
        (Nat.mul_pos ht hv : 1 ≤ t * v) hac
    have hBd : B = d ^ (s * t) := by
      rw [hBc', hcd, pow_mul]
    have hcd_le : c ≤ d := Nat.find_min' hex
      ⟨hd, s * t, Nat.mul_pos hs ht, hBd⟩
    have hdc_le : d ≤ c := by
      rw [hcd]
      exact Nat.le_pow (by omega)
    have hdc : d = c := Nat.le_antisymm hdc_le hcd_le
    exact ⟨e, he, by simpa only [hdc] using hai⟩
  choose exponent hexponent hvalues using hroot
  exact ⟨c, t, hc', ht, hBc', exponent, hexponent, hvalues⟩

/-- the same simultaneous common-base reduction
using the independence predicate of the existing normality theorem.
-/
theorem common_base_of_no_independent_value {ι : Type*} (B : ℕ) (hB : 2 ≤ B)
    (a : ι → ℕ) (ha : ∀ i, 2 ≤ a i)
    (hdep : ∀ i, ¬ LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (a i) B) :
    ∃ c t : ℕ, 2 ≤ c ∧ 1 ≤ t ∧ B = c ^ t ∧
      ∃ exponent : ι → ℕ, (∀ i, 1 ≤ exponent i) ∧
        (∀ i, a i = c ^ exponent i) := by
  apply dependent_family_common_base B hB a ha
  intro i
  have h := hdep i
  simp only [LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent,
    not_forall, not_not, not_imp] at h
  obtain ⟨u, v, hu, hv, heq⟩ := h
  exact ⟨u, v, by omega, by omega, heq⟩

end LambertDigits.MultiValue.Model
