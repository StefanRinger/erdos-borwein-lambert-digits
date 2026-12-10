import LambertDigits.Transcendence.LinearForms.Basis
import Mathlib.Tactic.LinearCombination

/-! # An elementary quadratic Kummer argument

Neither saturation nor a logarithmic bound is assumed here.
-/

noncomputable section

open scoped BigOperators

namespace LambertDigits.Transcendence.LinearForms

/-- If x lies outside a subfield, 1 and x are linearly independent. -/
theorem affine_eq_zero_of_not_mem (K : Subfield ℝ) {x a b : ℝ}
    (hx : x ∉ K) (ha : a ∈ K) (hb : b ∈ K) (h : a + b * x = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb0 : b = 0
  · simpa [hb0] using h
  · exfalso
    apply hx
    have heq : x = -a / b := (eq_div_iff hb0).mpr (by nlinarith [h])
    rw [heq]
    exact K.div_mem (K.neg_mem ha) hb

/-- If x² and y² lie in the subfield but x, y, and xy do not,
then y is no affine combination of 1 and x over the subfield. -/
theorem quadratic_not_affine (K : Subfield ℝ) {x y : ℝ}
    (hx2 : x ^ 2 ∈ K) (hy2 : y ^ 2 ∈ K)
    (hx : x ∉ K) (hy : y ∉ K) (hxy : x * y ∉ K)
    {e f : ℝ} (he : e ∈ K) (hf : f ∈ K) : y ≠ e + f * x := by
  intro heq
  have hc : e ^ 2 + f ^ 2 * x ^ 2 - y ^ 2 ∈ K :=
    K.sub_mem (K.add_mem (K.pow_mem he 2) (K.mul_mem (K.pow_mem hf 2) hx2)) hy2
  have htwo : (2 : ℝ) ∈ K := by simpa using K.add_mem K.one_mem K.one_mem
  have hd : 2 * e * f ∈ K := K.mul_mem (K.mul_mem htwo he) hf
  have hz : (e ^ 2 + f ^ 2 * x ^ 2 - y ^ 2) + (2 * e * f) * x = 0 := by
    rw [heq]
    ring
  have hef : e * f = 0 := by
    have hh := (affine_eq_zero_of_not_mem K hx hc hd hz).2
    nlinarith
  rcases mul_eq_zero.mp hef with he0 | hf0
  · apply hxy
    have hxy_eq : x * y = f * x ^ 2 := by rw [heq, he0]; ring
    rw [hxy_eq]
    exact K.mul_mem hf hx2
  · apply hy
    simpa [heq, hf0] using he

/-- Explicit four-term conclusion without extension-degree or
Galois theory: a+b x+c y+d xy=0 forces every coefficient to vanish. -/
theorem quadratic_four_coefficients_eq_zero (K : Subfield ℝ) {x y : ℝ}
    (hx2 : x ^ 2 ∈ K) (hy2 : y ^ 2 ∈ K)
    (hx : x ∉ K) (hy : y ∉ K) (hxy : x * y ∉ K)
    {a b c d : ℝ} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    (h : a + b * x + c * y + d * x * y = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  by_cases hB : c + d * x = 0
  · obtain ⟨hc0, hd0⟩ := affine_eq_zero_of_not_mem K hx hc hd hB
    have hA : a + b * x = 0 := by simpa [hc0, hd0] using h
    obtain ⟨ha0, hb0⟩ := affine_eq_zero_of_not_mem K hx ha hb hA
    exact ⟨ha0, hb0, hc0, hd0⟩
  · exfalso
    have hBminus : c - d * x ≠ 0 := by
      intro hzero
      have hzero' : c + (-d) * x = 0 := by nlinarith
      obtain ⟨hc0, hd0⟩ := affine_eq_zero_of_not_mem K hx hc (K.neg_mem hd) hzero'
      apply hB
      have hd0' : d = 0 := neg_eq_zero.mp hd0
      simp [hc0, hd0']
    let n : ℝ := c ^ 2 - d ^ 2 * x ^ 2
    have hn : n ∈ K := K.sub_mem (K.pow_mem hc 2) (K.mul_mem (K.pow_mem hd 2) hx2)
    have hn0 : n ≠ 0 := by
      have heq : n = (c + d * x) * (c - d * x) := by dsimp [n]; ring
      rw [heq]
      exact mul_ne_zero hB hBminus
    let e : ℝ := (-a * c + b * d * x ^ 2) / n
    let f : ℝ := (a * d - b * c) / n
    have he : e ∈ K := K.div_mem
      (K.add_mem (K.mul_mem (K.neg_mem ha) hc) (K.mul_mem (K.mul_mem hb hd) hx2)) hn
    have hf : f ∈ K := K.div_mem (K.sub_mem (K.mul_mem ha hd) (K.mul_mem hb hc)) hn
    apply quadratic_not_affine K hx2 hy2 hx hy hxy he hf
    dsimp [e, f]
    field_simp
    dsimp [n]
    linear_combination (c - d * x) * h

/-- K-linear independence with exactly the indexing used later. -/
theorem quadratic_four_linearIndependent (K : Subfield ℝ) {x y : ℝ}
    (hx2 : x ^ 2 ∈ K) (hy2 : y ^ 2 ∈ K)
    (hx : x ∉ K) (hy : y ∉ K) (hxy : x * y ∉ K) :
    LinearIndependent K (fun e : Fin 2 × Fin 2 => x ^ (e.1 : ℕ) * y ^ (e.2 : ℕ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hzero e
  have hz : (c (0, 0) : ℝ) + (c (1, 0) : ℝ) * x +
      (c (0, 1) : ℝ) * y + (c (1, 1) : ℝ) * x * y = 0 := by
    simpa [Fintype.sum_prod_type, Fin.sum_univ_two, Subfield.smul_def, add_assoc,
      add_comm, add_left_comm, mul_assoc] using hzero
  obtain ⟨h00, h10, h01, h11⟩ := quadratic_four_coefficients_eq_zero K hx2 hy2 hx hy hxy
    (c (0, 0)).property (c (1, 0)).property (c (0, 1)).property (c (1, 1)).property hz
  obtain ⟨e1, e2⟩ := e
  fin_cases e1 <;> fin_cases e2 <;> apply Subtype.ext <;> assumption

/-- The square-root version for the saturation reduction. -/
theorem sqrt_pair_linearIndependent (K : Subfield ℝ) {u v : ℝ}
    (hu : u ∈ K) (hv : v ∈ K) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hru : Real.sqrt u ∉ K) (hrv : Real.sqrt v ∉ K)
    (hruv : Real.sqrt (u * v) ∉ K) :
    LinearIndependent K (fun e : Fin 2 × Fin 2 =>
      Real.sqrt u ^ (e.1 : ℕ) * Real.sqrt v ^ (e.2 : ℕ)) := by
  apply quadratic_four_linearIndependent K
  · simpa only [Real.sq_sqrt hu0] using hu
  · simpa only [Real.sq_sqrt hv0] using hv
  · exact hru
  · exact hrv
  · simpa only [Real.sqrt_mul hu0] using hruv

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.affine_eq_zero_of_not_mem
#print axioms LambertDigits.Transcendence.LinearForms.quadratic_not_affine
#print axioms LambertDigits.Transcendence.LinearForms.quadratic_four_coefficients_eq_zero
#print axioms LambertDigits.Transcendence.LinearForms.quadratic_four_linearIndependent
#print axioms LambertDigits.Transcendence.LinearForms.sqrt_pair_linearIndependent
