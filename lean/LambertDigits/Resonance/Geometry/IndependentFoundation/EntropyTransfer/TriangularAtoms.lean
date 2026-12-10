import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.FiniteEntropy
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite weighted triangular pivot argument

The row fibres are explicit equivalences with a free radix digit. Earlier
row events are constant on such a fibre, and the current row accepts at
most one digit. A ratio bound for the actual weights then gives the full
joint atom bound by induction. Neither independence of row events nor a
joint atom estimate is assumed.
-/

namespace LambertDigits.Digits.Foundation.Pivot

open Finset

noncomputable section

attribute [local instance] Classical.propDecidable

theorem free_digit_mass_le {B : ℕ} (hB : 0 < B) (w : Fin B → ℝ)
    (hw : ∀ b, 0 ≤ w b) {C : ℝ} (hC : 0 ≤ C)
    (hratio : ∀ b b', w b ≤ C * w b') (P : Fin B → Prop)
    (hunique : ∀ b b', P b → P b' → b = b') :
    (∑ b ∈ univ.filter P, w b) ≤ C / B * ∑ b, w b := by
  classical
  by_cases hp : ∃ b, P b
  · obtain ⟨b, hb⟩ := hp
    have hfilter : univ.filter P = {b} := by
      ext b'
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hb' => hunique b' b hb' hb, fun h => h ▸ hb⟩
    rw [hfilter, sum_singleton]
    have hsum := sum_le_sum (s := (univ : Finset (Fin B)))
      (fun b' _ => hratio b b')
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum] at hsum
    have hBr : (0 : ℝ) < B := by exact_mod_cast hB
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hBr).mpr
    simpa only [mul_comm] using hsum
  · have hempty : univ.filter P = ∅ := by
      ext b
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun hb => hp ⟨b, hb⟩
    rw [hempty, sum_empty]
    exact mul_nonneg (div_nonneg hC (by positivity)) (sum_nonneg fun b _ => hw b)

theorem fibre_event_mass_le {Ω β : Type*} [Fintype Ω] [Fintype β]
    {B : ℕ} (hB : 0 < B) (E : Ω ≃ β × Fin B) (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) {C : ℝ} (hC : 0 ≤ C)
    (hratio : ∀ z b b', w (E.symm (z, b)) ≤ C * w (E.symm (z, b')))
    (P Q : Ω → Prop)
    (hP : ∀ z b b', P (E.symm (z, b)) ↔ P (E.symm (z, b')))
    (hQ : ∀ z b b', Q (E.symm (z, b)) → Q (E.symm (z, b')) → b = b') :
    (∑ x ∈ univ.filter (fun x => P x ∧ Q x), w x) ≤
      C / B * ∑ x ∈ univ.filter P, w x := by
  classical
  simp only [sum_filter]
  rw [← E.symm.sum_comp (fun x => if P x ∧ Q x then w x else 0),
    ← E.symm.sum_comp (fun x => if P x then w x else 0),
    Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum
  intro z hz
  let b0 : Fin B := ⟨0, hB⟩
  by_cases hp : P (E.symm (z, b0))
  · have hpa (b : Fin B) : P (E.symm (z, b)) := (hP z b b0).2 hp
    simp only [hpa, true_and, if_true]
    simpa only [sum_filter] using free_digit_mass_le hB
      (fun b => w (E.symm (z, b))) (fun b => hw _) hC (hratio z)
      (fun b => Q (E.symm (z, b))) (hQ z)
  · have hpa (b : Fin B) : ¬ P (E.symm (z, b)) :=
      fun hb => hp ((hP z b b0).1 hb)
    simp only [hpa, false_and, if_false, sum_const_zero, mul_zero, le_refl]

/-- The first `n` row constraints, with the row indices ordered causally. -/
def rowPrefix {Ω : Type*} {R : ℕ} (row : Fin R → Ω → Prop) (n : ℕ) (x : Ω) : Prop :=
  ∀ r : Fin R, r.val < n → row r x

theorem rowPrefix_zero {Ω : Type*} {R : ℕ} (row : Fin R → Ω → Prop) (x : Ω) :
    rowPrefix row 0 x := by
  intro r hr
  omega

theorem rowPrefix_succ {Ω : Type*} {R n : ℕ} (hn : n < R)
    (row : Fin R → Ω → Prop) (x : Ω) :
    rowPrefix row (n + 1) x ↔ rowPrefix row n x ∧ row ⟨n, hn⟩ x := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (by omega), h ⟨n, hn⟩ (by simp)⟩
  · rintro ⟨h, hnrow⟩ r hr
    by_cases hlt : r.val < n
    · exact h r hlt
    · have heq : r = ⟨n, hn⟩ := by
        apply Fin.ext
        change r.val = n
        omega
      simpa only [heq] using hnrow

/-- Actual joint mass from one explicitly free, weight-comparable digit per
row. Different rows may reuse a site, but the causal invariance is required. -/
theorem triangular_mass_le {Ω : Type*} [Fintype Ω] {B R : ℕ}
    (hB : 0 < B) (β : Fin R → Type*) [∀ r, Fintype (β r)]
    (E : ∀ r, Ω ≃ β r × Fin B) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    {C : ℝ} (hC : 0 ≤ C)
    (hratio : ∀ r z b b', w ((E r).symm (z, b)) ≤ C * w ((E r).symm (z, b')))
    (row : Fin R → Ω → Prop)
    (hcausal : ∀ r j, j.val < r.val → ∀ z b b',
      row j ((E r).symm (z, b)) ↔ row j ((E r).symm (z, b')))
    (hunique : ∀ r z b b', row r ((E r).symm (z, b)) →
      row r ((E r).symm (z, b')) → b = b') :
    (∑ x ∈ univ.filter (fun x => ∀ r, row r x), w x) ≤
      (C / B) ^ R * ∑ x, w x := by
  classical
  have hprefix : ∀ n, n ≤ R →
      (∑ x ∈ univ.filter (rowPrefix row n), w x) ≤
        (C / B) ^ n * ∑ x, w x := by
    intro n
    induction n with
    | zero =>
      intro hn
      simp only [rowPrefix_zero, filter_true, pow_zero, one_mul, le_refl]
    | succ n ih =>
      intro hn
      have hnR : n < R := by omega
      let r : Fin R := ⟨n, hnR⟩
      have hc := fibre_event_mass_le hB (E r) w hw hC (hratio r)
        (rowPrefix row n) (row r)
        (by
          intro z b b'
          constructor <;> intro h j hj
          · exact (hcausal r j hj z b b').1 (h j hj)
          · exact (hcausal r j hj z b b').2 (h j hj))
        (hunique r)
      have hcs : (∑ x ∈ univ.filter (rowPrefix row (n + 1)), w x) ≤
          C / B * ∑ x ∈ univ.filter (rowPrefix row n), w x := by
        simpa only [rowPrefix_succ hnR row] using hc
      calc
        _ ≤ C / B * ∑ x ∈ univ.filter (rowPrefix row n), w x := hcs
        _ ≤ C / B * ((C / B) ^ n * ∑ x, w x) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (div_nonneg hC (by positivity))
        _ = (C / B) ^ (n + 1) * ∑ x, w x := by rw [pow_succ]; ring
  have hfinal : rowPrefix row R = fun x => ∀ r, row r x := by
    funext x
    apply propext
    exact ⟨fun h r => h r r.isLt, fun h r _ => h r⟩
  simpa only [hfinal] using hprefix R le_rfl

end
end LambertDigits.Digits.Foundation.Pivot
