import LambertDigits.Certificates.E2CalculationConvolutions

/-! A positive subinvariant vector replaces repeated finite carry updates. -/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

theorem e2Kernel_mul_right (C : ℕ) (op : ℕ → ℕ → ℕ)
    (w v : Fin (C + 1) → ℚ) (b : ℚ) (n : Fin (C + 1)) :
    e2Kernel C op w (fun c => b * v c) n = b * e2Kernel C op w v n := by
  unfold e2Kernel
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro c hc
  split_ifs <;> ring

/-- Only the finite one-step subinvariance and the initial lower histogram are needed. -/
theorem e2Carry_subinvariant_hist_lower (C m : ℕ)
    (w v : Fin (C + 1) → ℚ) (hw : ∀ c, 0 ≤ w c) (hv : ∀ c, 0 ≤ v c)
    (b : ℚ) (hb : 0 ≤ b)
    (hstart : ∀ c, v c ≤ e2FiniteCarryCoefficient C m w c.val)
    (hstep : ∀ c, b * v c ≤ e2Kernel C (fun s z => (s + z) / 2) w v c)
    (h : ℕ) (c : Fin (C + 1)) :
    b ^ h * v c ≤ e2FiniteCarryCoefficient C (m + h) w c.val := by
  induction h generalizing c with
  | zero => simpa using hstart c
  | succ h ih =>
      calc
        b ^ (h + 1) * v c = b ^ h * (b * v c) := by ring
        _ ≤ b ^ h * e2Kernel C (fun s z => (s + z) / 2) w v c :=
          mul_le_mul_of_nonneg_left (hstep c) (pow_nonneg hb h)
        _ = e2Kernel C (fun s z => (s + z) / 2) w (fun z => b ^ h * v z) c :=
          (e2Kernel_mul_right _ _ _ _ _ _).symm
        _ ≤ e2Kernel C (fun s z => (s + z) / 2) w
            (fun z => e2FiniteCarryCoefficient C (m + h) w z.val) c :=
          e2Kernel_mono C _ hw (fun z => mul_nonneg (pow_nonneg hb h) (hv z))
            (fun _ => le_rfl) ih c
        _ ≤ e2FiniteCarryCoefficient C (m + h + 1) w c.val :=
          e2CarryKernel_le_finiteCarry C (m + h) w hw c
        _ = e2FiniteCarryCoefficient C (m + (h + 1)) w c.val := by rw [Nat.add_assoc]

theorem e2Carry_subinvariant_test_lower (C m : ℕ)
    (w v : Fin (C + 1) → ℚ) (hw : ∀ c, 0 ≤ w c) (hv : ∀ c, 0 ≤ v c)
    (b : ℚ) (hb : 0 ≤ b)
    (hstart : ∀ c, v c ≤ e2FiniteCarryCoefficient C m w c.val)
    (hstep : ∀ c, b * v c ≤ e2Kernel C (fun s z => (s + z) / 2) w v c)
    (h : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    b ^ h * (∑ c : Fin (C + 1), if P c.val then v c else 0) ≤
      ∑ a : Fin (m + h) → Fin (C + 1),
        if P (carryNat (m + h) (boundedColumnVector a)) then ∏ j, w (a j) else 0 := by
  let test : ℕ → ℚ := fun n => if P n then 1 else 0
  have ht (n : ℕ) : 0 ≤ test n := by dsimp [test]; split_ifs <;> norm_num
  have ha (a : Fin (m + h) → Fin (C + 1)) : 0 ≤ ∏ j, w (a j) :=
    Finset.prod_nonneg fun j _ => hw (a j)
  calc
    _ = ∑ c : Fin (C + 1), (b ^ h * v c) * test c.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      dsimp [test]
      split_ifs <;> simp
    _ ≤ ∑ c : Fin (C + 1), e2FiniteCarryCoefficient C (m + h) w c.val * test c.val := by
      apply Finset.sum_le_sum
      intro c hc
      exact mul_le_mul_of_nonneg_right
        (e2Carry_subinvariant_hist_lower C m w v hw hv b hb hstart hstep h c) (ht c.val)
    _ ≤ ∑ a : Fin (m + h) → Fin (C + 1),
        (∏ j, w (a j)) * test (carryNat (m + h) (boundedColumnVector a)) :=
      e2NatFiber_sum_le C _ ha test ht
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      dsimp [test]
      split_ifs <;> simp

/-- An integer certificate can use an already downward-rounded one-step update. -/
theorem e2CarryGrid_subinvariant_step (S C A B : ℕ) (hS : 0 < S) (hB : 0 < B)
    (w v : Fin (C + 1) → ℕ)
    (hstep : ∀ c, A * v c ≤ B * e2RoundedCarry S C w v c)
    (c : Fin (C + 1)) :
    ((A : ℚ) / B) * e2GridWeight S C v c ≤
      e2Kernel C (fun s z => (s + z) / 2)
        (e2GridWeight S C w) (e2GridWeight S C v) c := by
  have hB' : (0 : ℚ) < B := by exact_mod_cast hB
  have hS' : (0 : ℚ) < S := by exact_mod_cast hS
  have hstep' : (A : ℚ) * v c ≤ B * e2RoundedCarry S C w v c := by
    exact_mod_cast hstep c
  have h : ((A : ℚ) / B) * e2GridWeight S C v c ≤
      e2GridWeight S C (e2RoundedCarry S C w v) c := by
    unfold e2GridWeight
    rw [← mul_div_assoc]
    apply (div_le_div_iff_of_pos_right hS').mpr
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hB').mpr (by simpa [mul_comm] using hstep')
  exact h.trans (by
    rw [e2RoundedCarry_eq]
    exact e2RoundedKernel_le S C hS _ w v c)

theorem e2CarryGrid_subinvariant_test_lower (S C A B : ℕ)
    (hS : 0 < S) (hB : 0 < B) (w v : Fin (C + 1) → ℕ) (m h : ℕ)
    (hstart : ∀ c, v c ≤ e2CarryGrid S C w m c)
    (hstep : ∀ c, A * v c ≤ B * e2RoundedCarry S C w v c)
    (P : ℕ → Prop) [DecidablePred P] :
    ((A : ℚ) / B) ^ h *
        (((∑ c : Fin (C + 1), if P c.val then v c else 0 : ℕ) : ℚ) / S) ≤
      ∑ a : Fin (m + h) → Fin (C + 1),
        if P (carryNat (m + h) (boundedColumnVector a)) then
          ∏ j, e2GridWeight S C w (a j) else 0 := by
  have hstart' (c : Fin (C + 1)) : e2GridWeight S C v c ≤
      e2FiniteCarryCoefficient C m (e2GridWeight S C w) c.val := by
    apply le_trans ?_ (e2CarryGrid_hist_lower S C hS w m c)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hstart c) (Nat.cast_nonneg _)
  have hh := e2Carry_subinvariant_test_lower C m
    (e2GridWeight S C w) (e2GridWeight S C v)
    (e2GridWeight_nonneg _ _ _) (e2GridWeight_nonneg _ _ _)
    ((A : ℚ) / B) (by positivity) hstart'
    (e2CarryGrid_subinvariant_step S C A B hS hB w v hstep) h P
  convert hh using 1
  congr 1
  simp only [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c hc
  split_ifs <;> simp [e2GridWeight]

end LambertDigits.Certificates

#print axioms LambertDigits.Certificates.e2Carry_subinvariant_hist_lower
#print axioms LambertDigits.Certificates.e2CarryGrid_subinvariant_test_lower
