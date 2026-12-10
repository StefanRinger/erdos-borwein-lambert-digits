import LambertDigits.Pisot.Effective.GridSearch
import LambertDigits.Pisot.Rates.ParryConstantsExtraction

/-! # A primitive recursive program for rational Parry constants -/

namespace LambertDigits.Pisot.Rates.Effective
open Primrec

theorem L_primrec : Primrec L :=
  nat_mul.comp Grid.prR (Grid.natPower.comp
    (nat_mul.comp (nat_mul.comp (const 2) Grid.prR)
      (nat_add.comp (const 1) (nat_mul.comp Grid.prR Grid.prJ)))
    (Grid.natPower.comp Grid.prR (const 2)))

theorem M_primrec : Primrec M :=
  Grid.natPower.comp (const 2) (Grid.natPower.comp L_primrec (const 2))

theorem V_primrec : Primrec V :=
  Grid.natPower.comp (nat_mul.comp Grid.prR L_primrec) M_primrec

/-- The Parry decoder uses an even code for a nonnegative numerator
and a denominator offset by one. -/
def fractionCode (a b : ℕ) : ℕ := Nat.pair (2 * a) (b - 1)

theorem fractionCode_primrec : Primrec₂ fractionCode :=
  Primrec₂.natPair.comp₂ (nat_mul.comp₂ (.const 2) .left)
    (nat_sub.comp₂ .right (.const 1))

/-- Three encoded fractions in the order Gibbs constant, prefactor, rate. -/
def parryProgram (l m v : ℕ → ℕ) (n : ℕ) : ℕ :=
  let d := 2 * m n * v n
  Nat.pair (fractionCode 1 (v n * l n))
    (Nat.pair (fractionCode (2 * v n) 1) (fractionCode (d - 1) d))

theorem parryProgram_primrec {l m v : ℕ → ℕ} (hl : Primrec l) (hm : Primrec m)
    (hv : Primrec v) : Primrec (parryProgram l m v) := by
  have hd := nat_mul.comp (nat_mul.comp (const 2) hm) hv
  exact Primrec₂.natPair.comp
    (fractionCode_primrec.comp (const 1) (nat_mul.comp hv hl))
    (Primrec₂.natPair.comp
      (fractionCode_primrec.comp (nat_mul.comp (const 2) hv) (const 1))
      (fractionCode_primrec.comp (nat_sub.comp hd (const 1)) hd))

theorem parry_computable : Computable (parryProgram L M V) :=
  (parryProgram_primrec L_primrec M_primrec V_primrec).to_comp

private theorem read_fraction (a b : ℕ) (hb : 0 < b) :
    (parryCodeRational (fractionCode a b) : ℝ) = (a : ℝ) / b := by
  have he : parryCodeInteger (2 * a) = (a : ℤ) := by
    unfold parryCodeInteger
    rw [ite_eq_left (show 2 * a % 2 = 0 by omega)]
    omega
  rw [parryCodeRational, fractionCode, Nat.unpair_pair]
  dsimp only
  rw [Nat.sub_add_cancel hb, he]
  push_cast
  rfl

/-- Exact decoding into the real-valued inequalities used by the finite chain. -/
theorem parryProgram_output {l m v : ℕ → ℕ} {n : ℕ}
    (hL : 0 < l n) (hM : 0 < m n) (hV : 0 < v n) :
    let q := parryProgramConstants (parryProgram l m v) n
    (q.1 : ℝ) = 1 / ((v n : ℝ) * l n) ∧
    (q.2.1 : ℝ) = 2 * (v n : ℝ) ∧
    (q.2.2 : ℝ) = 1 - 1 / (2 * (m n : ℝ) * v n) := by
  have hd : 0 < 2 * m n * v n := by positivity
  simp only [parryProgramConstants, parryProgram, Nat.unpair_pair,
    read_fraction _ _ (Nat.mul_pos hV hL), read_fraction _ _ Nat.zero_lt_one,
    read_fraction _ _ hd]
  rw [Nat.cast_sub hd]
  push_cast
  refine ⟨rfl, div_one _, ?_⟩
  rw [sub_div, div_self (by positivity : 2 * (m n : ℝ) * v n ≠ 0)]

end LambertDigits.Pisot.Rates.Effective
