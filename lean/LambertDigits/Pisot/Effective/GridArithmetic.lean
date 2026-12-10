import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Ring

/-! # Primitive recursion for the integer arithmetic of the complex grid -/

open Encodable Primrec
namespace LambertDigits.Pisot.Rates.Effective.Grid

theorem natPower : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  apply Primrec₂.mk
  refine (Primrec.nat_rec' (β := ℕ) snd (const 1)
    (h := fun x y => y.2 * x.1) (Primrec₂.mk (nat_mul.comp (snd.comp snd) (fst.comp fst)))).of_eq ?_
  rintro ⟨a,n⟩
  change (Nat.rec (motive := fun _ => ℕ) 1 (fun _ x => x * a) n) = a ^ n
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih]

theorem ofNat : Primrec (fun n : ℕ => (n : ℤ)) :=
  Primrec.encode_iff.mp nat_double

theorem difference : Primrec₂ (fun m n : ℕ => (m : ℤ) - (n : ℤ)) := by
  apply Primrec₂.mk
  apply Primrec.encode_iff.mp
  refine (Primrec.ite (nat_le.comp snd fst)
    (nat_double.comp (nat_sub.comp fst snd))
    (nat_double_succ.comp (Primrec.pred.comp (nat_sub.comp snd fst)))).of_eq ?_
  rintro ⟨a,b⟩
  change (if b ≤ a then 2 * (a-b) else 2 * (b-a).pred+1) = encode ((a : ℤ) - b)
  split
  · rw [← Int.ofNat_sub (by omega)]
    rfl
  · rw [show (a : ℤ) - b = Int.negSucc (b-a).pred by rw [Nat.pred_eq_sub_one]; omega]
    rfl

theorem parts : Primrec (fun x : ℤ => x.toNat) ∧ Primrec (fun x : ℤ => (-x).toNat) := by
  have e : Primrec (encode : ℤ → ℕ) := Primrec.encode
  have odd := Primrec.eq.comp (nat_mod.comp e (const 2)) (const 1)
  have half := nat_div.comp e (const 2)
  constructor
  · refine (Primrec.ite odd (const 0) half).of_eq ?_
    rintro (n | n)
    · change (if 2*n%2=1 then 0 else 2*n/2) = Int.toNat (n : ℤ)
      split <;> omega
    · change (if (2*n+1)%2=1 then 0 else (2*n+1)/2) = Int.toNat (Int.negSucc n)
      split <;> omega
  · refine (Primrec.ite odd (Primrec.succ.comp half) (const 0)).of_eq ?_
    rintro (n | n)
    · change (if 2*n%2=1 then 2*n/2+1 else 0) = Int.toNat (-(n : ℤ))
      split <;> omega
    · change (if (2*n+1)%2=1 then (2*n+1)/2+1 else 0) = Int.toNat (-(Int.negSucc n))
      split <;> omega

theorem add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  apply Primrec₂.mk
  refine (difference.comp
    (nat_add.comp (parts.1.comp fst) (parts.1.comp snd))
    (nat_add.comp (parts.2.comp fst) (parts.2.comp snd))).of_eq ?_
  rintro ⟨x,y⟩
  dsimp
  omega

theorem sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) := by
  apply Primrec₂.mk
  refine (difference.comp
    (nat_add.comp (parts.1.comp fst) (parts.2.comp snd))
    (nat_add.comp (parts.2.comp fst) (parts.1.comp snd))).of_eq ?_
  rintro ⟨x,y⟩
  dsimp
  omega

theorem mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  apply Primrec₂.mk
  refine (difference.comp
    (nat_add.comp (nat_mul.comp (parts.1.comp fst) (parts.1.comp snd))
      (nat_mul.comp (parts.2.comp fst) (parts.2.comp snd)))
    (nat_add.comp (nat_mul.comp (parts.1.comp fst) (parts.2.comp snd))
      (nat_mul.comp (parts.2.comp fst) (parts.1.comp snd)))).of_eq ?_
  rintro ⟨x,y⟩
  dsimp
  have h (z : ℤ) : (z.toNat : ℤ) - (-z).toNat = z := by omega
  calc
    _ = ((x.toNat : ℤ) - (-x).toNat) * ((y.toNat : ℤ) - (-y).toNat) := by ring
    _ = x*y := by rw [h, h]

end LambertDigits.Pisot.Rates.Effective.Grid
