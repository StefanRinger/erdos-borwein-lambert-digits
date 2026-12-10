import LambertDigits.Pisot.Effective.GridArithmetic
import LambertDigits.Pisot.Effective.Bounds

/-! # Scaled Horner evaluation and integer tests for small residuals -/

open Encodable Primrec
namespace LambertDigits.Pisot.Rates.Effective.Grid

abbrev Point := ℤ × ℤ

def coefficients (n : ℕ) : List ℤ := (decode (α := List ℤ) n).getD []

def degree (n : ℕ) : ℕ := (coefficients n).length - 1

def normSq (z : Point) : ℕ := (z.1*z.1 + z.2*z.2).toNat

def times (z w : Point) : Point := (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)

def step (m : ℕ) (z : Point) (a : ℤ) (s : ℕ × Point) : ℕ × Point :=
  (m * s.1, (a * (m * s.1 : ℕ) + (times z s.2).1, (times z s.2).2))

def horner (m : ℕ) (z : Point) (l : List ℤ) : ℕ × Point :=
  l.foldr (step m z) (1, (0,0))

def passes (n t m : ℕ) (z : Point) : Prop :=
  let u := horner m z (coefficients n)
  normSq u.2 * (t ^ degree n * t ^ degree n) ≤ u.1 * u.1

instance (n t m : ℕ) : DecidablePred (passes n t m) := fun z => by unfold passes; infer_instance

def near (t a b : ℕ) (x y : Point) : Prop :=
  let z := ((b : ℤ)*x.1 - (a : ℤ)*y.1, (b : ℤ)*x.2 - (a : ℤ)*y.2)
  normSq z * (t*t) ≤ (2*a*b)*(2*a*b)

instance (t a b : ℕ) (x : Point) : DecidablePred (near t a b x) := fun y => by
  unfold near
  infer_instance

theorem prCoefficients : Primrec coefficients := option_getD.comp Primrec.decode (const [])

theorem prDegree : Primrec degree := nat_sub.comp (list_length.comp prCoefficients) (const 1)

theorem prNormSq : Primrec normSq :=
  parts.1.comp (add.comp (mul.comp fst fst) (mul.comp snd snd))

theorem prTimes : Primrec₂ times := by
  apply Primrec₂.mk
  exact ((sub.comp (mul.comp (fst.comp fst) (fst.comp snd)) (mul.comp (snd.comp fst) (snd.comp snd))).pair
    (add.comp (mul.comp (fst.comp fst) (snd.comp snd)) (mul.comp (snd.comp fst) (fst.comp snd))))

variable {α : Type*} [Primcodable α]

theorem prHorner {m : α → ℕ} {z : α → Point} {l : α → List ℤ}
    (hm : Primrec m) (hz : Primrec z) (hl : Primrec l) :
    Primrec fun i => horner (m i) (z i) (l i) := by
  refine Primrec.list_foldr (h := fun i s => step (m i) (z i) s.1 s.2) hl (const _) ?_
  apply Primrec₂.mk
  have hp := nat_mul.comp (hm.comp (fst : Primrec (@Prod.fst α (ℤ × ℕ × Point))))
    (fst.comp (snd.comp snd))
  have ht := prTimes.comp (hz.comp (fst : Primrec (@Prod.fst α (ℤ × ℕ × Point)))) (snd.comp (snd.comp snd))
  exact hp.pair ((add.comp (mul.comp (fst.comp snd) (ofNat.comp hp))
    (fst.comp ht)).pair (snd.comp ht))

theorem prPasses {n t m : α → ℕ} {z : α → Point}
    (hn : Primrec n) (ht : Primrec t) (hm : Primrec m) (hz : Primrec z) :
    PrimrecPred fun i => passes (n i) (t i) (m i) (z i) := by
  have hu := prHorner hm hz (prCoefficients.comp hn)
  have hv := natPower.comp ht (prDegree.comp hn)
  exact nat_le.comp (nat_mul.comp (prNormSq.comp (snd.comp hu)) (nat_mul.comp hv hv))
    (nat_mul.comp (fst.comp hu) (fst.comp hu))

theorem prNear {t a b : α → ℕ} {x y : α → Point}
    (ht : Primrec t) (ha : Primrec a) (hb : Primrec b) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred fun i => near (t i) (a i) (b i) (x i) (y i) := by
  have hv := nat_mul.comp (nat_mul.comp (const 2) ha) hb
  have hu := (sub.comp (mul.comp (ofNat.comp hb) (fst.comp hx)) (mul.comp (ofNat.comp ha) (fst.comp hy))).pair
    (sub.comp (mul.comp (ofNat.comp hb) (snd.comp hx)) (mul.comp (ofNat.comp ha) (snd.comp hy)))
  exact nat_le.comp (nat_mul.comp (prNormSq.comp hu) (nat_mul.comp ht ht)) (nat_mul.comp hv hv)

end LambertDigits.Pisot.Rates.Effective.Grid
