import LambertDigits.Pisot.Effective.GridSearch

/-! # A total natural-number program for dyadic complex roots -/

open Primrec Encodable
namespace LambertDigits.Pisot.Rates.Effective.Grid

def dyadic (p : ℕ) := 2 ^ (p + 2)

def coarse (n : ℕ) := 8 * J n

def precision (n p : ℕ) := coarse n * dyadic p

def factor (n p : ℕ) := 4 * ((2 * R n + 2) * precision n p) ^ degree n

def mesh (n p : ℕ) := dyadic p * factor n p

def hits (n p : ℕ) := candidates n (precision n p) (mesh n p)

/-- The indices are fixed once, at a precision determined by the input code alone. -/
def anchors (n : ℕ) := separate (coarse n) (mesh n 0) (hits n 0)

def pick (n i p : ℕ) : Point :=
  (nearby (coarse n) (mesh n 0) (mesh n p)
    ((anchors n).getD i (0,0)) (hits n p)).head?.getD (0,0)

def truncate (d : ℕ) (z : ℤ) : ℤ :=
  ((z.toNat / d : ℕ) : ℤ) - ((-z).toNat / d : ℕ)

def output (n i p : ℕ) : ℕ :=
  let z := pick n i p
  Nat.pair (encode (truncate (factor n p) z.1)) (encode (truncate (factor n p) z.2))

def program (k : ℕ) : ℕ :=
  let a := Nat.unpair k
  let b := Nat.unpair a.2
  output a.1 b.1 b.2

theorem prDyadic : Primrec dyadic := natPower.comp (const 2) (nat_add.comp Primrec.id (const 2))

theorem prCoarse : Primrec coarse := nat_mul.comp (const 8) prJ

theorem prPrecision : Primrec₂ precision :=
  Primrec₂.mk (nat_mul.comp (prCoarse.comp fst) (prDyadic.comp snd))

theorem prFactor : Primrec₂ factor :=
  Primrec₂.mk (nat_mul.comp (const 4) (natPower.comp
    (nat_mul.comp (nat_add.comp (nat_double.comp (prR.comp fst)) (const 2))
      (prPrecision.comp fst snd)) (prDegree.comp fst)))

theorem prMesh : Primrec₂ mesh :=
  Primrec₂.mk (nat_mul.comp (prDyadic.comp snd) (prFactor.comp fst snd))

theorem prHits : Primrec₂ hits :=
  Primrec₂.mk (prCandidates fst (prPrecision.comp fst snd) (prMesh.comp fst snd))

theorem prAnchors : Primrec anchors :=
  prSeparate prCoarse (prMesh.comp Primrec.id (const 0)) (prHits.comp Primrec.id (const 0))

theorem prTruncate : Primrec₂ truncate :=
  Primrec₂.mk (difference.comp (nat_div.comp (parts.1.comp snd) fst)
    (nat_div.comp (parts.2.comp snd) fst))

theorem prPick {α : Type*} [Primcodable α] {n i p : α → ℕ}
    (hn : Primrec n) (hi : Primrec i) (hp : Primrec p) :
    Primrec fun x => pick (n x) (i x) (p x) := by
  have h := prMatches (prCoarse.comp hn) (prMesh.comp hn (const 0)) (prMesh.comp hn hp)
    ((list_getD (0,0)).comp (prAnchors.comp hn) hi) (prHits.comp hn hp)
  exact option_getD.comp (list_head?.comp h) (const (0,0))

theorem program_primrec : Primrec program := by
  have n := fst.comp unpair
  have b := unpair.comp (snd.comp unpair)
  have hz := prPick n (fst.comp b) (snd.comp b)
  have h := prFactor.comp n (snd.comp b)
  exact Primrec₂.natPair.comp (Primrec.encode.comp (prTruncate.comp h (fst.comp hz)))
    (Primrec.encode.comp (prTruncate.comp h (snd.comp hz)))

end LambertDigits.Pisot.Rates.Effective.Grid
