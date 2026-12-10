import LambertDigits.Pisot.Effective.GridValues

/-! # Enumerating grid points and retaining separated representatives -/

open Primrec
namespace LambertDigits.Pisot.Rates.Effective.Grid

def coordinates (r : ℕ) : List ℤ :=
  (List.range (2*r+1)).map fun (i : ℕ) => (i : ℤ) - (r : ℤ)

def square (r : ℕ) : List Point :=
  (coordinates r).flatMap fun i => (coordinates r).map fun j => (i,j)

def candidates (n t m : ℕ) : List Point :=
  (square ((R n + 1)*m)).filter (fun z => decide (passes n t m z))

def nearby (t a b : ℕ) (x : Point) (l : List Point) : List Point :=
  l.filter (fun z => decide (near t a b x z))

def separate (t m : ℕ) (l : List Point) : List Point :=
  l.foldr (fun z s => if nearby t m m z s = [] then z :: s else s) []

theorem prFilter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Prop} [DecidableRel p]
    (hf : Primrec f) (hp : PrimrecRel p) :
    Primrec fun a => (f a).filter (fun b => decide (p a b)) := by
  refine (Primrec.list_foldr (h := fun a s => if p a s.1 then s.1 :: s.2 else s.2)
    hf (const []) (Primrec₂.mk (Primrec.ite (hp.comp fst (fst.comp snd))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)))).of_eq ?_
  intro a
  induction f a with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons, ih, List.filter_cons, decide_eq_true_eq]

theorem prCoordinates : Primrec coordinates := by
  exact Primrec.list_map (g := fun (r i : ℕ) => (i : ℤ) - (r : ℤ))
    (list_range.comp (nat_add.comp nat_double (const 1)))
    (Primrec₂.mk (difference.comp snd fst))

theorem prSquare : Primrec square := by
  apply Primrec.list_flatMap (g := fun r i => (coordinates r).map fun j => (i,j)) prCoordinates
  exact Primrec₂.mk (Primrec.list_map (g := fun a j => (a.2,j))
    (prCoordinates.comp fst) (Primrec₂.mk ((snd.comp fst).pair snd)))

theorem prR : Primrec R := nat_add.comp Primrec.id (const 3)

theorem prJ : Primrec J := by
  have e := natPower.comp prR (const 2)
  exact nat_mul.comp (const 2) (natPower.comp (nat_add.comp (const 1) e) e)

variable {α : Type*} [Primcodable α]

theorem prCandidates {n t m : α → ℕ} (hn : Primrec n) (ht : Primrec t) (hm : Primrec m) :
    Primrec fun i => candidates (n i) (t i) (m i) := by
  apply prFilter (p := fun i z => passes (n i) (t i) (m i) z)
    (prSquare.comp (nat_mul.comp (Primrec.succ.comp (prR.comp hn)) hm))
  exact (prPasses (hn.comp fst) (ht.comp fst) (hm.comp fst) snd).primrecRel

theorem prMatches {t a b : α → ℕ} {x : α → Point} {l : α → List Point}
    (ht : Primrec t) (ha : Primrec a) (hb : Primrec b) (hx : Primrec x) (hl : Primrec l) :
    Primrec fun i => nearby (t i) (a i) (b i) (x i) (l i) := by
  apply prFilter (p := fun i z => near (t i) (a i) (b i) (x i) z) hl
  exact (prNear (ht.comp fst) (ha.comp fst) (hb.comp fst) (hx.comp fst) snd).primrecRel

theorem prSeparate {t m : α → ℕ} {l : α → List Point}
    (ht : Primrec t) (hm : Primrec m) (hl : Primrec l) :
    Primrec fun i => separate (t i) (m i) (l i) := by
  apply Primrec.list_foldr (h := fun i s =>
    if nearby (t i) (m i) (m i) s.1 s.2 = [] then s.1 :: s.2 else s.2) hl (const [])
  apply Primrec₂.mk
  exact Primrec.ite (Primrec.eq.comp
    (prMatches (ht.comp fst) (hm.comp fst) (hm.comp fst) (fst.comp snd) (snd.comp snd))
    (const [])) (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)

end LambertDigits.Pisot.Rates.Effective.Grid
