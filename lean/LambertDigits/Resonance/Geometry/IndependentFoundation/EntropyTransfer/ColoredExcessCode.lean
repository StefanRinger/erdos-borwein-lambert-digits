import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.GeneralGSmallPrimeRecord
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.OfFn

/-!
# An explicit ternary code for two colored positive-excess multisets

An excess r>0 of either color is encoded by r-1 zeros followed by marker
1 or 2. Sorting each of the two multisets fixes a deterministic token
list. A literal decoder recovers that list. The code length is exactly
the sum S of all excesses, and the dependent pair (length, code) is
injective. Hence each length-S fiber has at most 3^S possibilities.

No small-entropy or cardinality assumption is hidden in this encoding.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset
open scoped Classical
noncomputable section

structure ColoredExcessRecord where
  outside : Multiset ℕ
  inside : Multiset ℕ
  outside_pos : ∀ r ∈ outside, 0 < r
  inside_pos : ∀ r ∈ inside, 0 < r
  deriving DecidableEq

namespace ColoredExcessRecord

theorem ext {w w' : ColoredExcessRecord}
    (hout : w.outside = w'.outside) (hin : w.inside = w'.inside) : w = w' := by
  cases w
  cases w'
  cases hout
  cases hin
  rfl

def weight (w : ColoredExcessRecord) : ℕ := w.outside.sum + w.inside.sum

def tokens (w : ColoredExcessRecord) : List (Bool × ℕ) :=
  (w.outside.sort (· ≤ ·)).map (fun r => (false, r)) ++
    (w.inside.sort (· ≤ ·)).map (fun r => (true, r))

theorem tokens_positive (w : ColoredExcessRecord) :
    ∀ p ∈ w.tokens, 0 < p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact w.outside_pos r ((Multiset.mem_sort (· ≤ ·)).mp hr)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact w.inside_pos r ((Multiset.mem_sort (· ≤ ·)).mp hr)

private theorem sum_sort_nat (m : Multiset ℕ) : (m.sort (· ≤ ·)).sum = m.sum := by
  have h := congrArg Multiset.sum (Multiset.sort_eq m (· ≤ ·))
  exact h

theorem tokens_weight (w : ColoredExcessRecord) :
    (w.tokens.map Prod.snd).sum = w.weight := by
  simp only [tokens, List.map_append, List.map_map, Function.comp_def,
    List.sum_append, weight]
  change ((w.outside.sort (· ≤ ·)).map id).sum +
    ((w.inside.sort (· ≤ ·)).map id).sum = _
  rw [List.map_id, List.map_id, sum_sort_nat, sum_sort_nat]

def collectColor (color : Bool) : List (Bool × ℕ) → Multiset ℕ
  | [] => 0
  | p :: ps => if p.1 = color then p.2 ::ₘ collectColor color ps else collectColor color ps

theorem collectColor_append (color : Bool) (l r : List (Bool × ℕ)) :
    collectColor color (l ++ r) = collectColor color l + collectColor color r := by
  induction l with
  | nil => simp [collectColor]
  | cons p ps ih =>
      simp only [List.cons_append, collectColor, ih]
      split_ifs <;> simp

theorem collectColor_same (color : Bool) (l : List ℕ) :
    collectColor color (l.map (fun r => (color, r))) = (l : Multiset ℕ) := by
  induction l with
  | nil => rfl
  | cons r rs ih => simp [collectColor, ih]

theorem collectColor_other (color other : Bool) (h : other ≠ color) (l : List ℕ) :
    collectColor color (l.map (fun r => (other, r))) = 0 := by
  induction l with
  | nil => rfl
  | cons r rs ih => simp [collectColor, h, ih]

theorem collectColor_outside (w : ColoredExcessRecord) :
    collectColor false w.tokens = w.outside := by
  rw [tokens, collectColor_append, collectColor_same, collectColor_other false true (by decide)]
  simp only [add_zero, Multiset.sort_eq]

theorem collectColor_inside (w : ColoredExcessRecord) :
    collectColor true w.tokens = w.inside := by
  rw [tokens, collectColor_append, collectColor_other true false (by decide), collectColor_same]
  simp only [zero_add, Multiset.sort_eq]

theorem tokens_injective : Function.Injective tokens := by
  intro w w' h
  apply ext
  · simpa only [collectColor_outside] using congrArg (collectColor false) h
  · simpa only [collectColor_inside] using congrArg (collectColor true) h

end ColoredExcessRecord

def excessMarker (color : Bool) : Fin 3 := if color then 2 else 1

def encodeExcessTokens : List (Bool × ℕ) → List (Fin 3)
  | [] => []
  | p :: ps => List.replicate (p.2-1) 0 ++ (excessMarker p.1 :: encodeExcessTokens ps)

/-- Pending zeros count the unfinished positive excess. Invalid trailing
zeros are ignored; all encoded valid tokens end in a color marker. -/
def decodeExcessTokens (pending : ℕ) : List (Fin 3) → List (Bool × ℕ)
  | [] => []
  | a :: as => if a = 0 then decodeExcessTokens (pending+1) as else
      (if a = 1 then false else true, pending+1) :: decodeExcessTokens 0 as

theorem decodeExcessTokens_zero_prefix (pending count : ℕ) (l : List (Fin 3)) :
    decodeExcessTokens pending (List.replicate count 0 ++ l) =
      decodeExcessTokens (pending+count) l := by
  induction count generalizing pending with
  | zero => simp
  | succ count ih =>
      simp only [List.replicate_succ, List.cons_append, decodeExcessTokens, if_true]
      rw [ih]
      congr 1
      omega

theorem decodeExcessTokens_marker (pending : ℕ) (color : Bool) (l : List (Fin 3)) :
    decodeExcessTokens pending (excessMarker color :: l) =
      (color, pending+1) :: decodeExcessTokens 0 l := by
  cases color <;> simp [excessMarker, decodeExcessTokens,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide]

/-- The decoder recovers the literal complete token list. -/
theorem decode_encodeExcessTokens (l : List (Bool × ℕ))
    (hpos : ∀ p ∈ l, 0 < p.2) : decodeExcessTokens 0 (encodeExcessTokens l) = l := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
      have hp := hpos p (by simp)
      have ht : ∀ q ∈ ps, 0 < q.2 := fun q hq => hpos q (by simp [hq])
      rw [encodeExcessTokens, decodeExcessTokens_zero_prefix, decodeExcessTokens_marker,
        Nat.zero_add, Nat.sub_add_cancel (show 1 ≤ p.2 by omega), ih ht]

theorem encodeExcessTokens_length (l : List (Bool × ℕ))
    (hpos : ∀ p ∈ l, 0 < p.2) : (encodeExcessTokens l).length = (l.map Prod.snd).sum := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
      have hp := hpos p (by simp)
      have ht : ∀ q ∈ ps, 0 < q.2 := fun q hq => hpos q (by simp [hq])
      simp only [encodeExcessTokens, List.length_append, List.length_replicate,
        List.length_cons, List.map_cons, List.sum_cons, ih ht]
      omega

namespace ColoredExcessRecord

def codeList (w : ColoredExcessRecord) : List (Fin 3) := encodeExcessTokens w.tokens

def codeLength (w : ColoredExcessRecord) : ℕ := w.codeList.length

def encode (w : ColoredExcessRecord) : Fin w.codeLength → Fin 3 := w.codeList.get

theorem codeLength_eq_weight (w : ColoredExcessRecord) : w.codeLength = w.weight := by
  exact (encodeExcessTokens_length w.tokens w.tokens_positive).trans w.tokens_weight

theorem codeList_injective : Function.Injective codeList := by
  intro w w' h
  apply tokens_injective
  have hd := congrArg (decodeExcessTokens 0) h
  simpa only [codeList, decode_encodeExcessTokens _ w.tokens_positive,
    decode_encodeExcessTokens _ w'.tokens_positive] using hd

/-- Deterministic code with its actual, nonconstant length. -/
def sigmaCode (w : ColoredExcessRecord) : Σ n : ℕ, Fin n → Fin 3 :=
  ⟨w.codeLength, w.encode⟩

theorem sigmaCode_injective : Function.Injective sigmaCode :=
  List.equivSigmaTuple.injective.comp codeList_injective

/-- A fixed-length form for literal finite sample-image cardinalities. -/
def encodeAtLength (n : ℕ) (w : {w : ColoredExcessRecord // w.codeLength = n}) :
    Fin n → Fin 3 := fun i => w.val.encode (Fin.cast w.property.symm i)

theorem encodeAtLength_injective (n : ℕ) : Function.Injective (encodeAtLength n) := by
  intro w w' h
  apply Subtype.ext
  apply codeList_injective
  have hl (u : {w : ColoredExcessRecord // w.codeLength = n}) :
      List.ofFn (encodeAtLength n u) = u.val.codeList := by
    have hcast := List.ofFn_congr u.property u.val.encode
    unfold encodeAtLength
    rw [← hcast]
    exact List.ofFn_get _
  rw [← hl w, ← hl w', h]

/-- The bound concerns the actual observed finite fiber, with no supplied
cardinality estimate. The empty weight fiber is handled by the same code. -/
theorem card_length_fiber_le (T : Finset ColoredExcessRecord) (n : ℕ) :
    (T.filter fun w => w.codeLength = n).card ≤ 3^n := by
  let f : ↥(T.filter fun w => w.codeLength = n) → (Fin n → Fin 3) :=
    fun w => encodeAtLength n ⟨w.val, (mem_filter.mp w.property).2⟩
  have hf : Function.Injective f := by
    intro w w' h
    have he := encodeAtLength_injective n h
    have he' : w.val = w'.val := congrArg
      (fun u : {w : ColoredExcessRecord // w.codeLength = n} => u.val) he
    exact Subtype.ext he'
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hc

theorem card_weight_fiber_le (T : Finset ColoredExcessRecord) (n : ℕ) :
    (T.filter fun w => w.weight = n).card ≤ 3^n := by
  simpa only [codeLength_eq_weight] using card_length_fiber_le T n

end ColoredExcessRecord

end
end LambertDigits.Digits.Foundation.EntropyTransfer
