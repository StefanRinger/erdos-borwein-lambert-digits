import LambertDigits.Binary.MultiplicationDecoder
import LambertDigits.Binary.MarkWindowTransport

/-!
# The actual finite window decoder under N = r*n

The source index consists of one signed binary offset and one auxiliary
valuation label. The proved class decoder fixes the original label and the
omega correction. The strict subcell bounds then determine at most one
original window coordinate. Thus arbitrary original test weights are
literal deterministic functions of one finite binary marked window.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary.MultiplicationWindow
open FiniteEncoding MultiplicationMarks MarkWindowTransport

def cellOffset (r t : ℕ) (j : ℤ) (ρ : Fin r) (κ : Fin (LambertDigits.Digits.Laws.omega r + 1)) : ℤ :=
  (r : ℤ) * j - ρ.val - (t : ℤ) * κ.val

theorem cellOffset_injective {r t : ℕ} (hr : 0 < r)
    {j j' : ℤ} {ρ ρ' : Fin r} (κ : Fin (LambertDigits.Digits.Laws.omega r + 1))
    (he : cellOffset r t j ρ κ = cellOffset r t j' ρ' κ) :
    j = j' ∧ ρ = ρ' := by
  have hrZ : (0 : ℤ) < r := by exact_mod_cast hr
  have hρ : (ρ.val : ℤ) < r := by exact_mod_cast ρ.isLt
  have hρ' : (ρ'.val : ℤ) < r := by exact_mod_cast ρ'.isLt
  have hρ0 : (0 : ℤ) ≤ ρ.val := Int.natCast_nonneg _
  have hρ'0 : (0 : ℤ) ≤ ρ'.val := Int.natCast_nonneg _
  unfold cellOffset at he
  have hj : j = j' := by
    rcases lt_trichotomy j j' with h | h | h
    · have : j + 1 ≤ j' := by omega
      nlinarith
    · exact h
    · have : j' + 1 ≤ j := by omega
      nlinarith
  refine ⟨hj, Fin.ext ?_⟩
  have : (ρ.val : ℤ) = ρ'.val := by rw [hj] at he; linarith
  exact_mod_cast this

def offsetSet (J : Finset ℤ) (r t : ℕ) : Finset ℤ :=
  univ.image (fun v : J × Fin r × Fin (LambertDigits.Digits.Laws.omega r + 1) =>
    cellOffset r t v.1.val v.2.1 v.2.2)

theorem cellOffset_mem (J : Finset ℤ) (r t : ℕ) (j : J)
    (ρ : Fin r) (κ : Fin (LambertDigits.Digits.Laws.omega r + 1)) :
    cellOffset r t j.val ρ κ ∈ offsetSet J r t := by
  exact mem_image.mpr ⟨(j, ρ, κ), mem_univ _, rfl⟩

abbrev OriginalIndex (sites S₀ : Finset ℕ) (k r t : ℕ) (J : Finset ℤ) :=
  J × Fin r × (FiniteValuationConfig sites S₀ k × Fin (phasePeriod r t))

abbrev BinaryIndex (T : Finset ℕ) (K r t : ℕ) (J : Finset ℤ) :=
  offsetSet J r t × AuxiliaryLabel T K t

def windowMatches (sites S₀ T : Finset ℕ) (k K r t : ℕ) (ht : 0 < t)
    (J : Finset ℤ) (x : BinaryIndex T K r t J)
    (v : OriginalIndex sites S₀ k r t J) : Prop :=
  ∃ κ : Fin (LambertDigits.Digits.Laws.omega r + 1),
    multipliedClassDecoder sites S₀ T k K r t ht x.2 = some (v.2.2, κ) ∧
    x.1.val = cellOffset r t v.1.val v.2.1 κ

theorem windowMatches_unique (sites S₀ T : Finset ℕ) (k K r t : ℕ)
    (ht : 0 < t) (hr : 0 < r) (J : Finset ℤ) (x : BinaryIndex T K r t J)
    (v w : OriginalIndex sites S₀ k r t J)
    (hv : windowMatches sites S₀ T k K r t ht J x v)
    (hw : windowMatches sites S₀ T k K r t ht J x w) : v = w := by
  obtain ⟨κ, hκ, hv⟩ := hv
  obtain ⟨κ', hκ', hw⟩ := hw
  have hp := Option.some.inj (hκ.symm.trans hκ')
  have hk : κ = κ' := congrArg Prod.snd hp
  have hg : v.2.2 = w.2.2 := congrArg Prod.fst hp
  subst κ'
  have hh := cellOffset_injective hr κ (hv.symm.trans hw)
  exact Prod.ext (Subtype.ext hh.1) (Prod.ext hh.2 hg)

def windowDecoder (sites S₀ T : Finset ℕ) (k K r t : ℕ) (ht : 0 < t)
    (J : Finset ℤ) (x : BinaryIndex T K r t J) :
    Option (OriginalIndex sites S₀ k r t J) :=
  if h : ∃ v, windowMatches sites S₀ T k K r t ht J x v
  then some (Classical.choose h) else none

theorem windowDecoder_eq_some_iff (sites S₀ T : Finset ℕ) (k K r t : ℕ)
    (ht : 0 < t) (hr : 0 < r) (J : Finset ℤ) (x : BinaryIndex T K r t J)
    (v : OriginalIndex sites S₀ k r t J) :
    windowDecoder sites S₀ T k K r t ht J x = some v ↔
      windowMatches sites S₀ T k K r t ht J x v := by
  unfold windowDecoder
  split_ifs with h
  · constructor
    · intro he
      have hv := Classical.choose_spec h
      rwa [Option.some.inj he] at hv
    · intro hv
      exact congrArg some (windowMatches_unique sites S₀ T k K r t ht hr J x
        (Classical.choose h) v (Classical.choose_spec h) hv)
  · constructor
    · intro he
      cases he
    · intro hv
      exact False.elim (h ⟨v, hv⟩)

theorem windowDecoder_at_cell (sites S₀ T : Finset ℕ) (k K r t : ℕ)
    (ht : 0 < t) (hr : 0 < r) (J : Finset ℤ)
    (v : OriginalIndex sites S₀ k r t J)
    (β : AuxiliaryLabel T K t) (κ : Fin (LambertDigits.Digits.Laws.omega r + 1))
    (hdec : multipliedClassDecoder sites S₀ T k K r t ht β = some (v.2.2, κ)) :
    windowDecoder sites S₀ T k K r t ht J
      (⟨cellOffset r t v.1.val v.2.1 κ, cellOffset_mem J r t v.1 v.2.1 κ⟩, β) = some v := by
  apply (windowDecoder_eq_some_iff sites S₀ T k K r t ht hr J _ v).mpr
  exact ⟨κ, hdec, rfl⟩

theorem windowDecoder_fiber (sites S₀ T : Finset ℕ) (k K r t : ℕ)
    (ht : 0 < t) (hr : 0 < r) (J : Finset ℤ)
    (v : OriginalIndex sites S₀ k r t J) (β : AuxiliaryLabel T K t)
    (κ : Fin (LambertDigits.Digits.Laws.omega r + 1))
    (hdec : multipliedClassDecoder sites S₀ T k K r t ht β = some (v.2.2, κ))
    (z : offsetSet J r t) :
    windowDecoder sites S₀ T k K r t ht J (z, β) = some v ↔
      z.val = cellOffset r t v.1.val v.2.1 κ := by
  rw [windowDecoder_eq_some_iff sites S₀ T k K r t ht hr]
  constructor
  · rintro ⟨κ', hκ', hz⟩
    have hk : κ' = κ := congrArg Prod.snd (Option.some.inj (hκ'.symm.trans hdec))
    simpa only [hk] using hz
  · intro hz
    exact ⟨κ, hdec, hz⟩

#print axioms cellOffset_injective
#print axioms windowDecoder_eq_some_iff
#print axioms windowDecoder_at_cell

end LambertDigits.Binary.MultiplicationWindow
