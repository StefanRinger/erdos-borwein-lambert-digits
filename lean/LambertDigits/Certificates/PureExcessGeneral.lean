import LambertDigits.Binary.PureCoordinates
import LambertDigits.Binary.ProxyPhases
import LambertDigits.Certificates.PureExcessData

/-!
# Exact source collisions for the original rational slope

These identities retain the paper's r and t.  A collision means equality of
the complete physical cell (height and subcell), and forces equality of the
source residues modulo t/gcd(r,t).  No positive part is split over finer labels.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Certificates
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding

def purePhysicalCell {r : ℕ} (hr : 1 ≤ r) (t n : ℕ) : ℤ × Fin r :=
  (proxyHeight r t n, ⟨proxySubcell r t n, Nat.mod_lt _ (by omega)⟩)

theorem purePhysicalCell_coordinate {r : ℕ} (hr : 1 ≤ r) (t n : ℕ) :
    columnCoordinateEquiv hr (purePhysicalCell hr t n) =
      (t : ℤ) * LambertDigits.Digits.Laws.omega n - (r : ℤ) * n := by
  rw [columnCoordinateEquiv_apply]
  exact proxy_lattice_identity r t n

theorem pureSourceCollision_iff_cell {r : ℕ} (hr : 1 ≤ r) (t n m : ℕ) :
    pureSourceCollision r t n m ↔ purePhysicalCell hr t n = purePhysicalCell hr t m := by
  rw [← (columnCoordinateEquiv hr).injective.eq_iff,
    purePhysicalCell_coordinate, purePhysicalCell_coordinate]
  unfold pureSourceCollision
  constructor <;> intro h <;> nlinarith

theorem pureSourcePhase_eq_iff {r t : ℕ} (ht : 0 < t) (n m : ℕ) :
    pureSourcePhase r t n = pureSourcePhase r t m ↔
      n % phasePeriod r t = m % phasePeriod r t := by
  constructor
  · intro h
    have hm : Int.ModEq (t : ℤ) (-(r : ℤ) * n) (-(r : ℤ) * m) := h
    have hp : Int.ModEq (t : ℤ) ((r : ℤ) * n) ((r : ℤ) * m) := by
      simpa only [neg_mul, neg_neg] using hm.neg
    have hn : Nat.ModEq t (r * n) (r * m) := Int.natCast_modEq_iff.mp (by
      simpa only [Nat.cast_mul] using hp)
    simpa only [Nat.ModEq, phasePeriod, Nat.gcd_comm] using hn.cancel_left_div_gcd ht
  · intro h
    have hm : Nat.ModEq (phasePeriod r t) n m := h
    have hh := (phasePeriod_modEq_scaled hm).neg
    simpa only [pureSourcePhase, Int.ModEq, neg_mul] using hh

theorem pureSourceCollision_same_phase {r t n m : ℕ} (ht : 0 < t)
    (h : pureSourceCollision r t n m) :
    n % phasePeriod r t = m % phasePeriod r t := by
  apply (pureSourcePhase_eq_iff ht n m).mp
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-((LambertDigits.Digits.Laws.omega m : ℤ) - LambertDigits.Digits.Laws.omega n), ?_⟩
  unfold pureSourceCollision at h
  nlinarith

theorem pureClassPairs_card_eq_sum_phases {r t : ℕ} (ht : 0 < t)
    (P : ℕ → Prop) (S : Finset ℕ) :
    (pureClassPairs r t P S).card =
      ∑ ξ : Fin (phasePeriod r t),
        (pureClassPairs r t (fun n => P n ∧ n % phasePeriod r t = ξ.val) S).card := by
  have hq : 0 < phasePeriod r t :=
    Nat.div_pos (Nat.gcd_le_right r ht) (Nat.gcd_pos_of_pos_right r ht)
  simp only [pureClassPairs, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : p.1 < p.2 ∧ pureSourceCollision r t p.1 p.2 ∧ P p.1 ∧ P p.2
  · have heq := pureSourceCollision_same_phase ht h.2.1
    let ξ₀ : Fin (phasePeriod r t) := ⟨p.1 % phasePeriod r t, Nat.mod_lt _ hq⟩
    have hiff (ξ : Fin (phasePeriod r t)) :
        p.1 < p.2 ∧ pureSourceCollision r t p.1 p.2 ∧
          (P p.1 ∧ p.1 % phasePeriod r t = ξ.val) ∧
          (P p.2 ∧ p.2 % phasePeriod r t = ξ.val) ↔ ξ = ξ₀ := by
      simp only [h.1, h.2.1, h.2.2.1, h.2.2.2, true_and, ← heq, and_self,
        Fin.ext_iff, ξ₀]
      exact eq_comm
    simp_rw [hiff]
    simp [h]
  · have h' (ξ : Fin (phasePeriod r t)) : ¬
        (p.1 < p.2 ∧ pureSourceCollision r t p.1 p.2 ∧
          (P p.1 ∧ p.1 % phasePeriod r t = ξ.val) ∧
          (P p.2 ∧ p.2 % phasePeriod r t = ξ.val)) := by tauto
    simp only [h, ite_false, h', Finset.sum_const_zero]

theorem configurationCode_lt_general_modulus {sites S₀ : Finset ℕ} {k c r R : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (hc : 2 ≤ c) (hr : 1 ≤ r) (hR : tags.bound ≤ R)
    (x : FiniteValuationConfig sites S₀ k) :
    configurationCode tags x < c ^ (r * R) := by
  have hb : tags.bound ≤ r * R := hR.trans (by nlinarith)
  exact (tags.setCode_lt_basePower hc _).trans_le
    (Nat.pow_le_pow_right (by omega) hb)

theorem configurationUnit_general_iff {sites S₀ : Finset ℕ} {k c r R : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (hc : 2 ≤ c) (hr : 1 ≤ r) (hR : tags.bound ≤ R)
    (x : FiniteValuationConfig sites S₀ k) (n : ℕ) :
    (valuationCode tags n : ZMod (c ^ (r * R))) =
      (configurationUnit tags (r * R) x : ZMod (c ^ (r * R))) ↔
      finiteValuationConfig sites S₀ k n = x := by
  simp only [configurationUnit, ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff',
    valuationCode, Nat.mod_eq_of_lt (configurationCode_lt_general_modulus tags hc hr hR _)]
  exact (configurationCode_injective tags).eq_iff

theorem pureUnitPairs_encoded_eq {sites S₀ : Finset ℕ} {k c r R : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (hc : 2 ≤ c) (hr : 1 ≤ r) (hR : tags.bound ≤ R) (t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (S : Finset ℕ) :
    pureUnitPairs r t R (valuationCode tags) (configurationUnit tags (r * R) x) S =
      pureClassPairs r t (fun n => finiteValuationConfig sites S₀ k n = x) S := by
  unfold pureUnitPairs
  apply congrArg (fun P : ℕ → Prop => pureClassPairs r t P S)
  funext n
  apply propext
  rw [configurationUnit_general_iff tags hc hr hR]
  constructor
  · exact And.right
  · intro h
    exact ⟨Nat.ne_of_gt (valuationCode_pos tags n),h⟩

end LambertDigits.Certificates

#print axioms LambertDigits.Certificates.pureSourceCollision_iff_cell
#print axioms LambertDigits.Certificates.pureClassPairs_card_eq_sum_phases
#print axioms LambertDigits.Certificates.pureUnitPairs_encoded_eq
