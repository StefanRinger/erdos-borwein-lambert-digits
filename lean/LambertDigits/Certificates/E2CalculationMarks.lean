import LambertDigits.Certificates.E2PrimeModelInsert
import LambertDigits.Certificates.E2CalculationFast

/-! Rounded finite prime weights and the exact induction to the CRT histogram.
All discarded valuations and products remain missing mass. -/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

/-- Exact local mark histogram for valuations strictly below H. -/
def e2LocalPrimeMass (p H u : ℕ) : ℚ :=
  ∑ v : Fin H, if ordCompl[2] (v.val + 1) = u then e2LocalPrimeWeight p v.val else 0

/-- Each valuation mass is rounded down separately on the grid 1/S. -/
def e2LocalRoundedPrime (S C p H : ℕ) (u : Fin (C + 1)) : ℕ :=
  ∑ v : Fin H,
    if ordCompl[2] (v.val + 1) = u.val then (S * (p - 1)) / p ^ (v.val + 1) else 0

/-- The concrete sparse valuation choice used by the first E(2) certificate. -/
def e2PrimeValuationCap (p : ℕ) : ℕ := if p ≤ 64 then 64 else 3

/-- Prime-by-prime multiplication, retaining labels at most C and rounding down. -/
def e2PrimeGridFold (S C : ℕ) (ps : List ℕ) : Fin (C + 1) → ℕ :=
  ps.foldr (fun p right =>
    e2RoundedMul S C (e2LocalRoundedPrime S C p (e2PrimeValuationCap p)) right)
    (fun u => if u.val = 1 then S else 0)

theorem e2PrimeValuationCap_le (p : ℕ) : e2PrimeValuationCap p ≤ 64 := by
  unfold e2PrimeValuationCap
  split_ifs <;> omega

theorem e2LocalRoundedPrime_zero (S C p H : ℕ) :
    e2LocalRoundedPrime S C p H 0 = 0 := by
  unfold e2LocalRoundedPrime
  apply sum_eq_zero
  intro v hv
  have hmark : ordCompl[2] (v.val + 1) ≠ 0 :=
    (Nat.ordCompl_pos 2 (by omega : v.val + 1 ≠ 0)).ne'
  simp [hmark]

/-- Elementary grid rounding of one geometric valuation atom. -/
theorem e2RoundedPrimeAtom_le (S p v : ℕ) (hS : 0 < S) (hp : 0 < p) :
    (((S * (p - 1)) / p ^ (v + 1) : ℕ) : ℚ) / S ≤ e2LocalPrimeWeight p v := by
  have h := Nat.div_mul_le_self (S * (p - 1)) (p ^ (v + 1))
  have h' : (((S * (p - 1)) / p ^ (v + 1) : ℕ) : ℚ) * (p : ℚ) ^ (v + 1) ≤
      (S : ℚ) * ((p - 1 : ℕ) : ℚ) := by exact_mod_cast h
  have hS' : (0 : ℚ) < S := by exact_mod_cast hS
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  unfold e2LocalPrimeWeight
  apply (div_le_div_iff₀ hS' (pow_pos hp' _)).mpr
  simpa only [mul_comm] using h'

/-- Local integer weights are genuine lower weights for their exact finite histogram. -/
theorem e2LocalRoundedPrime_le (S C p H : ℕ) (hS : 0 < S) (hp : 0 < p)
    (u : Fin (C + 1)) :
    e2GridWeight S C (e2LocalRoundedPrime S C p H) u ≤ e2LocalPrimeMass p H u.val := by
  unfold e2GridWeight e2LocalRoundedPrime e2LocalPrimeMass
  rw [Nat.cast_sum, sum_div]
  apply sum_le_sum
  intro v hv
  split_ifs
  · exact e2RoundedPrimeAtom_le S p v.val hS hp
  · simp

/-- Increasing the retained valuation cutoff can only add nonnegative mass. -/
theorem e2LocalPrimeMass_mono (p u : ℕ) {H J : ℕ} (hHJ : H ≤ J) :
    e2LocalPrimeMass p H u ≤ e2LocalPrimeMass p J u := by
  unfold e2LocalPrimeMass
  rw [Fin.sum_univ_eq_sum_range (fun v : ℕ => if ordCompl[2] (v + 1) = u then e2LocalPrimeWeight p v else 0),
    Fin.sum_univ_eq_sum_range (fun v : ℕ => if ordCompl[2] (v + 1) = u then e2LocalPrimeWeight p v else 0)]
  apply sum_le_sum_of_subset_of_nonneg (range_mono hHJ)
  intro v hv hvH
  split_ifs
  · exact e2LocalPrimeWeight_nonneg p v
  · exact le_rfl

/-- The empty prime family has the deterministic multiplicative mark one. -/
theorem e2LowerMarkMass_empty (H u : ℕ) :
    e2LowerMarkMass ∅ H u = if 1 = u then 1 else 0 := by
  classical
  simp [e2LowerMarkMass, e2PrimeTupleMark]

/-- One truncated multiplication is bounded by inserting the next prime in the
full, exact finite valuation histogram. -/
theorem e2PrimeKernel_le_insert (C H p : ℕ) (A : Finset ℕ) (hp : p ∉ A)
    (u : Fin (C + 1)) :
    e2Kernel C (fun s c => s * c)
      (fun s => e2LocalPrimeMass p H s.val)
      (fun c => e2LowerMarkMass A H c.val) u ≤
      e2LowerMarkMass (insert p A) H u.val := by
  classical
  rw [e2LowerMarkMass_insert A H p u.val hp]
  exact e2Kernel_hist_le C (fun s c => s * c)
    (fun v : Fin H => ordCompl[2] (v.val + 1)) (e2PrimeTupleMark A H)
    (weightA := fun v : Fin H => e2LocalPrimeWeight p v.val)
    (weightB := fun a : ↥A → Fin H => ∏ q : ↥A, e2LocalPrimeWeight q.val (a q).val)
    (fun v => e2LocalPrimeWeight_nonneg p v.val)
    (fun a => prod_nonneg fun q _ => e2LocalPrimeWeight_nonneg q.val (a q).val) u

/-- A duplicate-free positive prime list yields a coefficientwise lower weight
for exactly the CRT product histogram on that finite family. -/
theorem e2PrimeGridFold_le (S C : ℕ) (hS : 0 < S) (ps : List ℕ)
    (hnd : ps.Nodup) (hpos : ∀ p ∈ ps, 0 < p) (u : Fin (C + 1)) :
    e2GridWeight S C (e2PrimeGridFold S C ps) u ≤
      e2LowerMarkMass ps.toFinset 64 u.val := by
  induction ps generalizing u with
  | nil =>
      rw [List.toFinset_nil, e2LowerMarkMass_empty]
      have hS0 : (S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
      simp only [e2PrimeGridFold, List.foldr_nil, e2GridWeight]
      by_cases hu : u.val = 1
      · simp [hu, hS0]
      · have hu' : 1 ≠ u.val := Ne.symm hu
        simp [hu, hu']
  | cons p ps ih =>
      obtain ⟨hpnot, hndps⟩ := List.nodup_cons.mp hnd
      have hp : 0 < p := hpos p (by simp)
      have hposps : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (by simp [hq])
      have hi := ih hndps hposps
      have hleft (s : Fin (C + 1)) :
          e2GridWeight S C (e2LocalRoundedPrime S C p (e2PrimeValuationCap p)) s ≤
            e2LocalPrimeMass p 64 s.val :=
        (e2LocalRoundedPrime_le S C p _ hS hp s).trans
          (e2LocalPrimeMass_mono p s.val (e2PrimeValuationCap_le p))
      change e2GridWeight S C
        (e2RoundedMul S C (e2LocalRoundedPrime S C p (e2PrimeValuationCap p))
          (e2PrimeGridFold S C ps)) u ≤ _
      rw [e2RoundedMul_eq S C _ _ (e2LocalRoundedPrime_zero S C p _)]
      have hpnot' : p ∉ ps.toFinset := by simpa using hpnot
      exact (e2RoundedKernel_le_of_le S C hS (fun s c => s * c) _ _ hleft hi u).trans
        (by simpa using e2PrimeKernel_le_insert C 64 p ps.toFinset hpnot' u)

#print axioms e2LocalRoundedPrime_le
#print axioms e2PrimeGridFold_le

end LambertDigits.Certificates
