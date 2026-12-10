import LambertDigits.Arithmetic.Model.ModelImportData
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Exclusivity of prime hits on short shift sets

A modulus larger than the diameter of
the shift set can hit at most one coordinate per source. The actual
hitting residue class is the additive negative of the shift. Thus,
for a prime window, the selected prime products are pairwise coprime.
Squarefreeness refers to these products.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelImport

/-- The residue class `-t mod p`, as an actual element of `Fin p`. -/
def site (p : ℕ) (hp : 0 < p) (t : ℕ) : Fin p :=
  ⟨(p - t % p) % p, Nat.mod_lt _ hp⟩

@[simp] theorem site_val (p : ℕ) (hp : 0 < p) (t : ℕ) :
    (site p hp t).val = (p - t % p) % p := rfl

/-- The selected residue class hits the given shift. -/
theorem site_add_divisible (p : ℕ) (hp : 0 < p) (t : ℕ) :
    p ∣ (site p hp t).val + t := by
  have hm : Nat.ModEq p ((p - t % p) % p + t) p := by
    have h := (Nat.mod_modEq (p - t % p) p).add (Nat.mod_modEq t p).symm
    simpa only [Nat.sub_add_cancel (Nat.mod_lt t hp).le] using h
  exact Nat.modEq_zero_iff_dvd.mp (hm.trans (dvd_refl p).modEq_zero_nat)

/-- Exact arithmetic identification of the residue class indicator. -/
theorem divisible_iff_site (p : ℕ) (hp : 0 < p) (n t : ℕ) :
    p ∣ n + t ↔ n % p = (site p hp t).val := by
  have hs := site_add_divisible p hp t
  constructor
  · intro hn
    have hm := Nat.ModEq.add_right_cancel' t
      (hn.modEq_zero_nat.trans hs.modEq_zero_nat.symm)
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (site p hp t).isLt] using hm
  · intro hn
    have hm : Nat.ModEq p n (site p hp t).val := by
      change n % p = (site p hp t).val % p
      rw [Nat.mod_eq_of_lt (site p hp t).isLt]
      exact hn
    exact Nat.modEq_zero_iff_dvd.mp ((hm.add_right t).trans hs.modEq_zero_nat)

/-- Equal divisibility residues within an interval shorter than p force
equal shifts; primality is not needed for this step. -/
theorem divisor_exclusive {p n t u : ℕ}
    (hgap : |(t : ℝ) - u| < (p : ℝ))
    (ht : p ∣ n + t) (hu : p ∣ n + u) : t = u := by
  have hm : Nat.ModEq p t u := Nat.ModEq.add_left_cancel' n
    (ht.modEq_zero_nat.trans hu.modEq_zero_nat.symm)
  apply hm.eq_of_abs_lt
  have hgap' : |(u : ℝ) - t| < (p : ℝ) := by
    rw [abs_sub_comm]
    exact hgap
  exact_mod_cast hgap'

/-- The hitting residue class is injective on every shift set of diameter less than p. -/
theorem site_inj_on (T : Finset ℕ) (p : ℕ) (hp : 0 < p)
    (hdiam : ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ)) :
    Set.InjOn (site p hp) (↑T : Set ℕ) := by
  intro t ht u hu htu
  have hval : (site p hp t).val = (site p hp u).val := congrArg Fin.val htu
  apply divisor_exclusive (hdiam t ht u hu) (site_add_divisible p hp t)
  rw [hval]
  exact site_add_divisible p hp u

/-- The coordinate type fits the single-prime Poisson interface directly. -/
theorem site_offset_injective (T : Finset ℕ) (p : ℕ) (hp : 0 < p)
    (hdiam : ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ)) :
    Function.Injective (fun t : Offset T => site p hp t.val) := by
  intro t u htu
  apply Subtype.ext
  exact site_inj_on T p hp hdiam t.property u.property htu

/-- The prime subwindow assigned to a shift. -/
def primeFiber (P : Finset ℕ) (n t : ℕ) : Finset ℕ :=
  P.filter fun p => p ∣ n + t

@[simp] theorem mem_prime_fiber_iff (P : Finset ℕ) (n t p : ℕ) :
    p ∈ primeFiber P n t ↔ p ∈ P ∧ p ∣ n + t := mem_filter

/-- Distinct coordinates read disjoint prime fibers. -/
theorem prime_fiber_disjoint (T P : Finset ℕ) (n : ℕ)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    {t u : ℕ} (ht : t ∈ T) (hu : u ∈ T) (htu : t ≠ u) :
    Disjoint (primeFiber P n t) (primeFiber P n u) := by
  apply disjoint_left.mpr
  intro p hpt hpu
  obtain ⟨hp, hpt⟩ := (mem_prime_fiber_iff P n t p).mp hpt
  have hpu := ((mem_prime_fiber_iff P n u p).mp hpu).2
  exact htu (divisor_exclusive (hdiam p hp t ht u hu) hpt hpu)

#print axioms divisible_iff_site
#print axioms site_offset_injective
#print axioms prime_fiber_disjoint

end LambertDigits.Arithmetic.Model.ModelImport
