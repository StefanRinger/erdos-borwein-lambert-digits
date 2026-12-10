import LambertDigits.Primes.Shifted.Definitions
import LambertDigits.Primes.Shifted.RealScales
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The literal convergent rare-factor reciprocal tail

`lem:ew` and `lem:shifted-omega`: the finite nonnegative tail
interface is equivalent to a convergent infinite reciprocal tail with
the same bound. Summability is included explicitly.
-/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Primes.Shifted
set_option backward.isDefEq.respectTransparency false

/-- The summand of the complete rare-small-factor reciprocal tail. -/
def rareReciprocalTail (S : Set ℕ) (ε : ℝ) (Y a : ℕ) : ℝ :=
  if Y<a ∧ a∈S ∧ (ArithmeticFunction.cardFactors a : ℝ) ≤
      ε*Real.log (Real.log (a : ℝ)) then (1 : ℝ)/a else 0

theorem rareReciprocalTail_nonneg (S : Set ℕ) (ε : ℝ) (Y a : ℕ) :
    0 ≤ rareReciprocalTail S ε Y a := by
  unfold rareReciprocalTail
  split_ifs <;> positivity

/-- The infinite-tail formulation includes absolute convergence. -/
def HasSummableRareSmallOmega (S : Set ℕ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ Y : ℕ, 3≤Y →
    Summable (rareReciprocalTail S ε Y) ∧
      (∑' a : ℕ, rareReciprocalTail S ε Y a) ≤ C*(Real.log (Y : ℝ))^(-ε)

/-- Uniform bounds on finite tails imply convergence and the same
upper bound for the complete positive reciprocal sum. -/
theorem HasRareSmallOmega.to_summable {S : Set ℕ} {ε : ℝ}
    (hS : HasRareSmallOmega S ε) : HasSummableRareSmallOmega S ε := by
  obtain ⟨C,hC,hbound⟩ := hS
  refine ⟨C,hC,?_⟩
  intro Y hY
  have hb (u : Finset ℕ) :
      (∑ a∈u, rareReciprocalTail S ε Y a) ≤ C*(Real.log (Y : ℝ))^(-ε) := by
    unfold rareReciprocalTail
    rw [← sum_filter]
    have hsub : u.filter (fun a => Y<a ∧ a∈S ∧
        (ArithmeticFunction.cardFactors a : ℝ) ≤ ε*Real.log (Real.log (a : ℝ))) ⊆
      (Ioc Y (u.sup id)).filter (fun a => a∈S ∧
        (ArithmeticFunction.cardFactors a : ℝ) ≤ ε*Real.log (Real.log (a : ℝ))) := by
      intro a ha
      obtain ⟨hau,hYa,haS,haω⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hYa,Finset.le_sup (f:=id) hau⟩,haS,haω⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun a ha hnot => by positivity)).trans
      (hbound (u.sup id) Y hY)
  have hs := summable_of_sum_le (rareReciprocalTail_nonneg S ε Y) hb
  exact ⟨hs,hs.tsum_le_of_sum_le hb⟩

/-- Every finite reciprocal tail is a partial sum of the literal series. -/
theorem HasSummableRareSmallOmega.to_finite {S : Set ℕ} {ε : ℝ}
    (hS : HasSummableRareSmallOmega S ε) : HasRareSmallOmega S ε := by
  obtain ⟨C,hC,hbound⟩ := hS
  refine ⟨C,hC,?_⟩
  intro X Y hY
  obtain ⟨hs,hb⟩ := hbound Y hY
  have he :
      (∑ a∈(Ioc Y X).filter (fun a => a∈S ∧
        (ArithmeticFunction.cardFactors a : ℝ) ≤ ε*Real.log (Real.log (a : ℝ))), (1 : ℝ)/a) =
      ∑ a∈Ioc Y X, rareReciprocalTail S ε Y a := by
    rw [sum_filter]
    apply sum_congr rfl
    intro a ha
    simp only [rareReciprocalTail, (mem_Ioc.mp ha).1, true_and]
  rw [he]
  exact (hs.sum_le_tsum (Ioc Y X) (fun a ha => rareReciprocalTail_nonneg S ε Y a)).trans hb

/-- No information is lost by expressing the positive tail through all
its finite partial sums. -/
theorem hasRareSmallOmega_iff_summable (S : Set ℕ) (ε : ℝ) :
    HasRareSmallOmega S ε ↔ HasSummableRareSmallOmega S ε :=
  ⟨HasRareSmallOmega.to_summable, HasSummableRareSmallOmega.to_finite⟩

/-- Real lower cutoffs retain the same tail after taking the floor. -/
def realRareReciprocalTail (S : Set ℕ) (ε Y : ℝ) (a : ℕ) : ℝ :=
  if Y<(a : ℝ) ∧ a∈S ∧ (ArithmeticFunction.cardFactors a : ℝ) ≤
      ε*Real.log (Real.log (a : ℝ)) then (1 : ℝ)/a else 0

theorem realRareReciprocalTail_eq_floor (S : Set ℕ) (ε : ℝ) {Y : ℝ}
    (hY : 0≤Y) : realRareReciprocalTail S ε Y = rareReciprocalTail S ε ⌊Y⌋₊ := by
  funext a
  simp only [realRareReciprocalTail,rareReciprocalTail,Nat.floor_lt hY]

/-- The printed real-cutoff infinite-tail condition. -/
def HasRealSummableRareSmallOmega (S : Set ℕ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ Y : ℝ, 3≤Y →
    Summable (realRareReciprocalTail S ε Y) ∧
      (∑' a : ℕ, realRareReciprocalTail S ε Y a) ≤ C*(Real.log Y)^(-ε)

/-- Natural finite tails supply the literal real infinite tails. -/
theorem HasRareSmallOmega.to_real_summable {S : Set ℕ} {ε : ℝ}
    (hε : 0≤ε) (hS : HasRareSmallOmega S ε) : HasRealSummableRareSmallOmega S ε := by
  obtain ⟨C,hC,hbound⟩ := hS.to_summable
  refine ⟨C*(2 : ℝ)^ε,by positivity,?_⟩
  intro Y hY
  obtain ⟨hN,hlog⟩ := log_floor_lower hY
  obtain ⟨hs,hb⟩ := hbound ⌊Y⌋₊ hN
  rw [realRareReciprocalTail_eq_floor S ε (by linarith)]
  refine ⟨hs,hb.trans ?_⟩
  have hlY : 0<Real.log Y := Real.log_pos (by linarith)
  have hp : (Real.log (⌊Y⌋₊ : ℝ))^(-ε) ≤ (2 : ℝ)^ε*(Real.log Y)^(-ε) := by
    calc
      _ ≤ (Real.log Y/2)^(-ε) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlog (by linarith)
      _ = _ := by
        rw [Real.div_rpow hlY.le (by norm_num),Real.rpow_neg (by norm_num : (0 : ℝ)≤2),
          div_inv_eq_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left hp hC.le).trans_eq (by ring)

/-- The real infinite-tail input gives every natural finite tail. -/
theorem HasRealSummableRareSmallOmega.to_finite {S : Set ℕ} {ε : ℝ}
    (hS : HasRealSummableRareSmallOmega S ε) : HasRareSmallOmega S ε := by
  obtain ⟨C,hC,hb⟩ := hS
  apply HasSummableRareSmallOmega.to_finite
  refine ⟨C,hC,?_⟩
  intro Y hY
  have hh := hb (Y : ℝ) (by exact_mod_cast hY)
  simpa only [realRareReciprocalTail_eq_floor S ε (Nat.cast_nonneg Y),Nat.floor_natCast] using hh

end LambertDigits.Primes.Shifted
#print axioms LambertDigits.Primes.Shifted.rareReciprocalTail_nonneg
#print axioms LambertDigits.Primes.Shifted.HasRareSmallOmega.to_summable
#print axioms LambertDigits.Primes.Shifted.HasSummableRareSmallOmega.to_finite
#print axioms LambertDigits.Primes.Shifted.hasRareSmallOmega_iff_summable
#print axioms LambertDigits.Primes.Shifted.realRareReciprocalTail_eq_floor
#print axioms LambertDigits.Primes.Shifted.HasRareSmallOmega.to_real_summable
#print axioms LambertDigits.Primes.Shifted.HasRealSummableRareSmallOmega.to_finite
