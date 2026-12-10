import LambertDigits.Pairs.FixedGap.ProgressionLaw
import LambertDigits.Pairs.FixedGap.PhaseTypes

/-! # Exact finite weighting of the uniform progression law -/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: app:proof-single-gap (Appendix C.2), the literal dyadic
mass of any actual source predicate, through real endpoints. -/
def dyadicEventMass (P : ℕ → Prop) (u : ℝ) : ℝ :=
  (((Ioc ⌊u⌋₊ ⌊2*u⌋₊).filter P).card : ℝ) / u

/-- Paper: app:proof-single-gap (Appendix C.2), a bounded periodic
mark weight applied to the exact exponent equation. -/
def periodicEqualityMass {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (g : ℕ → Prop) (u : ℝ) : ℝ :=
  dyadicEventMass (fun n => g n ∧ exponentDifference d b n = m) u

/-- Paper: app:proof-single-gap (Appendix C.2), the actual finite
Q-residue coefficient of a periodic mark and the recorded phase. -/
def periodicPhaseCoefficient {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (g : ℕ → Prop) (u : ℝ) : ℝ :=
  (((range (modelPeriod u)).filter (fun n => g n ∧ recordedPhase d u b m n)).card : ℝ) /
    modelPeriod u

/-- Paper: app:proof-single-gap (Appendix C.2), the exact weighted
residue partition of any finite source, with one common periodic mark. -/
theorem periodicWeightedCard (A : Finset ℕ) {R : ℕ} (hR : 0 < R)
    (g : ℕ → Prop) (hg : Function.Periodic g R) :
    (∑ r : Fin R, if g r.val then
      (A.filter (fun n => n % R = r.val)).card else 0) = (A.filter g).card := by
  let residue : ℕ → Fin R := fun n => ⟨n % R, Nat.mod_lt n hR⟩
  have he (r : Fin R) : A.filter (fun n => residue n = r) =
      A.filter (fun n => n % R = r.val) := by
    ext n
    simp only [mem_filter, Fin.ext_iff, residue]
  have htarget : A.filter (fun n => residue n ∈ univ.filter (fun r : Fin R => g r.val)) =
      A.filter g := by
    ext n
    simp only [mem_filter, mem_univ, true_and, residue, hg.map_mod_nat]
  have hh := sum_card_fiberwise_eq_card_filter A
    (univ.filter (fun r : Fin R => g r.val)) residue
  simp_rw [he] at hh
  rw [htarget] at hh
  simpa only [sum_filter] using hh

/-- Paper: app:proof-single-gap (Appendix C.2), every fixed positive
mark period eventually divides the genuine Q and belongs to the λ²⁵ range. -/
theorem fixedModulusAdmissible (R : ℕ) (hR : 0 < R) :
    ∀ᶠ u : ℝ in atTop, R ∣ modelPeriod u ∧
      (R : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 := by
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.D_tendsto.eventually_ge_atTop R,
    lambdaTendstoAtTop.eventually_ge_atTop 1,
    lambdaTendstoAtTop.eventually_ge_atTop (R : ℝ),
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1]
      with u hD hlam hRlam hnu
  constructor
  · rw [modelPeriodEqArithmeticPeriod]
    exact LambertDigits.Arithmetic.Model.PaperParameter.dvd_Q_of_le_D_sq hlam hnu hR
      (hD.trans (by have := LambertDigits.Arithmetic.Model.PaperParameter.D_pos u; nlinarith))
  · exact hRlam.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hlam (by decide : 1 ≤ 25))

/-- Paper: app:proof-single-gap (Appendix C.2), the literal count
with a periodic weight is the exact sum of its progression counts. -/
theorem periodicEqualityMassDecomposition {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (m : ℤ)
    {R : ℕ} (hR : 0 < R) (g : ℕ → Prop) (hg : Function.Periodic g R) (u : ℝ) :
    periodicEqualityMass d b m g u =
      ∑ r : Fin R, if g r.val then progressionMass d b m (r.val : ℤ) R u else 0 := by
  let A := (Ioc ⌊u⌋₊ ⌊2*u⌋₊).filter (fun n => exponentDifference d b n = m)
  have he (r : Fin R) : (A.filter (fun n => n % R = r.val)).card =
      progressionCount d b m (r.val : ℤ) R u := by
    congr 1
    ext n
    simp only [A, progressionCount, mem_filter, ← Int.natCast_mod, Int.natCast_inj,
      Nat.mod_eq_of_lt r.isLt]
    tauto
  have hcount := periodicWeightedCard A hR g hg
  simp_rw [he] at hcount
  have hcountR :
      (∑ r : Fin R, if g r.val then (progressionCount d b m (r.val : ℤ) R u : ℝ) else 0) =
      (((Ioc ⌊u⌋₊ ⌊2*u⌋₊).filter (fun n => g n ∧ exponentDifference d b n = m)).card : ℝ) := by
    have hh := congrArg (fun n : ℕ => (n : ℝ)) hcount
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, A, filter_filter,
      and_comm] using hh
  have hh := congrArg (fun z : ℝ => z/u) hcountR.symm
  simp only [sum_div, ite_div, zero_div] at hh
  unfold periodicEqualityMass dyadicEventMass progressionMass
  convert! hh using 1 <;> congr 3 <;> ext n <;> simp

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.periodicWeightedCard
#print axioms LambertDigits.Pairs.FixedGap.periodicEqualityMassDecomposition
