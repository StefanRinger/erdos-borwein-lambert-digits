import LambertDigits.Digits.Laws.FourierLimits

/-!
# Projective coarsening of the actual marked hits

Coarsening uses the established projectivity of natural mark densities
and the exact partition of all positive sources.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Poisson.Hits
set_option backward.isDefEq.respectTransparency false

/-- A coarse mark frequency as a periodic observable defined on all ℕ.
Its value on even classes is zero; those classes carry no source. -/
def tauMarksObservable (R : ℕ) (theta : LambertDigits.Digits.Laws.OddResidue R → ℝ)
    (n : ℕ) : ℝ :=
  ∑ gamma : LambertDigits.Digits.Laws.OddResidue R,
    if n % 2 ^ R = gamma.val.val then theta gamma else 0

@[simp] theorem tau_marks_observable_mod (R : ℕ)
    (theta : LambertDigits.Digits.Laws.OddResidue R → ℝ) (n : ℕ) :
    tauMarksObservable R theta (n % 2 ^ R) = tauMarksObservable R theta n := by
  simp only [tauMarksObservable, Nat.mod_mod]

@[simp] theorem tau_marks_observable_class (R : ℕ)
    (theta : LambertDigits.Digits.Laws.OddResidue R → ℝ) (gamma : LambertDigits.Digits.Laws.OddResidue R) :
    tauMarksObservable R theta gamma.val.val = theta gamma := by
  unfold tauMarksObservable
  rw [sum_eq_single gamma]
  · simp [Nat.mod_eq_of_lt gamma.val.isLt]
  · intro delta _ hdelta
    have hne : gamma.val.val ≠ delta.val.val := by
      intro heq
      apply hdelta
      exact Subtype.ext (Fin.ext heq.symm)
    simp [Nat.mod_eq_of_lt gamma.val.isLt, hne]
  · simp

/-- The entire source population of a height with an arbitrary real
observable. The sum covers all positive sources, including multiple hits. -/
theorem tau_hits_observable_sum (R : ℕ) (hR : 1 ≤ R) (j m : ℕ)
    (f : ℕ → ℝ) :
    (∑ gamma : LambertDigits.Digits.Laws.OddResidue R,
      (LambertDigits.Digits.Laws.hitTau R j gamma m : ℝ) * f gamma.val.val) =
      ∑ n ∈ LambertDigits.Digits.Laws.sourcesTau (m + j), f (LambertDigits.Digits.Laws.markU n % 2 ^ R) := by
  have hs : ∀ n ∈ LambertDigits.Digits.Laws.sourcesTau (m + j), n ≠ 0 := by
    intro n hn
    exact Nat.ne_of_gt (LambertDigits.Digits.Laws.mem_sourcesTau.mp hn).1
  simpa only [LambertDigits.Digits.Laws.hitTau, sum_const, nsmul_eq_mul] using
    LambertDigits.Digits.Laws.sum_residue_function R hR (LambertDigits.Digits.Laws.sourcesTau (m + j)) hs f

/-- Refining the resolution leaves every coarsely periodic source observable unchanged. -/
theorem tau_hits_observable_consistent (R T : ℕ) (hR : 1 ≤ R) (hRT : R ≤ T)
    (j m : ℕ) (f : ℕ → ℝ) (hf : ∀ n, f (n % 2 ^ R) = f n) :
    (∑ delta : LambertDigits.Digits.Laws.OddResidue T,
      (LambertDigits.Digits.Laws.hitTau T j delta m : ℝ) * f delta.val.val) =
      ∑ gamma : LambertDigits.Digits.Laws.OddResidue R,
        (LambertDigits.Digits.Laws.hitTau R j gamma m : ℝ) * f gamma.val.val := by
  have hpow : 2 ^ R ∣ 2 ^ T := by
    refine ⟨2 ^ (T - R), ?_⟩
    rw [← pow_add, Nat.add_sub_of_le hRT]
  rw [tau_hits_observable_sum T (hR.trans hRT),
    tau_hits_observable_sum R hR]
  apply sum_congr rfl
  intro n _
  calc
    f (LambertDigits.Digits.Laws.markU n % 2 ^ T) =
        f ((LambertDigits.Digits.Laws.markU n % 2 ^ T) % 2 ^ R) := (hf _).symm
    _ = f (LambertDigits.Digits.Laws.markU n % 2 ^ R) :=
      congrArg f (Nat.mod_mod_of_dvd (LambertDigits.Digits.Laws.markU n) hpow)

/-- The actual weighted hits coarsen exactly. -/
theorem tau_hits_frequencies_coarsen (R T : ℕ) (hR : 1 ≤ R) (hRT : R ≤ T)
    (j m : ℕ) (theta : LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    (∑ delta : LambertDigits.Digits.Laws.OddResidue T,
      tauMarksObservable R theta delta.val.val *
        (LambertDigits.Digits.Laws.hitTau T j delta m : ℝ)) =
      ∑ gamma : LambertDigits.Digits.Laws.OddResidue R,
        theta gamma * (LambertDigits.Digits.Laws.hitTau R j gamma m : ℝ) := by
  calc
    _ = ∑ delta : LambertDigits.Digits.Laws.OddResidue T,
        (LambertDigits.Digits.Laws.hitTau T j delta m : ℝ) *
          tauMarksObservable R theta delta.val.val := by
      apply sum_congr rfl
      intro delta _
      exact mul_comm _ _
    _ = ∑ gamma : LambertDigits.Digits.Laws.OddResidue R,
        (LambertDigits.Digits.Laws.hitTau R j gamma m : ℝ) *
          tauMarksObservable R theta gamma.val.val :=
      tau_hits_observable_consistent R T hR hRT j m _
        (tau_marks_observable_mod R theta)
    _ = _ := by
      apply sum_congr rfl
      intro gamma _
      rw [tau_marks_observable_class, mul_comm]

/-- A marked Poisson exponent for exactly one height. -/
def tauPoissonMarksProduct (pi : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ)
    (theta : LambertDigits.Digits.Laws.OddResidue R → ℝ) : ℂ :=
  ∏ gamma : LambertDigits.Digits.Laws.OddResidue R,
    Complex.exp ((pi R gamma : ℂ) * (LambertDigits.Digits.Laws.expI (theta gamma) - 1))

/-- The established projectivity of densities identifies the same limiting exponent. -/
theorem tau_poisson_marks_product_coarsen {pi : LambertDigits.Digits.Laws.MarkDensity}
    (hpi : LambertDigits.Digits.Laws.marksDensities pi) (R T : ℕ) (hR : 1 ≤ R) (hRT : R ≤ T)
    (theta : LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    tauPoissonMarksProduct pi T
      (fun delta => tauMarksObservable R theta delta.val.val) =
      tauPoissonMarksProduct pi R theta := by
  let f : ℕ → ℂ := fun n => LambertDigits.Digits.Laws.expI (tauMarksObservable R theta n) - 1
  have hf : ∀ n, f (n % 2 ^ R) = f n := by
    intro n
    simp only [f, tau_marks_observable_mod]
  have he := hpi.observable_consistent R T hR hRT f hf
  have hs : (∑ delta : LambertDigits.Digits.Laws.OddResidue T,
      (pi T delta : ℂ) *
        (LambertDigits.Digits.Laws.expI (tauMarksObservable R theta delta.val.val) - 1)) =
      ∑ gamma : LambertDigits.Digits.Laws.OddResidue R,
        (pi R gamma : ℂ) * (LambertDigits.Digits.Laws.expI (theta gamma) - 1) := by
    simpa only [f, tau_marks_observable_class] using he
  unfold tauPoissonMarksProduct
  rw [← Complex.exp_sum, ← Complex.exp_sum, hs]

#print axioms tau_hits_observable_consistent
#print axioms tau_hits_frequencies_coarsen
#print axioms tau_poisson_marks_product_coarsen

end LambertDigits.Poisson.Hits
