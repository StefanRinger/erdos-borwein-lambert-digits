import LambertDigits.Arithmetic.Model.ModelWindowPoisson
import LambertDigits.Arithmetic.Model.ModelPrimeExclusivity

/-!
# Actual shift residues in the independent reference model

The residue class indicator
is literally the divisibility predicate p∣n+t. The entire independent
residue class model is then identified with the Poisson count law
of the central model assumption. The arithmetic sieve comparison
on the interval sample is still not assumed in advance here.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelImport
open DiscreteDistribution ModelOnePrime ModelWindow

set_option backward.isDefEq.respectTransparency false

/-- The actual source residue class at an individual prime. -/
def sourcesRemainder (p : ℕ) (hp : 0 < p) (n : ℕ) : Fin p :=
  ⟨n % p, Nat.mod_lt n hp⟩

theorem residue_classes_indicator_eq_divisibility (T : Finset ℕ) (p : ℕ)
    (hp : 0 < p) (n : ℕ) (t : Offset T) :
    residueClassesIndicator (fun u : Offset T => site p hp u.val) (sourcesRemainder p hp n) t =
      if p ∣ n + t.val then 1 else 0 := by
  have heq : site p hp t.val = sourcesRemainder p hp n ↔ p ∣ n + t.val := by
    rw [Fin.ext_iff]
    change (site p hp t.val).val = n % p ↔ p ∣ n + t.val
    rw [eq_comm, ← divisible_iff_site]
  simp only [residueClassesIndicator, heq]

/-- Summing the concrete residue class indicators counts exactly the
prime divisors in the prescribed window at each coordinate. -/
theorem residue_classes_indicators_sum_eq_count (T P : Finset ℕ)
    (hpos : ∀ p : ↥P, 0 < p.val) (n : ℕ) :
    (fun t : Offset T => ∑ p : ↥P,
      residueClassesIndicator (fun u : Offset T => site p.val (hpos p) u.val)
        (sourcesRemainder p.val (hpos p) n) t) = count T P n := by
  funext t
  simp_rw [residue_classes_indicator_eq_divisibility]
  change (∑ p : ↥P, if p.val ∣ n + t.val then 1 else 0) =
    (P.filter fun p => p ∣ n + t.val).card
  calc
    _ = ∑ p ∈ P, if p ∣ n + t.val then 1 else 0 :=
      Finset.sum_coe_sort P (fun p : ℕ => if p ∣ n + t.val then 1 else 0)
    _ = _ := by rw [← sum_filter]; simp

/-- The independent comparison law of the actual arithmetic count,
before the sieve comparison still to be established. -/
def residueClassesReferenceLaw (T P : Finset ℕ) (hpos : ∀ p : ↥P, 0 < p.val) :
    DiscreteDistribution (Offset T → ℕ) :=
  residueClassesWindowLaw (fun p : ↥P => p.val) hpos
    (fun p (t : Offset T) => site p.val (hpos p) t.val)

theorem window_mean_eq_mean (P : Finset ℕ) :
    windowMean (fun p : ↥P => p.val) = mean P := by
  unfold windowMean mean
  rw [Finset.sum_coe_sort P (fun p : ℕ => (p : ℝ)⁻¹)]
  simp only [one_div]

theorem window_poisson_law_eq_poisson_law (T P : Finset ℕ) :
    windowPoissonLaw (I := Offset T) (fun p : ↥P => p.val) =
      ModelImport.poissonLaw T P := by
  apply DiscreteDistribution.ext_mass
  intro v
  change (∏ t : Offset T, PaperParameter.poissonMass
    (windowMean (fun p : ↥P => p.val)) (v t)) =
      ∏ t : Offset T, PaperParameter.poissonMass (mean P) (v t)
  rw [window_mean_eq_mean]

/-- A direct fully established part of Lemma. The only comparison
still missing is that between the arithmetic sample and the independent
residue class reference law explicitly defined here.
-/
theorem residue_classes_reference_poisson_total_variation (T P : Finset ℕ) {xi : ℝ}
    (hxi : 2 ≤ xi) (hT : (T.card : ℝ) ≤ xi ^ 3)
    (hdiam : ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12)
    (hP : ∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ)) :
    (residueClassesReferenceLaw T P (fun p => (hP p.val p.property).1.pos)).totalvariation
      (ModelImport.poissonLaw T P) ≤ 2 * xi ^ 6 / (xi ^ 12 - 1) := by
  let hpos : ∀ p : ↥P, 0 < p.val := fun p => (hP p.val p.property).1.pos
  have hinj (p : ↥P) : Function.Injective
      (fun t : Offset T => site p.val (hpos p) t.val) := by
    apply site_offset_injective
    intro t ht u hu
    exact (hdiam t ht u hu).trans (hP p.val p.property).2
  have h := residue_classes_window_total_variation_xi (I := Offset T) P hxi
    (by simpa only [Fintype.card_coe] using hT)
    (fun p hp => (hP p hp).2) hpos
    (fun p (t : Offset T) => site p.val (hpos p) t.val) hinj
  rw [window_poisson_law_eq_poisson_law T P] at h
  exact h

#print axioms residue_classes_indicator_eq_divisibility
#print axioms residue_classes_indicators_sum_eq_count
#print axioms residue_classes_reference_poisson_total_variation

end LambertDigits.Arithmetic.Model.ModelImport
