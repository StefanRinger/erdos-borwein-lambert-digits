import LambertDigits.Foundations.Analytic.FreeDeletionMaskedNorms

/-! the original complex edge loss with the full padding-rho cutoff.
-/
noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:deletion, the full-rho vertex condition;
the padding density ranges over every squarefree padding divisor.
-/
def fullDeletionKeep {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ) (bad : ℤ → ℤ → Prop)
    (j : ℤ) (d : ℕ) (n : ℤ) : Prop :=
  integerEdgeKeep (retainedPrimeDivisors Q) actualPaddingCoefficient
    (actualPaddingBin η (c d) j) (actualPaddingVertex Q) L K
    (actualPaddingDegreeCut Q L) n ∧
  (actualPaddingDegree (primeTuplePool P) n : ℝ) ≤ 6*W*J ∧ ¬bad j n

/-- Paper: as:deletion, both full-rho endpoint conditions
are applied to the same original numerical edge with arbitrary row catalog R.
-/
def fullDeletionRetainedEdge {J : ℕ} (P : Fin J → Finset ℕ)
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (bad : ℤ → ℤ → Prop) (j : ℤ) (d q : ℕ) (n m : ℤ) : ℂ :=
  if fullDeletionKeep P Q η c L K W bad j d n ∧
      fullDeletionKeep P Q η c L K W bad j d m then
    uncutNumericalEdge R (eligible j) h gate d q n m else 0

/-- Paper: as:deletion, both actual positive endpoint costs
control the discarded edge; the rho catalog is independent of the tested q catalog.
-/
theorem fullDeletionEdgeBound {J : ℕ} (P : Fin J → Finset ℕ)
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (bad : ℤ → ℤ → Prop) (j : ℤ) (d q : ℕ) (n : ℤ)
    (hd : d.primeFactors.card = J) :
    ‖uncutNumericalEdge R (eligible j) h gate d q n (n + (h * q * d : ℕ)) -
      fullDeletionRetainedEdge P R Q η c L K W eligible h gate bad j
        d q n (n + (h * q * d : ℕ))‖ ≤
      positiveDeletionAtom (primeTuplePool P) Q (retainedPrimeDivisors Q) η c L K W eligible bad j d q n +
      positiveDeletionAtom (primeTuplePool P) Q (retainedPrimeDivisors Q) η c L K W eligible bad j d q
        (n + (h * q * d : ℕ)) := by
  let m := n + (h * q * d : ℕ)
  let z := uncutNumericalEdge R (eligible j) h gate d q n m
  let r := fullDeletionRetainedEdge P R Q η c L K W eligible h gate bad j d q n m
  have hop : r = z ∨ r = 0 := by
    dsimp only [r, fullDeletionRetainedEdge]
    split_ifs <;> simp only [or_true, true_or, eq_self_iff_true, z]
  by_cases ha : gate d n m ∧ q ∈ R ∧ eligible j d q ∧ (q : ℤ) ∣ n
  · have hmdiv : (q : ℤ) ∣ m := by
      dsimp [m]
      apply dvd_add ha.2.2.2
      exact_mod_cast (show q ∣ h * q * d from dvd_mul_of_dvd_left (dvd_mul_left q h) d)
    have hw : positivePrimeWeight d.primeFactors m = positivePrimeWeight d.primeFactors n := by
      have he : (h * q * d : ℕ) = (d : ℤ) * ((h * q : ℕ) : ℤ) := by push_cast; ring
      change positivePrimeWeight d.primeFactors (n + (h * q * d : ℕ)) = _
      rw [he, positivePrimeWeight_add_multiple]
    let good := fun t : ℤ =>
      integerEdgeKeep (retainedPrimeDivisors Q) actualPaddingCoefficient (actualPaddingBin η (c d) j)
        (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) t ∧
      (actualPaddingDegree (primeTuplePool P) t : ℝ) ≤ 6 * W * J ∧ ¬bad j t
    have hz : ‖z‖ ≤ actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n := by
      dsimp [z, uncutNumericalEdge]
      rw [ite_eq_left ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, rfl⟩]
      exact liouville_edge_norm_le_positive d q n m
    have hg : good n → good m → r = z := by
      intro hn hm
      exact if_pos ⟨hn,hm⟩
    have hb := norm_sub_optional_le_two_costs z r
      (actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n)
      (good n) (good m) hz hop hg
    have hcn := positiveDeletionAtom_eq_good_cost P (retainedPrimeDivisors Q) Q η c L K W eligible bad j d q n
      ha.2.2.1 ha.2.2.2 hd
    have hcm := positiveDeletionAtom_eq_good_cost P (retainedPrimeDivisors Q) Q η c L K W eligible bad j d q m
      ha.2.2.1 hmdiv hd
    change ‖z - r‖ ≤ _
    rw [hcn, hcm, hw]
    by_cases hn : good n <;> by_cases hm : good m
    all_goals
      dsimp only [good] at hn hm hb
      simpa only [hn, hm, ite_true, ite_false] using hb
  · have hz : z = 0 := by
      dsimp [z, uncutNumericalEdge]
      exact ite_eq_right (fun hcond => ha ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1⟩)
    have hr : r = 0 := hop.elim (fun he => he.trans hz) id
    change ‖z - r‖ ≤ _
    rw [hz, hr, sub_self, norm_zero]
    exact add_nonneg
      (positiveDeletionAtom_nonneg (primeTuplePool P) Q (retainedPrimeDivisors Q) η c L K W eligible bad j d q n)
      (positiveDeletionAtom_nonneg (primeTuplePool P) Q (retainedPrimeDivisors Q) η c L K W eligible bad j d q m)

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.fullDeletionEdgeBound
