import LambertDigits.Additive.NonlinearClassExceptions

/-! # Actual square and exterior-prime cap failures on nonlinear offsets -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive.Nonlinear
open PaperParameter
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
large-prime square test is imposed on the full real source plus offset. -/
def largeSquareFailure (alpha Y : ℝ) (n : ℕ) : Prop :=
  ∃t∈offsets alpha Y,∃p : ℕ,p.Prime ∧ P Y<p ∧ p^2∣n+t

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
outside-window distinct-prime cap on every original candidate offset. -/
def restCapFailure (alpha Y : ℝ) (n : ℕ) : Prop :=
  ∃t∈offsets alpha Y,w Y<((n+t).primeFactors.filter
    (fun p : ℕ => windowUpper Y<(p : ℝ))).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the square
exception is measured in the unchanged two-stage arithmetic source law. -/
def largeSquareMass (alpha Y : ℝ) : ℝ :=
  samplesMean (N Y) (Q Y) (fun n => if largeSquareFailure alpha Y n then (1 : ℝ) else 0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the common
rest-cap exception uses the original arithmetic source law. -/
def restCapMass (alpha Y : ℝ) : ℝ :=
  samplesMean (N Y) (Q Y) (fun n => if restCapFailure alpha Y n then (1 : ℝ) else 0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), this common
source failure is exactly the union needed beyond the initial class tests. -/
def arithmeticFailure (alpha Y : ℝ) (n : ℕ) : Prop :=
  largeSquareFailure alpha Y n ∨ restCapFailure alpha Y n

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the common
arithmetic source failure is not reweighted or conditioned. -/
def arithmeticFailureMass (alpha Y : ℝ) : ℝ :=
  samplesMean (N Y) (Q Y) (fun n => if arithmeticFailure alpha Y n then (1 : ℝ) else 0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), saturation
is genuinely periodic under the unchanged saturated paper modulus. -/
theorem saturationFailureModEq (alpha Y : ℝ) {n a : ℕ}
    (hna : Nat.ModEq (Q Y) n a) :
    saturationFailure alpha Y n ↔ saturationFailure alpha Y a := by
  simp only [saturationFailure]
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  exact (hna.add_right t).dvd_iff (Finset.dvd_prod_of_mem (fun q => q^exponentQ Y q) hp)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), true good
initial classes supply the exact small-prime valuation comparison. -/
theorem smallValuationAtOffset {alpha Y : ℝ} {n t : ℕ} {a : Fin (Q Y)}
    (hgood : initialGood alpha Y a) (hna : Nat.ModEq (Q Y) n a.val)
    (ht : t∈offsets alpha Y) {p : ℕ} (hp : p.Prime) (hP : p≤P Y) :
    (n+t).factorization p≤(Q Y).factorization p := by
  have hs : ¬saturationFailure alpha Y n :=
    fun h => hgood.1 ((saturationFailureModEq alpha Y hna).mp h)
  by_cases hnt : n+t=0
  · simp [hnt]
  have hpP := Nat.mem_primesLE.mpr ⟨hP,hp⟩
  have hQval : exponentQ Y p≤(Q Y).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Q_pos Y).ne').mp
      (Finset.dvd_prod_of_mem (fun q => q^exponentQ Y q) hpP)
  have hval : (n+t).factorization p<exponentQ Y p := by
    apply lt_of_not_ge
    intro hh
    exact hs ⟨t,ht,p,hpP,(hp.pow_dvd_iff_le_factorization hnt).mpr hh⟩
  exact hval.le.trans hQval

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the common
square event supplies every actual squarefree comparison at a read offset. -/
theorem noLargeSquareAtOffset {alpha Y : ℝ} {n t : ℕ}
    (hgood : ¬largeSquareFailure alpha Y n) (ht : t∈offsets alpha Y)
    {p : ℕ} (hp : p.Prime) (hP : P Y<p) : ¬p^2∣n+t :=
  fun hsq => hgood ⟨t,ht,p,hp,hP,hsq⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
rest cap is available simultaneously at all original read offsets. -/
theorem restCapAtOffset {alpha Y : ℝ} {n t : ℕ}
    (hgood : ¬restCapFailure alpha Y n) (ht : t∈offsets alpha Y) :
    ((n+t).primeFactors.filter (fun p : ℕ => windowUpper Y<(p : ℝ))).card≤w Y := by
  exact le_of_not_gt (fun hh => hgood ⟨t,ht,hh⟩)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), actual
large-square mass is nonnegative without source-law conditioning. -/
theorem largeSquareMassNonneg (alpha Y : ℝ) : 0≤largeSquareMass alpha Y := by
  rw [largeSquareMass,←sum_point_mass_mul (Q_pos Y)]
  exact sum_nonneg (fun n _ => mul_nonneg (point_mass_nonneg _ _ n) (by split_ifs <;> norm_num))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), actual
common rest-cap mass is nonnegative. -/
theorem restCapMassNonneg (alpha Y : ℝ) : 0≤restCapMass alpha Y := by
  rw [restCapMass,←sum_point_mass_mul (Q_pos Y)]
  exact sum_nonneg (fun n _ => mul_nonneg (point_mass_nonneg _ _ n) (by split_ifs <;> norm_num))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
common source failure has nonnegative original sample mass. -/
theorem arithmeticFailureMassNonneg (alpha Y : ℝ) : 0≤arithmeticFailureMass alpha Y := by
  rw [arithmeticFailureMass,←sum_point_mass_mul (Q_pos Y)]
  exact sum_nonneg (fun n _ => mul_nonneg (point_mass_nonneg _ _ n) (by split_ifs <;> norm_num))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
common source event pays the two existing exception estimates additively. -/
theorem arithmeticFailureMassLe (alpha Y : ℝ) :
    arithmeticFailureMass alpha Y≤largeSquareMass alpha Y+restCapMass alpha Y := by
  simp only [arithmeticFailureMass,largeSquareMass,restCapMass,←sum_point_mass_mul (Q_pos Y)]
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have hp : (if arithmeticFailure alpha Y n then (1 : ℝ) else 0)≤
      (if largeSquareFailure alpha Y n then (1 : ℝ) else 0)+
      (if restCapFailure alpha Y n then (1 : ℝ) else 0) := by
    unfold arithmeticFailure
    split_ifs <;> simp_all
  simpa only [mul_add] using mul_le_mul_of_nonneg_left hp (point_mass_nonneg _ _ n)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the existing
finite square bound applies directly to the genuine nonlinear offsets. -/
theorem largeSquareMassBound (alpha Y : ℝ) (hP : 0<P Y)
    (hN : 4*(Q Y : ℝ)≤N Y) (hT : ∀t∈offsets alpha Y,(t : ℝ)≤N Y) :
    largeSquareMass alpha Y≤6*((offsets alpha Y).card : ℝ)/(P Y : ℝ) := by
  rw [largeSquareMass,←sum_point_mass_mul (Q_pos Y)]
  convert sample_large_squares_le (Q_pos Y) hP hN (offsets alpha Y) hT using 1
  apply sum_congr rfl
  intro n hn
  congr 1
  unfold largeSquareFailure
  split_ifs <;> rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the unchanged
arithmetic moment bounds the genuine simultaneous nonlinear rest cap. -/
theorem restCapMassFiniteBound (alpha Y : ℝ) (hN : 4*(Q Y : ℝ)≤N Y)
    (hT : ∀t∈offsets alpha Y,(t : ℝ)≤N Y) {z : ℝ} (hz1 : 1<z) (hz2 : z<2) :
    restCapMass alpha Y≤6*((offsets alpha Y).card : ℝ)*z^(-(w Y : ℝ))*
      exp ((z-1)*primeWindow (windowUpper Y) (3*N Y)+momentError z) := by
  have hh := sample_distinct_tail_le {p : ℕ | windowUpper Y<(p : ℝ)}
    (Q_pos Y) hN (offsets alpha Y) hT (B := (w Y : ℝ)) hz1 hz2
  rw [restCapMass,←sum_point_mass_mul (Q_pos Y)]
  convert hh using 1
  · apply sum_congr rfl
    intro n hn
    congr 1
    simp only [restCapFailure,Set.mem_ofPred_eq,Nat.cast_lt]
    split_ifs <;> rfl
  · simp only [primeWindow,one_div,Set.mem_ofPred_eq]

end LambertDigits.Additive.Nonlinear

#print axioms LambertDigits.Additive.Nonlinear.restCapMassFiniteBound
