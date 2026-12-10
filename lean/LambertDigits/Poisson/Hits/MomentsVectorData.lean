import LambertDigits.Probability.PoissonVector

/-! # Natural count vectors in Euclidean space -/
noncomputable section
open MeasureTheory
open scoped Classical

namespace LambertDigits.Poisson.Hits

/-- The actual natural hit counts in Euclidean vector space. -/
def natCountVector {r : ℕ} (v : Fin r → ℕ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun j => (v j : ℝ))

@[simp] theorem nat_count_vector_apply {r : ℕ} (v : Fin r → ℕ) (j : Fin r) :
    natCountVector v j = (v j : ℝ) := rfl

theorem nat_count_vector_injective {r : ℕ} :
    Function.Injective (@natCountVector r) := by
  intro v w h
  funext j
  have hc : (v j : ℝ) = (w j : ℝ) :=
    congrArg (fun z : EuclideanSpace ℝ (Fin r) => z j) h
  exact_mod_cast hc

@[fun_prop] theorem measurable_nat_count_vector {r : ℕ} :
    Measurable (@natCountVector r) := by
  unfold natCountVector
  apply (MeasurableEquiv.toLp 2 (Fin r → ℝ)).measurable.comp
  exact measurable_pi_iff.mpr fun j =>
    (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp (measurable_pi_apply j)

#print axioms nat_count_vector_injective
#print axioms measurable_nat_count_vector

end LambertDigits.Poisson.Hits
