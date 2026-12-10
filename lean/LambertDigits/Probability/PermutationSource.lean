import LambertDigits.Probability.UniformDistribution
import Mathlib.Data.Fintype.Perm

/-!
# The uniform permutation as a common finite source process

The source is the exact image of the uniform distribution on all
permutations. Its reference consists of independent uniform site values.
-/

noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability

/-- The full path law of a uniform permutation. -/
def permutationLaw (q : ℕ) : Law (Fin q → Fin q) :=
  imageLaw (equalLaw (Equiv.Perm (Fin q)))
    (fun σ : Equiv.Perm (Fin q) => (σ : Fin q → Fin q))

/-- The independent uniform site reference. -/
def permutationReference (q : ℕ) (_i _z : Fin q) : ℝ := 1 / (q : ℝ)

theorem permutation_reference_pos (q : ℕ) (i z : Fin q) :
    0 < permutationReference q i z := by
  unfold permutationReference
  apply one_div_pos.mpr
  exact_mod_cast Nat.zero_lt_of_lt i.isLt

theorem permutation_reference_sum (q : ℕ) (i : Fin q) :
    ∑ z, permutationReference q i z = 1 := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  simp [permutationReference, hq]

/-- Embedding permutations into paths loses no information. -/
theorem permutation_path_injective (q : ℕ) :
    Function.Injective (fun σ : Equiv.Perm (Fin q) => (σ : Fin q → Fin q)) := by
  intro σ τ h
  exact Equiv.ext (fun i => congrFun h i)

/-- Every permutation path has mass exactly 1/q!. -/
theorem permutation_law_mass_perm (q : ℕ) (σ : Equiv.Perm (Fin q)) :
    (permutationLaw q).mass (σ : Fin q → Fin q) = 1 / (q.factorial : ℝ) := by
  change imageWeight (equalLaw (Equiv.Perm (Fin q))).mass
    (fun τ : Equiv.Perm (Fin q) => (τ : Fin q → Fin q)) σ = _
  rw [image_weight_injective_atom _ _ (permutation_path_injective q), equal_law_mass]
  simp only [Fintype.card_perm, Fintype.card_fin]

theorem permutation_law_mass_bijective {q : ℕ} (x : Fin q → Fin q)
    (hx : Function.Bijective x) :
    (permutationLaw q).mass x = 1 / (q.factorial : ℝ) :=
  permutation_law_mass_perm q (Equiv.ofBijective x hx)

/-- Exact zero mass outside the bijective paths. -/
theorem permutation_law_mass (q : ℕ) (x : Fin q → Fin q) :
    (permutationLaw q).mass x =
      if Function.Bijective x then 1 / (q.factorial : ℝ) else 0 := by
  by_cases hx : Function.Bijective x
  · rw [if_pos hx]
    exact permutation_law_mass_bijective x hx
  · rw [if_neg hx]
    have hn (σ : Equiv.Perm (Fin q)) : (σ : Fin q → Fin q) ≠ x := by
      intro h
      exact hx (h ▸ σ.bijective)
    simp [permutationLaw, imageLaw, imageWeight, hn]

/-- The actual support consists exactly of permutation paths. -/
theorem permutation_law_ne_zero_iff (q : ℕ) (x : Fin q → Fin q) :
    (permutationLaw q).mass x ≠ 0 ↔ Function.Bijective x := by
  have hf : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
  rw [permutation_law_mass]
  by_cases hx : Function.Bijective x <;> simp [hx, hf]

/-- Every actual site lies in the support of the uniform product reference. -/
theorem permutation_absolute_continuous (q : ℕ) :
    absoluteContinuous (permutationLaw q).mass
      (fun x => ∏ i, permutationReference q i (x i)) := by
  intro x _
  exact prod_ne_zero_iff.mpr (fun i _ => (permutation_reference_pos q i (x i)).ne')

/-- Uniform permutation averages can be computed directly on the source alphabet. -/
theorem permutation_expectation (q : ℕ) (f : (Fin q → Fin q) → ℝ) :
    expectation (permutationLaw q).mass f =
      expectation (equalLaw (Equiv.Perm (Fin q))).mass
        (fun σ : Equiv.Perm (Fin q) => f σ) :=
  image_weight_expectation _ _ _

/-- Symmetry under arbitrary renaming of the values read. -/
theorem permutation_law_value_symmetry (q : ℕ) (e : Equiv.Perm (Fin q))
    (x : Fin q → Fin q) :
    (permutationLaw q).mass (fun i => e (x i)) = (permutationLaw q).mass x := by
  have he : Function.Bijective (fun i => e (x i)) ↔ Function.Bijective x := by
    constructor
    · intro h
      have hh := e.symm.bijective.comp h
      simpa only [Function.comp_def, Equiv.symm_apply_apply] using hh
    · exact fun h => e.bijective.comp h
  simp only [permutation_law_mass, he]

/-- The exact product-KL budget of the permutation source. -/
theorem permutation_KL {q : ℕ} (hq : 0 < q) :
    kl (permutationLaw q).mass (fun x => ∏ i, permutationReference q i (x i)) =
      (q : ℝ) * Real.log q - Real.log (q.factorial : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hf0 : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
  have hp (x : Fin q → Fin q) : (∏ i, permutationReference q i (x i)) =
      (1 / (q : ℝ)) ^ q := by simp [permutationReference]
  have hlog (x : Fin q → Fin q) (hx : (permutationLaw q).mass x ≠ 0) :
      Real.log ((permutationLaw q).mass x / ∏ i, permutationReference q i (x i)) =
        (q : ℝ) * Real.log q - Real.log (q.factorial : ℝ) := by
    rw [permutation_law_mass_bijective x ((permutation_law_ne_zero_iff q x).mp hx), hp]
    rw [Real.log_div (one_div_ne_zero hf0) (pow_ne_zero q (one_div_ne_zero hq0)),
      Real.log_div one_ne_zero hf0, Real.log_pow, Real.log_div one_ne_zero hq0,
      Real.log_one]
    ring
  calc
    _ = expectation (permutationLaw q).mass
        (fun _ => (q : ℝ) * Real.log q - Real.log (q.factorial : ℝ)) := by
      apply sum_congr rfl
      intro x _
      by_cases hx : (permutationLaw q).mass x = 0
      · simp only [hx, zero_mul]
      · rw [hlog x hx]
    _ = _ := expectation_constant _ _

#print axioms permutation_law_ne_zero_iff
#print axioms permutation_KL

end LambertDigits.Probability
