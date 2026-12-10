import LambertDigits.Collision.TwoShiftNormalization
import LambertDigits.Collision.GlobalEvent

/-!
# Transfer to middle prime statistics and two Poisson variables

Differences are
integers; in particular, no natural subtraction is used. The Poisson
side is explicitly reindexed as the joint mass on ℕ×ℕ.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

abbrev twoCount (b : ℕ) := LambertDigits.Arithmetic.Model.ModelImport.Offset (twoShiftSet b) → ℕ

def twoShiftZero (b : ℕ) : LambertDigits.Arithmetic.Model.ModelImport.Offset (twoShiftSet b) :=
  ⟨0, mem_two_shift_set.mpr (Or.inl rfl)⟩

def twoShiftRight (b : ℕ) : LambertDigits.Arithmetic.Model.ModelImport.Offset (twoShiftSet b) :=
  ⟨b, mem_two_shift_set.mpr (Or.inr rfl)⟩

def twoDifference (b : ℕ) (z : twoCount b) : ℤ :=
  (z (twoShiftRight b) : ℤ) - (z (twoShiftZero b) : ℤ)

def twoShiftVectorEquiv {b : ℕ} (hb : b ≠ 0) : twoCount b ≃ ℕ × ℕ where
  toFun z := (z (twoShiftZero b), z (twoShiftRight b))
  invFun nm t := if t.val = 0 then nm.1 else nm.2
  left_inv := by
    intro z
    funext t
    rcases mem_two_shift_set.mp t.property with ht | ht
    · have he : t = twoShiftZero b := Subtype.ext ht
      subst t
      simp [twoShiftZero]
    · have he : t = twoShiftRight b := Subtype.ext ht
      subst t
      simp [twoShiftRight, hb]
  right_inv := by
    intro nm
    apply Prod.ext
    · simp [twoShiftZero]
    · simp [twoShiftRight, hb]

theorem two_shift_prod {b : ℕ} (hb : b ≠ 0) (f :
    LambertDigits.Arithmetic.Model.ModelImport.Offset (twoShiftSet b) → ℝ) :
    (∏ t, f t) = f (twoShiftZero b) * f (twoShiftRight b) := by
  have hne : twoShiftZero b ≠ twoShiftRight b := by
    intro h
    apply hb
    exact (congrArg Subtype.val h).symm
  have hu : (Finset.univ : Finset (LambertDigits.Arithmetic.Model.ModelImport.Offset (twoShiftSet b))) =
      {twoShiftZero b, twoShiftRight b} := by
    ext t
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    rcases mem_two_shift_set.mp t.property with ht | ht
    · exact Or.inl (Subtype.ext ht)
    · exact Or.inr (Subtype.ext ht)
  rw [hu, Finset.prod_pair hne]

/-- The joint law of two independent Poisson variables with the same mean,
with difference right coordinate minus left coordinate. -/
def poissonDifferenceMean (mu : ℝ) (F : ℤ → ℂ) : ℂ :=
  ∑' nm : ℕ × ℕ, Complex.ofReal
    (LambertDigits.Arithmetic.Model.PaperParameter.poissonMass mu nm.1 *
      LambertDigits.Arithmetic.Model.PaperParameter.poissonMass mu nm.2) * F ((nm.2 : ℤ) - nm.1)

/-- The imported vector law is exactly this pair product law. The statement
does not assert joint independence across different b. -/
theorem poisson_vector_mean_two {b : ℕ} (hb : b ≠ 0) (ps : Finset ℕ) (F : ℤ → ℂ) :
    poissonVectorMean (twoShiftSet b) ps (fun z => F (twoDifference b z)) =
      poissonDifferenceMean (LambertDigits.Arithmetic.Model.ModelImport.mean ps) F := by
  unfold poissonVectorMean poissonDifferenceMean
  simp_rw [two_shift_prod hb]
  exact (twoShiftVectorEquiv hb).tsum_eq (fun nm : ℕ × ℕ =>
    Complex.ofReal (LambertDigits.Arithmetic.Model.PaperParameter.poissonMass (LambertDigits.Arithmetic.Model.ModelImport.mean ps) nm.1 *
      LambertDigits.Arithmetic.Model.PaperParameter.poissonMass (LambertDigits.Arithmetic.Model.ModelImport.mean ps) nm.2) *
        F ((nm.2 : ℤ) - nm.1))

/-- The imported count is exactly the number of distinct middle prime
factors; positivity of the shifted source is visible. -/
theorem count_eq_mean_count {X u : ℝ} {T : Finset ℕ} {n : ℕ}
    (t : LambertDigits.Arithmetic.Model.ModelImport.Offset T) (hu : 0 ≤ u) (hn : n + t.val ≠ 0) :
    LambertDigits.Arithmetic.Model.ModelImport.count T (twoShiftPrimeWindow X u) n t =
      meanCount X u (n + t.val) := by
  unfold LambertDigits.Arithmetic.Model.ModelImport.count meanCount
  congr 1
  ext p
  have hpow : 0 ≤ u ^ ((lambda X ^ 4)⁻¹) := Real.rpow_nonneg hu _
  simp only [twoShiftPrimeWindow, Finset.mem_filter, Nat.mem_primesLE,
    Nat.mem_primeFactors, P, meanBound, Nat.le_floor_iff hpow]
  constructor
  · rintro ⟨⟨⟨hbound, hp⟩, hlow⟩, hdvd⟩
    exact ⟨⟨hp, hdvd, hn⟩, hlow, hbound⟩
  · rintro ⟨⟨hp, hdvd, _⟩, hlow, hbound⟩
    exact ⟨⟨⟨hbound, hp⟩, hlow⟩, hdvd⟩

theorem two_difference_count {X u : ℝ} {n b : ℕ} (hu : 0 ≤ u) (hn : n ≠ 0) :
    twoDifference b (LambertDigits.Arithmetic.Model.ModelImport.count
      (twoShiftSet b) (twoShiftPrimeWindow X u) n) =
      (meanCount X u (n + b) : ℤ) - (meanCount X u n : ℤ) := by
  unfold twoDifference
  rw [count_eq_mean_count (twoShiftRight b) hu (by
    change n + b ≠ 0
    omega)]
  rw [count_eq_mean_count (twoShiftZero b) hu (by
    change n + 0 ≠ 0
    omega)]
  simp only [twoShiftRight, twoShiftZero, Nat.add_zero]

def meanDifferenceMean (X u : ℝ) (b : ℕ) (F : ℤ → ℂ) : ℂ :=
  (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
    F ((meanCount X u (n + b) : ℤ) - (meanCount X u n : ℤ))) / (u : ℂ)

theorem u_vector_mean_two {X u : ℝ} (hu : 0 ≤ u) (b : ℕ) (F : ℤ → ℂ) :
    uVectorMean u (twoShiftSet b) (twoShiftPrimeWindow X u)
      (fun z => F (twoDifference b z)) = meanDifferenceMean X u b F := by
  unfold uVectorMean meanDifferenceMean
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by
    have hlt : ⌊u⌋₊ < n := (Finset.mem_Ioc.mp hn).1
    omega
  dsimp only
  rw [two_difference_count hu hn0]

/-- The concrete adapter reads the arithmetic middle difference and gives
the actual product of two Poisson laws, each with normalization 1/u. -/
theorem two_shift_test_error {X u : ℝ} {b : ℕ}
    (C : LambertDigits.Arithmetic.Model.ModelImport.CountCoupling u (lambda X) 1
      (twoShiftSet b) (twoShiftPrimeWindow X u) 0)
    (hu : 2 ≤ u) (hb : b ≠ 0) (F : ℤ → ℂ) {M : ℝ}
    (hF : ∀ j, ‖F j‖ ≤ M) :
    ‖meanDifferenceMean X u b F -
      poissonDifferenceMean (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u)) F‖ ≤
        16 * M / lambda X ^ 4 + M / u := by
  have hh := model_test_error_u C hu (fun z => F (twoDifference b z))
    (fun z => hF (twoDifference b z))
  rw [u_vector_mean_two (by linarith), poisson_vector_mean_two hb] at hh
  exact hh

/-- A single outer threshold works for all inner scales, all b up to H
and all bounded complex tests. -/
theorem two_shift_test_uniform (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X → ∀ (F : ℤ → ℂ) (M : ℝ),
        (∀ j, ‖F j‖ ≤ M) →
        ‖meanDifferenceMean X u b F -
          poissonDifferenceMean (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u)) F‖ ≤
            16 * M / lambda X ^ 4 + M / u := by
  filter_upwards [two_shift_count_coupling hModell,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 2] with X hC hX
  intro u hu b hb hbH F M hF
  obtain ⟨C⟩ := hC u hu b hb hbH
  exact two_shift_test_error C (hX.trans hu.1) (by omega) F hF

#print axioms poisson_vector_mean_two
#print axioms count_eq_mean_count
#print axioms two_shift_test_uniform

end LambertDigits.Collision
