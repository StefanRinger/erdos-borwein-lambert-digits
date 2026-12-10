import LambertDigits.Additive.SingleCellPoissonMass
import LambertDigits.Poisson.Hits.WindowRecovery

/-! # Exact bounded single-cell tests and restoration of deleted lists -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- The actual mean of a bounded hit-count test along one path. -/
def singleCellPathMean {J k : ℕ} (x : Fin k → Finset (Fin J)) (φ : ℕ → ℝ) : ℝ :=
  (∑ a : Fin J, φ (ReadField.hits x a)) / J

/-- The same test under the original joint field law. -/
def singleCellTestMean {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (φ : ℕ → ℝ) : ℝ :=
  (∑ s, F.π s * ∑ a : Fin J, F.expectation s (fun x => φ (ReadField.hits x a))) / J

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The generic bounded cell test specializes to the exact atom frequency. -/
theorem singleCellTestAtom {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (v : ℕ) :
    singleCellTestMean F (fun n => if n=v then 1 else 0) = singleCellAtomMean F v := rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The original field test is exactly the original expectation of its path mean. -/
theorem singleCellTestMeanExpectation {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (φ : ℕ → ℝ) :
    singleCellTestMean F φ = ∑ s, F.π s * F.expectation s (fun x => singleCellPathMean x φ) := by
  calc
    singleCellTestMean F φ = (∑ s, F.π s * ∑ x, F.P s x *
        ∑ a : Fin J, φ (ReadField.hits x a)) / J := by
      unfold singleCellTestMean ReadField.expectation
      congr 1
      apply sum_congr rfl
      intro s hs
      congr 1
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      unfold ReadField.expectation
      simp_rw [singleCellPathMean,←mul_div_assoc,←sum_div]
      simp_rw [←mul_div_assoc,←sum_div]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
A nonnegative count test has a nonnegative original cell mean. -/
theorem singleCellPathMeanNonneg {J k : ℕ} (x : Fin k → Finset (Fin J))
    (φ : ℕ → ℝ) (hφ : ∀ n, 0 ≤ φ n) : 0 ≤ singleCellPathMean x φ := by
  exact div_nonneg (sum_nonneg (fun a ha => hφ _)) (Nat.cast_nonneg _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
A test bounded by one stays bounded after averaging all original cells. -/
theorem singleCellPathMeanLeOne {J k : ℕ} (x : Fin k → Finset (Fin J))
    (φ : ℕ → ℝ) (hφ : ∀ n, φ n ≤ 1) : singleCellPathMean x φ ≤ 1 := by
  have hsum : (∑ a : Fin J, φ (ReadField.hits x a)) ≤ (J : ℝ) := by
    calc
      _ ≤ ∑ _a : Fin J, (1 : ℝ) := sum_le_sum (fun a ha => hφ _)
      _ = _ := by simp
  exact (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)).trans (div_self_le_one _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The one-cell window average is precisely the literal count-test average. -/
theorem singleCellWindowTestEq {J k : ℕ} (x : Fin k → Finset (Fin J)) (φ : ℕ → ℂ) :
    LambertDigits.Poisson.Hits.windowTestMean (singleCellWindows J) (ReadField.hits x) (fun v => φ (v 0)) =
      (∑ a : Fin J, φ (ReadField.hits x a)) / (J : ℂ) := by
  unfold LambertDigits.Poisson.Hits.windowTestMean
  rw [singleCellWindowsCard,singleCellWindows,sum_image]
  · rfl
  · intro a ha b hb hab
    exact singleCellWindowInjective hab

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Restoring actual deleted incidences controls every bounded count test,
in both directions, with the original total cell normalization. -/
theorem singleCellPathMeanRestoration {J k : ℕ}
    (x y : Fin k → Finset (Fin J)) (hsub : ∀ i, x i ⊆ y i)
    (φ : ℕ → ℝ) (hφ0 : ∀ n, 0 ≤ φ n) (hφ1 : ∀ n, φ n ≤ 1) :
    |singleCellPathMean x φ-singleCellPathMean y φ| ≤
      2 * (∑ i, ((y i \ x i).card : ℝ)) / J := by
  have h := LambertDigits.Poisson.Hits.window_test_mean_lists_recovery (singleCellWindows J) 1
    singleCellWindowsOverlap x y hsub (fun v => (φ (v 0) : ℂ)) 1
    (by norm_num) (by
      intro v
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hφ0 _)]
      exact hφ1 _)
  rw [singleCellWindowTestEq x (fun n => (φ n : ℂ)),
    singleCellWindowTestEq y (fun n => (φ n : ℂ)),singleCellWindowsCard] at h
  have he (z : Fin k → Finset (Fin J)) :
      (∑ a : Fin J, (φ (ReadField.hits z a) : ℂ)) / (J : ℂ) =
        (singleCellPathMean z φ : ℂ) := by
    unfold singleCellPathMean
    push_cast
    rfl
  rw [he x,he y,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  simpa only [mul_one,Nat.cast_one] using h

end LambertDigits.Additive
