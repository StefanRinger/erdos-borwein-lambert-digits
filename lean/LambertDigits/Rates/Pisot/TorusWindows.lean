import LambertDigits.Rates.Pisot.FiniteWords
import LambertDigits.Pisot.Parry.Strip

/-! Genuine finite digit windows for the consecutive-power Pisot torus orbit. -/
noncomputable section
open Finset Set Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry
open scoped Classical
namespace LambertDigits.Rates.Pisot
variable {β x : ℝ}

/-- The ordinary finite greedy radix polynomial of a finite word. -/
def windowPrefixValue {k : ℕ} (β : ℝ) (w : Fin k → ℕ) : ℝ :=
  ∑ j : Fin k, (w j : ℝ) / β^(j.val+1)

/-- A finite past/future window, expressed modulo the integer trace correction.
The first `R` digits are the past and the remaining `r` digits the future. -/
def greedyTorusWindow (β : ℝ) (R r : ℕ) (w : Fin (R+r) → ℕ) :
    UnitAddTorus (Fin (pisotDegree β)) :=
  torusPowerOrbit β (windowPrefixValue β w) (pisotDegree β) R

def finiteTorusWindow (β : ℝ) (R r : ℕ) (w : FiniteGreedyWord β (R+r)) :
    UnitAddTorus (Fin (pisotDegree β)) :=
  greedyTorusWindow β R r (fun j => (w j).val)

theorem windowPrefixValue_actual (β x : ℝ) (k : ℕ) :
    windowPrefixValue β (greedyWord β x k 0) =
      ∑ j ∈ range k, (greedyDigit β x j : ℝ) / β^(j+1) := by
  unfold windowPrefixValue greedyWord
  simp only [Nat.zero_add]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => (greedyDigit β x j : ℝ) / β^(j+1)) k

/-- Truncating the future costs exactly the geometric radix tail in torus distance. -/
theorem greedyTorusWindow_future_error (hβ : 0<β) (hx : x∈Icc (0:ℝ) 1) (R r : ℕ) :
    dist (torusPowerOrbit β x (pisotDegree β) R)
      (greedyTorusWindow β R r (greedyWord β x (R+r) 0)) ≤
        ‖powerVector (pisotDegree β) β‖ / β^r := by
  have hp := greedyPrefix_error_mem_Icc hβ hx (R+r)
  rw [←windowPrefixValue_actual] at hp
  rw [greedyTorusWindow,torusPowerOrbit_as_quotient,torusPowerOrbit_as_quotient]
  calc
    _ ≤ ‖((β^R*x) • powerVector (pisotDegree β) β)-
      ((β^R*windowPrefixValue β (greedyWord β x (R+r) 0)) • powerVector (pisotDegree β) β)‖ :=
      torusClass_dist_le_norm _ _
    _ = β^R * |x-windowPrefixValue β (greedyWord β x (R+r) 0)| *
        ‖powerVector (pisotDegree β) β‖ := by
      rw [←sub_smul,norm_smul,Real.norm_eq_abs,←mul_sub,abs_mul,
        abs_of_nonneg (pow_nonneg hβ.le R)]
    _ ≤ β^R * ((β^(R+r))⁻¹) * ‖powerVector (pisotDegree β) β‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hβ.le R)
      rw [abs_of_nonneg hp.1]
      exact hp.2
    _ = _ := by
      rw [pow_add]
      field_simp

/-- The literal finite greedy window approximates the
actual power orbit, uniformly in the initial point and both window lengths. -/
theorem exists_greedyTorusWindow_error (hβ : IsPisot β) :
    ∃ C : ℝ, 0<C ∧ ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧
      ∀ x : ℝ, x∈Icc (0:ℝ) 1 → ∀ m R r : ℕ,
        dist (torusPowerOrbit β x (pisotDegree β) (m+R))
          (greedyTorusWindow β R r (greedyWord β x (R+r) m)) ≤
            C*ρ^R+‖powerVector (pisotDegree β) β‖/β^r := by
  obtain ⟨C,hC,ρ,hρ,hρ1,hw⟩ := exists_greedyPower_window_approx hβ
  refine ⟨C,hC,ρ,hρ,hρ1,?_⟩
  intro x hx m R r
  have hfirst := hw x hx (m+R) R (by omega)
  have hsecond := greedyTorusWindow_future_error (lt_trans zero_lt_one hβ.1)
    (betaMap_iterate_mem_Icc β hx m) R r
  rw [greedyWord_iterate,Nat.zero_add] at hsecond
  simp only [Nat.add_sub_cancel] at hfirst
  exact (dist_triangle _ _ _).trans (add_le_add hfirst hsecond)

/-- The finite-alphabet window is exactly the same observation on every actual orbit. -/
theorem finiteTorusWindow_actual (hβ : 0≤β) (hx : x∈Ico (0:ℝ) 1) (m R r : ℕ) :
    finiteTorusWindow β R r (finiteGreedyWord β (R+r) m x)=
      greedyTorusWindow β R r (greedyWord β x (R+r) m) := by
  unfold finiteTorusWindow
  congr 1
  funext j
  exact finiteGreedyWord_val hβ hx _ _ _

#print axioms exists_greedyTorusWindow_error
end LambertDigits.Rates.Pisot
