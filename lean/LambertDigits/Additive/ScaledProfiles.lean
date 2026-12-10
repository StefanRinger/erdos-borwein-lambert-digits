import LambertDigits.Additive.ScaledPeriodicKernel
import LambertDigits.Additive.FixedPeriodCoupling
import LambertDigits.Collision.PlusSourcesMean

/-! # The existing rest envelope on the fixed fractional source grid -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical
namespace LambertDigits.Additive
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The profile rescales exactly along with the already proved kernel. -/
theorem profileFixedDivision {c : ℕ} (hc : 0 < c) (L x : ℝ) :
    gridProfile L (x / c) = gridProfile ((c : ℝ) * L) x := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  unfold gridProfile inverseSquareProfile
  rw [abs_div, abs_of_pos hcR, div_div]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The finite profile sum costs `3*c*L`, independently of the number of
source gaps. This is the existing integer-grid estimate at `c*J`. -/
theorem scaledProfileSumLe {c : ℕ} (hc : 0 < c) {L : ℝ} (hL : 1 ≤ L)
    (S : Finset ℕ) (J : ℤ) :
    (∑ b ∈ S, gridProfile L ((J : ℝ) + (b : ℝ) / c)) ≤ 3 * (c : ℝ) * L := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have he (b : ℕ) : gridProfile L ((J : ℝ) + (b : ℝ) / c) =
      gridProfile ((c : ℝ) * L) (((c : ℤ) * J : ℤ) + (b : ℝ)) := by
    have harg : (J : ℝ) + (b : ℝ) / c = ((c : ℝ) * J + b) / c := by field_simp
    rw [harg, profileFixedDivision hc]
    congr 1
    push_cast
    rfl
  simp_rw [he]
  exact (gridProfile_nat_finset_sum_plus_le (by nlinarith : 1 ≤ (c : ℝ) * L) S
    ((c : ℤ) * J)).trans_eq (by ring)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual two-Poisson expectation of the already summed profile envelope
has the same finite-grid bound. -/
theorem scaledPoissonProfileSumLe {c : ℕ} (hc : 0 < c) {μ L : ℝ}
    (hμ : 0 ≤ μ) (hL : 1 ≤ L) (S : Finset ℕ) :
    ‖∑ b ∈ S, poissonDifferenceMean μ
      (fun j => (gridProfile L ((j : ℝ) + (b : ℝ) / c) : ℂ))‖ ≤ 3 * (c : ℝ) * L := by
  have hLp : 0 < L := by linarith
  apply norm_sum_poisson_difference_mean_le hμ S _ (fun _ => 1)
  · intro b hb j
    exact norm_profile_le_one hLp _
  · intro j
    calc
      _ ≤ ∑ b ∈ S, ‖(gridProfile L ((j : ℝ) + (b : ℝ) / c) : ℂ)‖ := norm_sum_le _ _
      _ = ∑ b ∈ S, gridProfile L ((j : ℝ) + (b : ℝ) / c) := by
        apply sum_congr rfl
        intro b hb
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gridProfile_nonneg L _)]
      _ ≤ _ := scaledProfileSumLe hc hL S j

/-- The actual unweighted arithmetic source profile at one source gap. -/
def scaledSourceProfile (c : ℕ) (X u L : ℝ) (b : ℕ) : ℂ :=
  sourcesMean u (fun n =>
    (gridProfile L ((middlePrimeDifference X u n b : ℝ) + (b : ℝ) / c) : ℂ))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The envelope is first transferred to the genuine two-Poisson model,
then summed. Only the coupling error receives a source-gap factor. -/
theorem scaledSourceProfileSumLe {c : ℕ} (hc : 0 < c) {X u L μ ε : ℝ}
    (hμ : 0 ≤ μ) (hL : 1 ≤ L)
    (hTest : ∀ b ∈ Icc 1 (H X),
      ‖scaledSourceProfile c X u L b - poissonDifferenceMean μ
        (fun j => (gridProfile L ((j : ℝ) + (b : ℝ) / c) : ℂ))‖ ≤ ε) :
    (∑ b ∈ Icc 1 (H X), (scaledSourceProfile c X u L b).re) ≤
      3 * (c : ℝ) * L + (H X : ℝ) * ε := by
  have hp := scaledPoissonProfileSumLe hc hμ hL (Icc 1 (H X))
  have hpoint (b : ℕ) (hb : b ∈ Icc 1 (H X)) :
      (scaledSourceProfile c X u L b).re ≤
        (poissonDifferenceMean μ
          (fun j => (gridProfile L ((j : ℝ) + (b : ℝ) / c) : ℂ))).re + ε := by
    have hh := (Complex.re_le_norm _).trans (hTest b hb)
    rw [Complex.sub_re] at hh
    linarith
  calc
    _ ≤ ∑ b ∈ Icc 1 (H X),
        ((poissonDifferenceMean μ
          (fun j => (gridProfile L ((j : ℝ) + (b : ℝ) / c) : ℂ))).re + ε) :=
      sum_le_sum hpoint
    _ = (∑ b ∈ Icc 1 (H X), poissonDifferenceMean μ
        (fun j => (gridProfile L ((j : ℝ) + (b : ℝ) / c) : ℂ))).re + (H X : ℝ) * ε := by
      rw [sum_add_distrib, ← Complex.re_sum]
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ _ := add_le_add ((Complex.re_le_norm _).trans hp) le_rfl

end LambertDigits.Additive
