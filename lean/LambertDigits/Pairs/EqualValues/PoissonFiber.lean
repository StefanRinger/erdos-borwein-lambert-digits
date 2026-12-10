import LambertDigits.Arithmetic.Model.PoissonAtom
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local weighted Poisson fibers

The EPS proof uses an actual local maximal-atom theorem in one coordinate
and sums the other coordinate after exponential weighting.
The coefficients in this module are unnormalized Poisson coefficients.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

/-- An unnormalized coefficient of the exponential series. -/
def poissonCoefficient (Q : ℝ) (j : ℕ) : ℝ := Q ^ j / (j.factorial : ℝ)

theorem poissonCoefficient_nonneg {Q : ℝ} (hQ : 0 ≤ Q) (j : ℕ) :
    0 ≤ poissonCoefficient Q j := by
  unfold poissonCoefficient
  positivity

theorem poissonCoefficient_hasSum (Q : ℝ) :
    HasSum (poissonCoefficient Q) (Real.exp Q) := by
  unfold poissonCoefficient
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp Q

theorem sum_poissonCoefficient_le_exp {Q : ℝ} (hQ : 0 ≤ Q) (I : Finset ℕ) :
    ∑ j ∈ I, poissonCoefficient Q j ≤ Real.exp Q := by
  exact sum_le_hasSum I (fun j _ => poissonCoefficient_nonneg hQ j)
    (poissonCoefficient_hasSum Q)

theorem poissonCoefficient_mul_exp (Q θ : ℝ) (j : ℕ) :
    poissonCoefficient Q j * Real.exp (θ * (j : ℝ)) =
      poissonCoefficient (Q * Real.exp θ) j := by
  unfold poissonCoefficient
  rw [mul_comm θ (j : ℝ), Real.exp_nat_mul, mul_pow]
  ring

theorem sum_tilted_poissonCoefficient_le_exp {Q : ℝ} (hQ : 0 ≤ Q)
    (θ : ℝ) (I : Finset ℕ) :
    ∑ j ∈ I, poissonCoefficient Q j * Real.exp (θ * (j : ℝ)) ≤
      Real.exp (Q * Real.exp θ) := by
  simp_rw [poissonCoefficient_mul_exp]
  exact sum_poissonCoefficient_le_exp (by positivity) I

/-- Elementary local fiber decomposition for weights already bounded
exponentially. The local row length `L` remains explicit. -/
theorem finite_weighted_fiber_le
    (I : Finset ℕ) (J : ℕ → Finset ℕ) (α β : ℕ → ℝ)
    (θ H L M : ℝ) (hθ : 0 ≤ θ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hα : ∀ j ∈ I, 0 ≤ α j)
    (hβ : ∀ j ∈ I, ∀ l ∈ J j, β l ≤ M * Real.exp (-θ * (l : ℝ)))
    (hcard : ∀ j ∈ I, ((J j).card : ℝ) ≤ L)
    (hgap : ∀ j ∈ I, ∀ l ∈ J j, H ≤ (l : ℝ) - (j : ℝ)) :
    (∑ j ∈ I, ∑ l ∈ J j, α j * β l) ≤
      M * Real.exp (-θ * H) * L *
        (∑ j ∈ I, α j * Real.exp (-θ * (j : ℝ))) := by
  calc
    (∑ j ∈ I, ∑ l ∈ J j, α j * β l) ≤
        ∑ j ∈ I, ∑ _l ∈ J j,
          M * Real.exp (-θ * H) * (α j * Real.exp (-θ * (j : ℝ))) := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro l hl
      have he : Real.exp (-θ * (l : ℝ)) ≤
          Real.exp (-θ * H) * Real.exp (-θ * (j : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left (hgap j hj l hl) hθ]
      calc
        α j * β l ≤ α j * (M * Real.exp (-θ * (l : ℝ))) :=
          mul_le_mul_of_nonneg_left (hβ j hj l hl) (hα j hj)
        _ ≤ α j * (M * (Real.exp (-θ * H) * Real.exp (-θ * (j : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hM) (hα j hj)
        _ = _ := by ring
    _ ≤ ∑ j ∈ I,
        M * Real.exp (-θ * H) * L * (α j * Real.exp (-θ * (j : ℝ))) := by
      apply sum_le_sum
      intro j hj
      rw [sum_const, nsmul_eq_mul]
      have hαj := hα j hj
      have hn : 0 ≤ M * Real.exp (-θ * H) *
          (α j * Real.exp (-θ * (j : ℝ))) := by positivity
      have hh := mul_le_mul_of_nonneg_right (hcard j hj) hn
      convert hh using 1 <;> ring
    _ = _ := by rw [mul_sum]

/-- Reversing the exponential weighting of a coefficient. -/
theorem poissonCoefficient_eq_tilt (Q θ : ℝ) (j : ℕ) :
    poissonCoefficient Q j =
      poissonCoefficient (Q * Real.exp θ) j * Real.exp (-θ * (j : ℝ)) := by
  rw [← poissonCoefficient_mul_exp, mul_assoc, ← Real.exp_add]
  have he : θ * (j : ℝ) + -θ * (j : ℝ) = 0 := by ring
  rw [he, Real.exp_zero, mul_one]

/-- The local fiber sum needs only a uniform majorant `M` for the
exponentially shifted coefficients. The atom theorem is later
instantiated with the existing Poisson maximal-atom theorem. -/
theorem finite_poisson_fiber_of_max
    (I : Finset ℕ) (J : ℕ → Finset ℕ) (α β : ℕ → ℝ)
    (Q θ H L A D M : ℝ) (hQ : 0 ≤ Q) (hθ : 0 ≤ θ)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hα0 : ∀ j ∈ I, 0 ≤ α j)
    (hα : ∀ j ∈ I, α j ≤ A * poissonCoefficient Q j)
    (hβ : ∀ j ∈ I, ∀ l ∈ J j, β l ≤ D * poissonCoefficient Q l)
    (hmax : ∀ l : ℕ, poissonCoefficient (Q * Real.exp θ) l ≤ M)
    (hcard : ∀ j ∈ I, ((J j).card : ℝ) ≤ L)
    (hgap : ∀ j ∈ I, ∀ l ∈ J j, H ≤ (l : ℝ) - (j : ℝ)) :
    (∑ j ∈ I, ∑ l ∈ J j, α j * β l) ≤
      A * D * L * M * Real.exp (-θ * H + Q * Real.exp (-θ)) := by
  have hβexp : ∀ j ∈ I, ∀ l ∈ J j,
      β l ≤ (D * M) * Real.exp (-θ * (l : ℝ)) := by
    intro j hj l hl
    calc
      β l ≤ D * poissonCoefficient Q l := hβ j hj l hl
      _ = D * (poissonCoefficient (Q * Real.exp θ) l *
          Real.exp (-θ * (l : ℝ))) := by rw [poissonCoefficient_eq_tilt Q θ l]
      _ ≤ D * (M * Real.exp (-θ * (l : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hmax l) (Real.exp_pos _).le) hD
      _ = _ := by ring
  have hsum : (∑ j ∈ I, α j * Real.exp (-θ * (j : ℝ))) ≤
      A * Real.exp (Q * Real.exp (-θ)) := by
    calc
      _ ≤ ∑ j ∈ I, A * (poissonCoefficient Q j *
          Real.exp (-θ * (j : ℝ))) := by
        apply sum_le_sum
        intro j hj
        convert mul_le_mul_of_nonneg_right (hα j hj) (Real.exp_pos _).le using 1 <;> ring
      _ = A * ∑ j ∈ I, poissonCoefficient Q j *
          Real.exp (-θ * (j : ℝ)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_tilted_poissonCoefficient_le_exp hQ (-θ) I) hA
  have hbase := finite_weighted_fiber_le I J α β θ H L (D * M)
    hθ hL (mul_nonneg hD hM) hα0 hβexp hcard hgap
  calc
    _ ≤ (D * M) * Real.exp (-θ * H) * L *
        (∑ j ∈ I, α j * Real.exp (-θ * (j : ℝ))) := hbase
    _ ≤ (D * M) * Real.exp (-θ * H) * L *
        (A * Real.exp (Q * Real.exp (-θ))) := by
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

/-- The number of natural-number points in a real interval of radius `T`.
The center may be negative; no floor error is omitted. -/
theorem card_nat_real_window_le (S : Finset ℕ) (a T : ℝ) (hT : 0 ≤ T)
    (hS : ∀ n ∈ S, |(n : ℝ) - a| ≤ T) :
    (S.card : ℝ) ≤ 2 * T + 1 := by
  by_cases hempty : S.Nonempty
  · let lo := S.min' hempty
    let hi := S.max' hempty
    have hlo : lo ∈ S := min'_mem S hempty
    have hhi : hi ∈ S := max'_mem S hempty
    have hlohi : lo ≤ hi := min'_le_max' S hempty
    have hsub : S ⊆ Icc lo hi := by
      intro n hn
      exact mem_Icc.mpr ⟨min'_le S n hn, le_max' S n hn⟩
    have hc : S.card ≤ hi + 1 - lo := by
      simpa only [Nat.card_Icc] using card_le_card hsub
    have hcR : (S.card : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub (by omega : lo ≤ hi + 1), Nat.cast_add, Nat.cast_one] at hcR
    have hmin := (abs_le.mp (hS lo hlo)).1
    have hmax := (abs_le.mp (hS hi hhi)).2
    linarith
  · have hnil : S = ∅ := not_nonempty_iff_eq_empty.mp hempty
    simp only [hnil, card_empty, Nat.cast_zero]
    linarith

/-- The concrete window condition for the difference, including
its local cardinality factor `2T+1`. -/
theorem finite_poisson_window_of_max
    (I : Finset ℕ) (J : ℕ → Finset ℕ) (α β : ℕ → ℝ)
    (Q θ h T A D M : ℝ) (hQ : 0 ≤ Q) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hα0 : ∀ j ∈ I, 0 ≤ α j)
    (hα : ∀ j ∈ I, α j ≤ A * poissonCoefficient Q j)
    (hβ : ∀ j ∈ I, ∀ l ∈ J j, β l ≤ D * poissonCoefficient Q l)
    (hmax : ∀ l : ℕ, poissonCoefficient (Q * Real.exp θ) l ≤ M)
    (hwindow : ∀ j ∈ I, ∀ l ∈ J j, |((l : ℝ) - (j : ℝ)) - h| ≤ T) :
    (∑ j ∈ I, ∑ l ∈ J j, α j * β l) ≤
      A * D * (2 * T + 1) * M *
        Real.exp (-θ * (h - T) + Q * Real.exp (-θ)) := by
  apply finite_poisson_fiber_of_max I J α β Q θ (h - T) (2 * T + 1) A D M
    hQ hθ (by positivity) hA hD hM hα0 hα hβ hmax
  · intro j hj
    apply card_nat_real_window_le (J j) ((j : ℝ) + h) T hT
    intro l hl
    have heq : (l : ℝ) - ((j : ℝ) + h) = ((l : ℝ) - (j : ℝ)) - h := by ring
    rw [heq]
    exact hwindow j hj l hl
  · intro j hj l hl
    have hlow := (abs_le.mp (hwindow j hj l hl)).1
    linarith

/-- A quadratic upper bound for the symmetric exponential sum. -/
theorem exp_add_exp_neg_le_two_add_two_sq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.exp θ + Real.exp (-θ) ≤ 2 + 2 * θ ^ 2 := by
  have hp := Real.abs_exp_sub_one_sub_id_le
    (show |θ| ≤ 1 by simpa only [abs_of_nonneg hθ0] using hθ1)
  have hn := Real.abs_exp_sub_one_sub_id_le
    (show |-θ| ≤ 1 by simpa only [abs_neg, abs_of_nonneg hθ0] using hθ1)
  have hp' := (abs_le.mp hp).2
  have hn' := (abs_le.mp hn).2
  nlinarith

/-- An explicit choice of tilt. This is the scalar Gaussian suppression
from Section of the written proof.
-/
theorem eps_tilt_exponent_le
    {Q h T : ℝ} (hQ : 0 < Q) (hh0 : 0 ≤ h) (hh : h ≤ 100 * Q) (hT : 0 ≤ T) :
    let θ := h / (14400 * Q)
    Q * Real.exp θ + Q * Real.exp (-θ) - θ * (h - T) ≤
      2 * Q - h ^ 2 / (20000 * Q) + T / 144 := by
  dsimp only
  let θ : ℝ := h / (14400 * Q)
  change Q * Real.exp θ + Q * Real.exp (-θ) - θ * (h - T) ≤
    2 * Q - h ^ 2 / (20000 * Q) + T / 144
  have hden : 0 < 14400 * Q := by positivity
  have hθ0 : 0 ≤ θ := div_nonneg hh0 hden.le
  have hθ144 : θ ≤ 1 / 144 := by
    apply (div_le_iff₀ hden).2
    nlinarith
  have hθ1 : θ ≤ 1 := by linarith
  have he := mul_le_mul_of_nonneg_left
    (exp_add_exp_neg_le_two_add_two_sq hθ0 hθ1) hQ.le
  have hθT : θ * T ≤ T / 144 := by
    have ht := mul_le_mul_of_nonneg_right hθ144 hT
    nlinarith
  have hid : 2 * Q * θ ^ 2 - θ * h + h ^ 2 / (20000 * Q) =
      -(403 * h ^ 2 / (20736000 * Q)) := by
    dsimp only [θ]
    field_simp [hQ.ne']
    ring
  have hd : 2 * Q * θ ^ 2 - θ * h + h ^ 2 / (20000 * Q) ≤ 0 := by
    rw [hid]
    exact neg_nonpos.mpr (div_nonneg (by positivity) (by positivity))
  nlinarith

/-- Exact connection to the normalized Poisson masses already formalized. -/
theorem poissonCoefficient_eq_exp_mul_mass (Q : ℝ) (j : ℕ) :
    poissonCoefficient Q j =
      Real.exp Q * LambertDigits.Arithmetic.Model.PaperParameter.poissonMass Q j := by
  unfold poissonCoefficient LambertDigits.Arithmetic.Model.PaperParameter.poissonMass
  calc
    Q ^ j / (j.factorial : ℝ) =
        (Real.exp Q * Real.exp (-Q)) * Q ^ j / (j.factorial : ℝ) := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = _ := by ring

/-- A local coefficient bound from the existing maximal-atom theorem,
with no additional analytic input. -/
theorem poissonCoefficient_le_two_exp_div_sqrt {Q : ℝ} (hQ : 2 ≤ Q) (j : ℕ) :
    poissonCoefficient Q j ≤ 2 * Real.exp Q / Real.sqrt Q := by
  rw [poissonCoefficient_eq_exp_mul_mass]
  have hh := mul_le_mul_of_nonneg_left
    (LambertDigits.Arithmetic.Model.poisson_mass_le_two_div_sqrt hQ j) (Real.exp_pos Q).le
  calc
    _ ≤ Real.exp Q * (2 / Real.sqrt Q) := hh
    _ = _ := by ring

/-- The positive tilt does not worsen the square-root denominator. -/
theorem tilted_poissonCoefficient_le {Q θ : ℝ} (hQ : 2 ≤ Q) (hθ : 0 ≤ θ)
    (j : ℕ) :
    poissonCoefficient (Q * Real.exp θ) j ≤
      2 * Real.exp (Q * Real.exp θ) / Real.sqrt Q := by
  have hQ0 : 0 < Q := by linarith
  have hQt : Q ≤ Q * Real.exp θ := by
    have hh := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hθ) hQ0.le
    simpa only [mul_one] using hh
  have hQt0 : 0 < Q * Real.exp θ := mul_pos hQ0 (Real.exp_pos _)
  apply (poissonCoefficient_le_two_exp_div_sqrt (hQ.trans hQt) j).trans
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hQt0) (Real.sqrt_pos.mpr hQ0)).mpr
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQt) (by positivity)

/-- A concrete finite-window theorem: the maximal-atom parameter
is fully supplied by the established Poisson theorem. -/
theorem finite_poisson_window_tilt
    (I : Finset ℕ) (J : ℕ → Finset ℕ) (α β : ℕ → ℝ)
    (Q θ h T A D : ℝ) (hQ : 2 ≤ Q) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hα0 : ∀ j ∈ I, 0 ≤ α j)
    (hα : ∀ j ∈ I, α j ≤ A * poissonCoefficient Q j)
    (hβ : ∀ j ∈ I, ∀ l ∈ J j, β l ≤ D * poissonCoefficient Q l)
    (hwindow : ∀ j ∈ I, ∀ l ∈ J j, |((l : ℝ) - (j : ℝ)) - h| ≤ T) :
    (∑ j ∈ I, ∑ l ∈ J j, α j * β l) ≤
      (2 * A * D * (2 * T + 1) / Real.sqrt Q) *
        Real.exp (Q * Real.exp θ + Q * Real.exp (-θ) - θ * (h - T)) := by
  have hmax : ∀ l : ℕ, poissonCoefficient (Q * Real.exp θ) l ≤
      2 * Real.exp (Q * Real.exp θ) / Real.sqrt Q :=
    tilted_poissonCoefficient_le hQ hθ
  have hh := finite_poisson_window_of_max I J α β Q θ h T A D
    (2 * Real.exp (Q * Real.exp θ) / Real.sqrt Q)
    (by linarith) hθ hT hA hD (by positivity) hα0 hα hβ hmax hwindow
  have hexp : Real.exp (Q * Real.exp θ) *
      Real.exp (-θ * (h - T) + Q * Real.exp (-θ)) =
      Real.exp (Q * Real.exp θ + Q * Real.exp (-θ) - θ * (h - T)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ A * D * (2 * T + 1) *
        (2 * Real.exp (Q * Real.exp θ) / Real.sqrt Q) *
          Real.exp (-θ * (h - T) + Q * Real.exp (-θ)) := hh
    _ = (2 * A * D * (2 * T + 1) / Real.sqrt Q) *
        (Real.exp (Q * Real.exp θ) *
          Real.exp (-θ * (h - T) + Q * Real.exp (-θ))) := by ring
    _ = _ := by rw [hexp]

/-- Local Gaussian suppression for arbitrary finite weights bounded
by factorial coefficients. This is Section of the written proof
with `Q ≥ 2`; all auxiliary analytic inputs are discharged.
-/
theorem finite_poisson_window_gaussian
    (I : Finset ℕ) (J : ℕ → Finset ℕ) (α β : ℕ → ℝ)
    (Q h T A D : ℝ) (hQ : 2 ≤ Q) (hh0 : 0 ≤ h) (hh : h ≤ 100 * Q)
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hα0 : ∀ j ∈ I, 0 ≤ α j)
    (hα : ∀ j ∈ I, α j ≤ A * poissonCoefficient Q j)
    (hβ : ∀ j ∈ I, ∀ l ∈ J j, β l ≤ D * poissonCoefficient Q l)
    (hwindow : ∀ j ∈ I, ∀ l ∈ J j, |((l : ℝ) - (j : ℝ)) - h| ≤ T) :
    (∑ j ∈ I, ∑ l ∈ J j, α j * β l) ≤
      (2 * A * D * (2 * T + 1) / Real.sqrt Q) *
        Real.exp (2 * Q - h ^ 2 / (20000 * Q) + T / 144) := by
  have hQ0 : 0 < Q := by linarith
  let θ := h / (14400 * Q)
  have hθ : 0 ≤ θ := div_nonneg hh0 (by positivity)
  have hbase := finite_poisson_window_tilt I J α β Q θ h T A D
    hQ hθ hT hA hD hα0 hα hβ hwindow
  have hexp := Real.exp_le_exp.mpr (eps_tilt_exponent_le hQ0 hh0 hh hT)
  exact hbase.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

#print axioms finite_poisson_window_tilt
#print axioms finite_poisson_window_gaussian
#check finite_poisson_window_tilt
#check finite_poisson_window_gaussian

end LambertDigits.Pairs.EqualValues
