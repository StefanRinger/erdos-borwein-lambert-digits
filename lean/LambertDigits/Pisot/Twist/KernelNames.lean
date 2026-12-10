import LambertDigits.Pisot.Twist.KernelRemainderCode
import LambertDigits.Pisot.Twist.KernelReadMatrix
import LambertDigits.Pisot.Transfer.AdditiveNames

/-! # The actual twisted model point and its cube names -/

noncomputable section
open Finset Filter LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Twist

set_option backward.isDefEq.respectTransparency false

def twistTranslation {β : ℝ} (hβ : IsPisot β) (χ : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀)
    (f : ℕ → ℤ) (c Y : ℝ) (s : Fin (frameworkModulus (activeD f Y))) (w : ℕ)
    (d : ↥(dilations (activeD f Y))) : Fin (pisotDegree β) → ℝ :=
  ∑ j ∈ activeReadWindow f c Y,
    ((activeGamma f (activeD f Y) d.val s.val j : ℝ) +
      (((twistRestCode k₀ hk f c Y).decode w).2 (activeReadIndex f c Y s d j) : ℝ)) •
      (twistReadWeight χ k₀ f Y s ((twistRestCode k₀ hk f c Y).decode w).1 d j •
        bilateralReadKernel β (powerVector (pisotDegree β) β) (pisotStableSums hβ) j)

def twistModelPoint {β : ℝ} (hβ : IsPisot β) (χ : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀)
    (f : ℕ → ℤ) (C c Y : ℝ) (s : Fin (frameworkModulus (activeD f Y))) (w z : ℕ)
    (d : ↥(dilations (activeD f Y))) : Fin (pisotDegree β) → ℝ :=
  colorAffinePoint (twistTranslation hβ χ k₀ hk f c Y s w)
    (twistPisotReadMatrix hβ χ k₀ f c Y s ((twistRestCode k₀ hk f c Y).decode w).1)
    (fun b : ↥(primeValueAlphabet C) => (b.val : ℝ)) ((activeFieldCode f C c Y).decode z) d

def twistModelName {β : ℝ} (hβ : IsPisot β) (χ : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀)
    (f : ℕ → ℤ) (C c : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℝ)
    (θ : CubeTheta (pisotDegree β) J) (s : Fin (frameworkModulus (activeD f Y))) (w z : ℕ)
    (d : ↥(dilations (activeD f Y))) : Fin (activeEll f Y) → ℕ :=
  cubeWordCode (cubeItinerary (q := pisotDegree β) (companionMatrix (minpoly ℤ β)) J hJ θ.val
    (torusQuotient (twistModelPoint hβ χ k₀ hk f C c Y s w z d)) (activeEll f Y) 0)

theorem twist_model_name_alphabet {β : ℝ} (hβ : IsPisot β) (χ : ℤ → ℤ)
    (k₀ : ℕ) (hk : 0 < k₀) (f : ℕ → ℤ) (C c : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℝ)
    (θ : CubeTheta (pisotDegree β) J) (s : Fin (frameworkModulus (activeD f Y)))
    (w z : ℕ) (d : ↥(dilations (activeD f Y))) :
    twistModelName hβ χ k₀ hk f C c J hJ Y θ s w z d ∈
      cubeFrameAlphabet (companionMatrix (minpoly ℤ β)) J hJ (activeEll f Y) θ := by
  exact (mem_cubeFrameAlphabet_iff _ _ _ _ _ _).mpr
    ⟨torusQuotient (twistModelPoint hβ χ k₀ hk f C c Y s w z d), rfl⟩

theorem twist_model_name_measurable {β : ℝ} (hβ : IsPisot β) (χ : ℤ → ℤ)
    (k₀ : ℕ) (hk : 0 < k₀) (f : ℕ → ℤ) (C c : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) (w z : ℕ)
    (d : ↥(dilations (activeD f Y))) (k : Fin (activeEll f Y)) :
    Measurable (fun θ => twistModelName hβ χ k₀ hk f C c J hJ Y θ s w z d k) := by
  simpa only [twistModelName, cubeWordCode, cubeItinerary, Nat.zero_add, cubeFrameSymbols]
    using measurable_cubeFrameSymbols (q := pisotDegree β) (companionMatrix (minpoly ℤ β)) J hJ
      (torusQuotient (twistModelPoint hβ χ k₀ hk f C c Y s w z d)) k.val

theorem twist_model_point_signed_sum {β : ℝ} (hβ : IsPisot β) (χ : ℤ → ℤ)
    (k₀ : ℕ) (hk : 0 < k₀) (f : ℕ → ℤ) (C c Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) (w z : ℕ)
    (d : ↥(dilations (activeD f Y))) :
    twistModelPoint hβ χ k₀ hk f C c Y s w z d =
      ∑ j ∈ activeReadWindow f c Y,
        ((activeGamma f (activeD f Y) d.val s.val j : ℝ) +
          (((twistRestCode k₀ hk f c Y).decode w).2 (activeReadIndex f c Y s d j) : ℝ) +
          ∑ b : ↥(primeValueAlphabet C), (b.val : ℝ) *
            (((activeFieldCode f C c Y).decode z (activeReadIndex f c Y s d j,b)) : ℝ)) •
          (twistReadWeight χ k₀ f Y s ((twistRestCode k₀ hk f c Y).decode w).1 d j •
            bilateralReadKernel β (powerVector (pisotDegree β) β) (pisotStableSums hβ) j) := by
  exact (rowWeightedReadPoint_eq_affine (activeReadWindow f c Y) (activeReadIndex f c Y s)
    (bilateralReadKernel β (powerVector (pisotDegree β) β) (pisotStableSums hβ))
    (twistReadWeight χ k₀ f Y s ((twistRestCode k₀ hk f c Y).decode w).1)
    (fun d j => (activeGamma f (activeD f Y) d.val s.val j : ℝ) +
      (((twistRestCode k₀ hk f c Y).decode w).2 (activeReadIndex f c Y s d j) : ℝ))
    (fun b : ↥(primeValueAlphabet C) => (b.val : ℝ))
    ((activeFieldCode f C c Y).decode z) d).symm

theorem eventually_twist_model_point_at_arithmetic {β : ℝ} (hβ : IsPisot β)
    {χ : ℤ → ℤ} {k₀ : ℕ} (hk : 0 < k₀) (hχ : Function.Periodic χ (k₀ : ℤ))
    {f : ℕ → ℤ} {C c : ℝ} (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (hdiv : ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin (frameworkModulus (activeD f Y)),
      ∀ n ∈ LambertDigits.Arithmetic.Model.ModelImport.probe (activeN f Y) (frameworkModulus (activeD f Y)) s,
      ∀ d : ↥(dilations (activeD f Y)),
      twistModelPoint hβ χ k₀ hk f C c Y s
        ((twistRestCode k₀ hk f c Y).code
          (sourceLiftDigit k₀ hk (frameworkModulus (activeD f Y)) n, activeRemainderRecord f c Y s n))
        ((activeFieldCode f C c Y).code (activeActualCount f C c hbound Y n)) d =
        ∑ j ∈ activeReadWindow f c Y,
          ((χ ((activeRowsValue d.val n j).toNat : ℤ) *
            LambertDigits.Averages.stronglyAdditiveCompanion f (activeRowsValue d.val n j).toNat : ℤ) : ℝ) •
              bilateralReadKernel β (powerVector (pisotDegree β) β) (pisotStableSums hβ) j := by
  filter_upwards [eventually_additive_coefficient_row hc hbound hdiv,
    eventually_active_remainder_arguments hc hdiv] with Y hcoeff hpos s n hn d
  have hns : Nat.ModEq (frameworkModulus (activeD f Y)) n s.val := (mem_filter.mp hn).2
  rw [twist_model_point_signed_sum]
  simp only [LambertDigits.Examples.Poisson.sources_code_decode_code]
  apply sum_congr rfl
  intro j hj
  have hcj := hcoeff s n hn d j (activeReadIndex f c Y s d j) (active_read_index_value s d hj)
  have hr := congrArg (fun z : ℤ => (z : ℝ)) hcj
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hr
  have hrow : 0 < activeRowsValue d.val n j := by
    have hz := (hpos s (activeReadIndex f c Y s d j).val
      (activeReadIndex f c Y s d j).property n hn).1
    rw [active_read_index_value s d hj,
      active_rows_offset_source_identity (dilatation_pos d.property)
        (dilatation_le d.property) hns j] at hz
    have hd0 : (0 : ℤ) < d.val := by exact_mod_cast dilatation_pos d.property
    exact pos_of_mul_pos_right hz hd0.le
  rw [active_read_index_value s d hj] at hr
  rw [active_remainder_record_row s d n hj, ← hr,
    twist_read_weight_at_source hk hχ f Y s hns d j,
    Int.toNat_of_nonneg hrow.le, Int.cast_mul, smul_smul, mul_comm]

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.twist_model_name_alphabet
#print axioms LambertDigits.Pisot.Twist.twist_model_name_measurable
#print axioms LambertDigits.Pisot.Twist.eventually_twist_model_point_at_arithmetic
