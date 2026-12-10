import LambertDigits.Pisot.Transfer.AdditiveCoefficients
import LambertDigits.Pisot.Transfer.ActiveRemainderRows
import LambertDigits.Pisot.Geometry.CubeAlphabet

/-!
# The actual additive model point and its cube names

Every model name is the itinerary of one common bilateral real point.
The source residue fixes the small primes, and W supplies precisely the
omitted-prime coefficients at the signed read positions.
-/

noncomputable section
open Finset Filter LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

def activeTranslation {β : ℝ} (hβ : IsPisot β) (f : ℕ → ℤ) (c Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) (w : ℕ)
    (d : ↥(dilations (activeD f Y))) : Fin (pisotDegree β) → ℝ :=
  ∑ j ∈ activeReadWindow f c Y,
    ((activeGamma f (activeD f Y) d.val s.val j : ℝ) +
      ((activeRemainderCode f c Y).decode w (activeReadIndex f c Y s d j) : ℝ)) •
      bilateralReadKernel β (powerVector (pisotDegree β) β) (pisotStableSums hβ) j

def activeModelPoint {β : ℝ} (hβ : IsPisot β) (f : ℕ → ℤ) (C c Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) (w z : ℕ)
    (d : ↥(dilations (activeD f Y))) : Fin (pisotDegree β) → ℝ :=
  colorAffinePoint (activeTranslation hβ f c Y s w) (activePisotReadMatrix hβ f c Y s)
    (fun b : ↥(primeValueAlphabet C) => (b.val : ℝ)) ((activeFieldCode f C c Y).decode z) d

def activeModelName {β : ℝ} (hβ : IsPisot β) (f : ℕ → ℤ) (C c : ℝ)
    (J : ℕ) (hJ : 0 < J) (Y : ℝ) (θ : CubeTheta (pisotDegree β) J)
    (s : Fin (frameworkModulus (activeD f Y))) (w z : ℕ)
    (d : ↥(dilations (activeD f Y))) : Fin (activeEll f Y) → ℕ :=
  cubeWordCode (cubeItinerary (q := pisotDegree β) (companionMatrix (minpoly ℤ β)) J hJ θ.val
    (torusQuotient (activeModelPoint hβ f C c Y s w z d)) (activeEll f Y) 0)

theorem active_model_name_alphabet {β : ℝ} (hβ : IsPisot β)
    (f : ℕ → ℤ) (C c : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℝ)
    (θ : CubeTheta (pisotDegree β) J) (s : Fin (frameworkModulus (activeD f Y)))
    (w z : ℕ) (d : ↥(dilations (activeD f Y))) :
    activeModelName hβ f C c J hJ Y θ s w z d ∈
      cubeFrameAlphabet (companionMatrix (minpoly ℤ β)) J hJ (activeEll f Y) θ := by
  exact (mem_cubeFrameAlphabet_iff _ _ _ _ _ _).mpr
    ⟨torusQuotient (activeModelPoint hβ f C c Y s w z d), rfl⟩

theorem active_model_name_measurable {β : ℝ} (hβ : IsPisot β)
    (f : ℕ → ℤ) (C c : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) (w z : ℕ)
    (d : ↥(dilations (activeD f Y))) (k : Fin (activeEll f Y)) :
    Measurable (fun θ => activeModelName hβ f C c J hJ Y θ s w z d k) := by
  simpa only [activeModelName, cubeWordCode, cubeItinerary, Nat.zero_add, cubeFrameSymbols]
    using measurable_cubeFrameSymbols (q := pisotDegree β) (companionMatrix (minpoly ℤ β)) J hJ
      (torusQuotient (activeModelPoint hβ f C c Y s w z d)) k.val

theorem active_model_point_signed_sum {β : ℝ} (hβ : IsPisot β)
    (f : ℕ → ℤ) (C c Y : ℝ) (s : Fin (frameworkModulus (activeD f Y))) (w z : ℕ)
    (d : ↥(dilations (activeD f Y))) :
    activeModelPoint hβ f C c Y s w z d =
      ∑ j ∈ activeReadWindow f c Y,
        ((activeGamma f (activeD f Y) d.val s.val j : ℝ) +
          ((activeRemainderCode f c Y).decode w (activeReadIndex f c Y s d j) : ℝ) +
          ∑ b : ↥(primeValueAlphabet C), (b.val : ℝ) *
            (((activeFieldCode f C c Y).decode z (activeReadIndex f c Y s d j,b)) : ℝ)) •
        bilateralReadKernel β (powerVector (pisotDegree β) β) (pisotStableSums hβ) j := by
  exact (color_read_point_eq_affine (activeReadWindow f c Y) (activeReadIndex f c Y s)
    (bilateralReadKernel β (powerVector (pisotDegree β) β) (pisotStableSums hβ))
    (fun d j => (activeGamma f (activeD f Y) d.val s.val j : ℝ) +
      ((activeRemainderCode f c Y).decode w (activeReadIndex f c Y s d j) : ℝ))
    (fun b : ↥(primeValueAlphabet C) => (b.val : ℝ))
    ((activeFieldCode f C c Y).decode z) d).symm

theorem eventually_active_model_point_at_arithmetic {β : ℝ} (hβ : IsPisot β)
    {f : ℕ → ℤ} {C c : ℝ} (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin (frameworkModulus (activeD f Y)),
      ∀ n ∈ LambertDigits.Arithmetic.Model.ModelImport.probe (activeN f Y) (frameworkModulus (activeD f Y)) s,
      ∀ d : ↥(dilations (activeD f Y)),
      activeModelPoint hβ f C c Y s
        ((activeRemainderCode f c Y).code (activeRemainderRecord f c Y s n))
        ((activeFieldCode f C c Y).code (activeActualCount f C c hbound Y n)) d =
        ∑ j ∈ activeReadWindow f c Y,
          (LambertDigits.Averages.stronglyAdditiveCompanion f (activeRowsValue d.val n j).toNat : ℝ) •
            bilateralReadKernel β (powerVector (pisotDegree β) β) (pisotStableSums hβ) j := by
  filter_upwards [eventually_additive_coefficient_row hc hbound hdiv] with Y hcoeff s n hn d
  rw [active_model_point_signed_sum]
  simp only [LambertDigits.Examples.Poisson.sources_code_decode_code]
  apply sum_congr rfl
  intro j hj
  have hcj := hcoeff s n hn d j (activeReadIndex f c Y s d j) (active_read_index_value s d hj)
  have hr := congrArg (fun z : ℤ => (z : ℝ)) hcj
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hr
  congr 1
  rw [active_remainder_record_row s d n hj]
  rw [active_read_index_value s d hj] at hr
  exact hr.symm

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.active_model_name_alphabet
#print axioms LambertDigits.Pisot.Transfer.active_model_name_measurable
#print axioms LambertDigits.Pisot.Transfer.eventually_active_model_point_at_arithmetic
