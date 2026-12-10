import LambertDigits.Pisot.Transfer.ActiveTorusTruncation

/-!
# The common bilateral cut for the periodic twist

All scale parameters and the arithmetic source remain those of the original
prime values f. Only the coefficients read by the common cut are multiplied
by χ. The existing general M1 identity applies to these literal coefficients.
-/

noncomputable section

open Finset Filter MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Twist

theorem twistStronglyAdditive_linear_bound
    (χ : ℤ → ℤ) {f : ℕ → ℤ} {K C : ℝ}
    (hK : 0 ≤ K) (hχbound : ∀ z : ℤ, |(χ z : ℝ)| ≤ K)
    (hC : 0 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (n : ℕ) (hn : 1 ≤ n) :
    |((χ (n : ℤ) * LambertDigits.Averages.stronglyAdditiveCompanion f n : ℤ) : ℝ)| ≤
      (K * C) * n := by
  rw [Int.cast_mul, abs_mul]
  calc
    _ ≤ K * (C * n) := mul_le_mul (hχbound n)
      (stronglyAdditiveCompanion_linear_bound hC hbound n hn) (abs_nonneg _) hK
    _ = _ := by ring

def twistTruncatedReal {β : ℝ} (hβ : IsPisot β)
    (χ : ℤ → ℤ) (f : ℕ → ℤ) (c Y : ℝ) (n d k : ℕ) :
    Fin (pisotDegree β) → ℝ :=
  (pisotRealEquiv hβ ^ k) (bilateralTruncatedPoint β
    (fun n => χ (n : ℤ) * LambertDigits.Averages.stronglyAdditiveCompanion f n)
    (powerVector (pisotDegree β) β) (pisotStableSums hβ)
    (LambertDigits.Arithmetic.Model.coverIndex d n) (activeEll f Y + activeH f c Y) (activeH f c Y))

def twistTruncationDelta {β : ℝ} (hβ : IsPisot β)
    (χ : ℤ → ℤ) (f : ℕ → ℤ) (c Y : ℝ) (n d k : ℕ) :
    Fin (pisotDegree β) → ℝ :=
  (pisotRealEquiv hβ ^ k) (bilateralTruncationError β
    (fun n => χ (n : ℤ) * LambertDigits.Averages.stronglyAdditiveCompanion f n)
    (powerVector (pisotDegree β) β) (pisotStableSums hβ)
    (LambertDigits.Arithmetic.Model.coverIndex d n) (activeEll f Y + activeH f c Y) (activeH f c Y))

def twistTruncatedCubeArray {β : ℝ} (hβ : IsPisot β)
    (χ : ℤ → ℤ) (f : ℕ → ℤ) (c : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℝ)
    (θ : CubeTheta (pisotDegree β) J) (n : ℕ)
    (dk : ActiveCubeIndex f Y) : Fin (pisotDegree β) → Fin J :=
  cubeLabel J hJ θ.val
    (torusQuotient (twistTruncatedReal hβ χ f c Y n dk.1.val dk.2.val))

def twistTrueCubeArray {β : ℝ} (hβ : IsPisot β)
    (χ : ℤ → ℤ) (f : ℕ → ℤ) (J : ℕ) (hJ : 0 < J) (Y : ℝ)
    (θ : CubeTheta (pisotDegree β) J) (n : ℕ)
    (dk : ActiveCubeIndex f Y) : Fin (pisotDegree β) → Fin J :=
  cubeLabel J hJ θ.val
    ((integerTorusEndomorphism (companionMatrix (minpoly ℤ β)))^[dk.2.val]
      (torusPowerOrbit β (betaSeries β
        (fun n => χ (n : ℤ) * LambertDigits.Averages.stronglyAdditiveCompanion f n))
        (pisotDegree β) (LambertDigits.Arithmetic.Model.coverIndex dk.1.val n)))

/-- M1 uses the same common cut at all times and both bilateral tails. -/
theorem twistTrueCubeArray_eq {β K C : ℝ} (hβ : IsPisot β)
    (χ : ℤ → ℤ) (f : ℕ → ℤ)
    (hK : 0 ≤ K) (hχbound : ∀ z : ℤ, |(χ z : ℝ)| ≤ K)
    (hC : 0 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (c : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℝ)
    (θ : CubeTheta (pisotDegree β) J) (n : ℕ) (dk : ActiveCubeIndex f Y) :
    twistTrueCubeArray hβ χ f J hJ Y θ n dk =
      cubeLabel J hJ θ.val (torusQuotient
        (twistTruncatedReal hβ χ f c Y n dk.1.val dk.2.val +
          twistTruncationDelta hβ χ f c Y n dk.1.val dk.2.val)) := by
  let u : ℕ → ℤ := fun n => χ (n : ℤ) * LambertDigits.Averages.stronglyAdditiveCompanion f n
  have hlinear : ∀ m : ℕ, 1 ≤ m → |(u m : ℝ)| ≤ (K * C) * m :=
    twistStronglyAdditive_linear_bound χ hK hχbound hC hbound
  have hs : HasSum (fun m : ℕ => (u (m + 1) : ℝ) / β ^ (m + 1)) (betaSeries β u) :=
    hasSum_betaSeries_of_linear_bound (β := β) (u := u) (C := K * C) hβ.1 hlinear
  apply congrArg (cubeLabel J hJ θ.val)
  exact pisot_commonTruncation_M1 hβ u hs _ _ _ _

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.twistTrueCubeArray_eq
