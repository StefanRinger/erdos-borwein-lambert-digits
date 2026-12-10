import LambertDigits.Profiles.Adaptive.SharpnessAffineTails

/-! # The finite good-event Weyl comparison for the sharpness construction -/

noncomputable section
open Real Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages LambertDigits.Digits.Laws

/-- Paper: rem:profile-window-sharpness (Remark F.34). Genuine affine
coefficient agreement through `r`, and the stage bound through `K`, control the
actual orbit mean with only the two actual far tails remaining.
-/
theorem sharpnessAffineOrbitMeanBound (S : Sample ℕ) (E : ℕ → Prop)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ψ p : ℕ → ℤ}
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hψ : ∀ h, |(ψ h : ℝ)| ≤ C * (2 : ℝ)^h)
    (hp : ∀ h, |(p h : ℝ)| ≤ D * (2 : ℝ)^h)
    {B : ℕ} (hB : 2 ≤ B) (a z : ℤ) {r K : ℕ} (hrK : r ≤ K)
    (hfirst : ∀ n ∈ S.s, E n → ∀ j, 1 ≤ j → j ≤ r →
      ψ (f (n+j)) = z + a * p (f (n+j)))
    (hbound : ∀ n ∈ S.s, E n → ∀ j, 1 ≤ j → j ≤ K →
      |(affineErrorCoefficients ψ p a z (f (n+j)) : ℝ)| ≤ |(a : ℝ)|) :
    S.mean (fun n => if E n then
      |profileOrbit B f ψ n - (z : ℝ)/((B : ℝ)-1) - (a : ℝ)*profileOrbit B f p n|
      else 0) ≤ |(a : ℝ)|/(B : ℝ)^r +
      S.mean (fun n => |Window.profileTail B f ψ n K|) +
      |(a : ℝ)| * S.mean (fun n => |Window.profileTail B f p n K|) +
      |(z : ℝ)|/(B : ℝ)^K := by
  let e := affineErrorCoefficients ψ p a z
  have heg := affineErrorGrowth hC hD hψ hp a z
  have he0 : 0 ≤ C + |(z : ℝ)| + |(a : ℝ)| * D := by positivity
  have hnear := tailMeanSplit S E (fun n j => (e (f (n+j)) : ℝ)) hB hrK
    (abs_nonneg (a : ℝ))
    (fun n _ => by
      simpa only [Nat.add_assoc] using Window.profileTailSeriesSummable hf he0 heg hB n)
    (fun j hj hjK => by
      calc
        _ ≤ S.mean (fun _n => |(a : ℝ)|) := by
          apply S.mean_mono
          intro n hn
          by_cases hE : E n
          · simp only [hE, ite_true]
            exact hbound n hn hE j (by omega) hjK
          · simp only [hE, ite_false]
            exact abs_nonneg _
        _ = _ := S.mean_const _)
  have hrEq (n : ℕ) :
      (∑' j : ℕ, (e (f (n+(r+1+j))) : ℝ)/(B : ℝ)^(r+1+j)) =
        Window.profileTail B f e n r :=
    (Window.profileTailEqualsSeries hf he0 heg hB n r).symm
  have hKEq (n : ℕ) :
      (∑' j : ℕ, (e (f (n+(K+1+j))) : ℝ)/(B : ℝ)^(K+1+j)) =
        Window.profileTail B f e n K :=
    (Window.profileTailEqualsSeries hf he0 heg hB n K).symm
  simp only [hrEq, hKEq] at hnear
  have horbit (n : ℕ) (hn : n ∈ S.s) (hE : E n) :
      profileOrbit B f e n = Window.profileTail B f e n r := by
    have ht := profileOrbitSplitOfGrowth hf he0 heg hB n r
    have hz : profileTruncation B f e n r = 0 := by
      unfold profileTruncation
      apply Finset.sum_eq_zero
      intro j hj
      have hjr := Finset.mem_range.mp hj
      have hc := hfirst n hn hE (j+1) (by omega) (by omega)
      have he : e (f (n+j+1)) = 0 := by
        dsimp [e, affineErrorCoefficients]
        rw [show n+j+1=n+(j+1) by omega, hc]
        ring
      rw [he]
      simp
    rw [hz, zero_add] at ht
    exact ht.symm
  have hmean : S.mean (fun n => if E n then
      |profileOrbit B f ψ n - (z : ℝ)/((B : ℝ)-1) - (a : ℝ)*profileOrbit B f p n|
      else 0) = S.mean (fun n => if E n then |Window.profileTail B f e n r| else 0) := by
    apply S.mean_congr
    intro n hn
    by_cases hE : E n
    · simp only [hE, ite_true]
      rw [← affineErrorOrbit hf hC hD hψ hp hB a z n]
      exact congrArg abs (horbit n hn hE)
    · simp only [hE, ite_false]
  have hfar : S.mean (fun n => |Window.profileTail B f e n K|) ≤
      S.mean (fun n => |Window.profileTail B f ψ n K|) +
        |(a : ℝ)| * S.mean (fun n => |Window.profileTail B f p n K|) +
        |(z : ℝ)|/(B : ℝ)^K := by
    calc
      _ ≤ S.mean (fun n => |Window.profileTail B f ψ n K| +
          |(a : ℝ)| * |Window.profileTail B f p n K| + |(z : ℝ)|/(B : ℝ)^K) :=
        S.mean_mono (fun n _ => affineErrorTailBound hf hC hD hψ hp hB a z n K)
      _ = _ := by rw [S.mean_add, S.mean_add, S.mean_const_mul, S.mean_const]
  rw [hmean]
  linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34). The complete
finite Weyl comparison on the unchanged probability sample, including the
actual bad-event mass, amplification and deterministic centering.
-/
theorem sharpnessWeylComparison (S : Sample ℕ) (E : ℕ → Prop)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ψ p : ℕ → ℤ}
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hψ : ∀ h, |(ψ h : ℝ)| ≤ C * (2 : ℝ)^h)
    (hp : ∀ h, |(p h : ℝ)| ≤ D * (2 : ℝ)^h)
    {B : ℕ} (hB : 2 ≤ B) (a z : ℤ) {r K : ℕ} (hrK : r ≤ K)
    (hfirst : ∀ n ∈ S.s, E n → ∀ j, 1 ≤ j → j ≤ r →
      ψ (f (n+j)) = z + a * p (f (n+j)))
    (hbound : ∀ n ∈ S.s, E n → ∀ j, 1 ≤ j → j ≤ K →
      |(affineErrorCoefficients ψ p a z (f (n+j)) : ℝ)| ≤ |(a : ℝ)|) :
    |‖S.complexMean (fun n => phaseChar (profileOrbit B f ψ n))‖ -
      ‖S.complexMean (fun n => phaseChar ((a : ℝ)*profileOrbit B f p n))‖| ≤
      2*(1-sampleEvent S E) + 2*Real.pi*(|(a : ℝ)|/(B : ℝ)^r +
        S.mean (fun n => |Window.profileTail B f ψ n K|) +
        |(a : ℝ)| * S.mean (fun n => |Window.profileTail B f p n K|) +
        |(z : ℝ)|/(B : ℝ)^K) := by
  have hphase := phaseMeanComparison S E
    (fun n => profileOrbit B f ψ n - (z : ℝ)/((B : ℝ)-1))
    (fun n => (a : ℝ)*profileOrbit B f p n)
  rw [phaseMeanCentering] at hphase
  have hmean := sharpnessAffineOrbitMeanBound S E hf hC hD hψ hp hB a z hrK hfirst hbound
  have hm := mul_le_mul_of_nonneg_left hmean (by positivity : 0 ≤ 2*Real.pi)
  linarith

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.sharpnessAffineOrbitMeanBound
#print axioms LambertDigits.Profiles.Adaptive.sharpnessWeylComparison
