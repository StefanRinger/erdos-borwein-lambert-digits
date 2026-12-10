import LambertDigits.Foundations.Analytic.RealCommonTailKernel
import LambertDigits.Foundations.Analytic.RealResidueMixture

/-! Simultaneous absolute tails on the original real residue mixture. -/
noncomputable section
open Finset Filter Real LambertDigits.Normality.Divergence LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology BigOperators
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:tail (Lemma F.5), the actual common absolute event.
Every retained row reads after its true ceiling position. -/
def realCommonAbsoluteTailEvent (u : ℕ → ℝ) (b : ℝ)
    (D ell H n : ℕ) : Prop :=
  ∃ d ∈ Ioc (D / 2) D,
    b ^ H ≤ forwardGeometricTail u b (ceilIndex d n) (ell + H) 0

/-- Paper: lem:tail (Lemma F.5), finite real-source union estimate.
The constant and error precede N,Q,D,ell,H and the moment majorant.
Both classes discharge the displayed local-moment input separately. -/
theorem realCommonAbsoluteTailProbabilityBound (u : ℕ → ℝ) {b η : ℝ}
    (hb : 1 < b) (hη : 0 < η) (hη1 : η ≤ 1)
    (hgrowth : ∃ T : ℝ, 0 ≤ T ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |u n| ≤ T * ((n : ℝ) + 1) ^ e) :
    ∃ K : ℝ, 0 < K ∧ ∃ error : ℝ → ℝ,
      (∀ N, 0 ≤ error N) ∧ Tendsto error atTop (𝓝 0) ∧
      ∀ {N : ℝ} {Q : ℕ} (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
        (D ell H : ℕ) (C M : ℝ), 0 ≤ C → 0 ≤ M →
        2 * (ell + H) ≤ ⌊N⌋₊ + 1 →
        (∀ e : ℕ, 0 < e → integerLocalShiftMomentBound
          (Pisot.entropySampleInBits (realResidueMixtureSample N Q hQ hN))
          u (fun ω => ceilIndex e ω.2) η (C * e * M) N) →
        realAverageAPBadProbability N Q (fun _ n =>
          realCommonAbsoluteTailEvent u b D ell H n) ≤
            (K * C * (D : ℝ)^2 * M + (D : ℝ) * error N) / (b ^ H) ^ η := by
  obtain ⟨K,hK,error,herror0,herror,hrow⟩ :=
    realAbsoluteRowTailMoment u hb hη hη1 hgrowth
  refine ⟨K,hK,error,herror0,herror,?_⟩
  intro N Q hQ hN D ell H C M hC hM hcut hmoment
  let S := Pisot.entropySampleInBits (realResidueMixtureSample N Q hQ hN)
  let F : ℕ → (Σ _s : Fin Q, ℕ) → ℝ :=
    fun d ω => forwardGeometricTail u b (ceilIndex d ω.2) (ell+H) 0
  have hN2 : 2 ≤ N := by
    have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hF : ∀ d ∈ Ioc (D/2) D, ∀ ω ∈ S.s, 0 ≤ F d ω := by
    intro d _ ω _
    exact mul_nonneg (Real.rpow_nonneg hb0.le _)
      (natTail_nonneg (fun j => div_nonneg (abs_nonneg _) (pow_nonneg hb0.le _)) _)
  have hbound : ∀ d ∈ Ioc (D/2) D,
      (∑ ω ∈ S.s, S.w ω * (F d ω) ^ η) ≤ (K*C) * d * M + error N := by
    intro d hd
    have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hd).1
    have hm : ∀ ω ∈ S.s, 1 ≤ ceilIndex d ω.2 ∧
        (ceilIndex d ω.2 : ℝ) ≤ 2 * N := by
      intro ω hω
      exact realResidueCeilingBounds hQ hN hd0 ω hω
    have hh := hrow S (fun ω => ceilIndex d ω.2) N (C*d*M) (ell+H)
      hN2 (by positivity) hcut hm (hmoment d hd0)
    simpa only [F, mul_assoc, Nat.cast_add] using hh
  have hh := finiteCommonAbsoluteTailBound S D F hη (pow_pos hb0 H)
    (mul_nonneg hK.le hC) hM (herror0 N) hF hbound
  rw [realAverageAPBadProbabilityEqSourceMass hQ hN]
  convert hh using 1
  simp only [realCommonAbsoluteTailEvent, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : ∃ d ∈ Ioc (D/2) D, b ^ H ≤ F d ω
  · simp only [F] at h
    simp only [F, if_pos h, S, Pisot.entropySampleInBits]
  · simp only [F] at h
    simp only [F, if_neg h, S, Pisot.entropySampleInBits]

end LambertDigits.Foundations.Analytic
