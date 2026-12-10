import LambertDigits.Foundations.Analytic.RealRowSquares
import LambertDigits.Foundations.Analytic.RealEntropyBoundary
import LambertDigits.Foundations.Analytic.RealScaleGrowth
import LambertDigits.Foundations.Analytic.RealActiveCutoff
import LambertDigits.Foundations.Analytic.RealAdditiveCutoff

/-! literal real-scale square-event closure.  The common threshold precedes every
dilation, residue, signed row index and proof of source admissibility.
Only the harmless finite prime cutoff floor(3N) is rounded.
-/
noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Normality.Divergence
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Q (Lemma F.9), common real-scale closure of the
literal cofactor event, with exact constant 2/D. -/
theorem realRowSquareBoundEventually {α : Type*} {l : Filter α}
    (N : α → ℝ) (D : α → ℕ) (hN : Tendsto N l atTop)
    (hD : Tendsto D l atTop)
    (hQpow : ∀ᶠ x in l, (LambertDigits.Foundations.Entropy.frameworkModulus (D x) : ℝ) ≤ N x ^ (1 / 8 : ℝ))
    (hadmissible : ∀ᶠ x in l, 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (D x) : ℝ) ≤ N x) :
    ∀ᶠ x in l, ∀ d ∈ Ioc (D x / 2) (D x),
      ∀ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus (D x)), ∀ j : ℤ,
      |(j : ℝ)| ≤ sqrt (N x) →
      ∀ hs : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (D x) : ℝ) ≤ N x,
      (realAPSample (N x) (LambertDigits.Foundations.Entropy.frameworkModulus (D x)) s
        (LambertDigits.Foundations.Entropy.framework_modulus_pos (D x)) hs).expectation (fun n =>
          if ∃ p : ℕ, p.Prime ∧ D x < p ∧
            p ^ 2 ∣ (LambertDigits.Pisot.Transfer.activeRowsValue d n j).toNat then 1 else 0) ≤
        2 / (D x : ℝ) := by
  have hDpow : ∀ᶠ x in l, (D x : ℝ) ≤ N x ^ (1 / 8 : ℝ) := by
    filter_upwards [hQpow] with x hx
    have hmono : (D x : ℝ) ≤ LambertDigits.Foundations.Entropy.frameworkModulus (D x) := by
      exact_mod_cast dilationLeFrameModulus (D x)
    exact hmono.trans hx
  have hsmall := realDilationBoundaryTendstoZero N
    (fun x => LambertDigits.Foundations.Entropy.frameworkModulus (D x)) D hN hQpow hDpow
  filter_upwards [hN.eventually_ge_atTop 1, hD.eventually_ge_atTop 1,
    realDilationLeSqrtEventually N D hN hDpow, hadmissible,
    hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)]
      with x hNx hDx hDsqrt hAP hboundary
  intro d hd s j hj hs
  have hd0 : 0 < d := by have := (mem_Ioc.mp hd).1; omega
  have hDx0 : 0 < D x := by omega
  have hDR : (0 : ℝ) < D x := by exact_mod_cast hDx0
  have hNR : 0 < N x := by linarith
  have hrows : ∀ n ∈ probe (N x) (LambertDigits.Foundations.Entropy.frameworkModulus (D x)) s,
      0 < LambertDigits.Pisot.Transfer.activeRowsValue d n j ∧
      (LambertDigits.Pisot.Transfer.activeRowsValue d n j).toNat ≤ ⌊3 * N x⌋₊ := by
    intro n hn
    have hb := realRowSqrtArgumentBounds hNx hd0 (mem_Ioc.mp hd).2 hDsqrt s hn j hj
    exact ⟨hb.1, Nat.le_floor hb.2⟩
  have hb := realRowLargeSquareMassLe hDx0 hd0 (mem_Ioc.mp hd).2 hs s j hrows
  have hsqrt : (Nat.sqrt ⌊3 * N x⌋₊ : ℝ) ≤ 2 * sqrt (N x) := by
    simpa only [sqrt_eq_rpow] using realBoundarySqrtLe hNR.le
  have hinv := realAPInvCardLe (LambertDigits.Foundations.Entropy.framework_modulus_pos (D x)) hs s
  have herr : 2 * (Nat.sqrt ⌊3 * N x⌋₊ : ℝ) /
      (probe (N x) (LambertDigits.Foundations.Entropy.frameworkModulus (D x)) s).card ≤ 1 / (D x : ℝ) := by
    apply (le_div_iff₀ hDR).mpr
    calc
      _ = (2 * (D x : ℝ) * (Nat.sqrt ⌊3 * N x⌋₊ : ℝ)) *
          (1 / (probe (N x) (LambertDigits.Foundations.Entropy.frameworkModulus (D x)) s).card) := by ring
      _ ≤ (2 * (D x : ℝ) * (Nat.sqrt ⌊3 * N x⌋₊ : ℝ)) *
          (2 * (LambertDigits.Foundations.Entropy.frameworkModulus (D x) : ℝ) / N x) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ (2 * (D x : ℝ) * (2 * sqrt (N x))) *
          (2 * (LambertDigits.Foundations.Entropy.frameworkModulus (D x) : ℝ) / N x) := by gcongr
      _ = 4 * (2 * (D x : ℝ) * (LambertDigits.Foundations.Entropy.frameworkModulus (D x) : ℝ) *
          sqrt (N x) / N x) := by ring
      _ ≤ 1 := by linarith
  calc
    _ ≤ 1 / (D x : ℝ) + 2 * (Nat.sqrt ⌊3 * N x⌋₊ : ℝ) /
        (probe (N x) (LambertDigits.Foundations.Entropy.frameworkModulus (D x)) s).card := hb
    _ ≤ 1 / (D x : ℝ) + 1 / (D x : ℝ) := add_le_add le_rfl herr
    _ = 2 / (D x : ℝ) := by ring

/-- Paper: lem:Q (Lemma F.9), the prescribed active scale,
original real source and every literal row window. -/
theorem realActiveRowSquareBound {a : ℕ} (data : MStarDataDiv a) :
    ∀ᶠ Y : ℝ in atTop, ∀ d ∈ Ioc (data.activeDilation Y / 2) (data.activeDilation Y),
      ∀ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus (data.activeDilation Y)), ∀ j : ℤ,
      |(j : ℝ)| ≤ sqrt (data.activeSampleSize Y) →
      ∀ hs : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (data.activeDilation Y) : ℝ) ≤ data.activeSampleSize Y,
      (realAPSample (data.activeSampleSize Y) (LambertDigits.Foundations.Entropy.frameworkModulus (data.activeDilation Y)) s
        (LambertDigits.Foundations.Entropy.framework_modulus_pos (data.activeDilation Y)) hs).expectation (fun n =>
          if ∃ p : ℕ, p.Prime ∧ data.activeDilation Y < p ∧
            p ^ 2 ∣ (LambertDigits.Pisot.Transfer.activeRowsValue d n j).toNat then 1 else 0) ≤
        2 / (data.activeDilation Y : ℝ) :=
  realRowSquareBoundEventually data.activeSampleSize data.activeDilation
    data.activeSampleSize_tendsto data.activeDilation_tendsto
    (realActiveFrameModulusLeRpow data _ (by norm_num)) (realActiveSampleAdmissible data)

/-- Paper: lem:Q (Lemma F.9), the actual conditional probability
on the prescribed active real scale, with no source-admissibility premise. -/
theorem realActiveRowSquareProbabilityBound {a : ℕ} (data : MStarDataDiv a) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ d ∈ Ioc (data.activeDilation Y / 2) (data.activeDilation Y),
      ∀ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus (data.activeDilation Y)),
      ∀ j : ℤ, |(j : ℝ)| ≤ sqrt (data.activeSampleSize Y) →
      realRowSquareProbability (data.activeSampleSize Y) (data.activeDilation Y) d s.val j ≤
        2 / (data.activeDilation Y : ℝ) := by
  filter_upwards [realActiveRowSquareBound data, realActiveSampleAdmissible data,
    data.activeSampleSize_tendsto.eventually_ge_atTop 1,
    realDilationLeSqrtEventually data.activeSampleSize data.activeDilation
      data.activeSampleSize_tendsto (realActiveDilationLeRpow data _ (by norm_num))]
      with Y hb hs hN hD
  intro d hd s j hj
  have hd0 : 0 < d := by have := (mem_Ioc.mp hd).1; omega
  rw [realRowSquareProbabilityEq hs s j (fun n hn =>
    (realRowSqrtArgumentBounds hN hd0 (mem_Ioc.mp hd).2 hD s hn j hj).1.le)]
  exact hb d hd s j hj hs

/-- Paper: lem:Q (Lemma F.9), the additive real scale has the same
literal source, unchanged row window, and exact conditional bound 2/D. -/
theorem realAdditiveRowSquareProbabilityBound :
    ∀ᶠ Y : ℝ in atTop,
      ∀ d ∈ Ioc (LambertDigits.Arithmetic.Model.PaperParameter.D Y / 2) (LambertDigits.Arithmetic.Model.PaperParameter.D Y),
      ∀ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus (LambertDigits.Arithmetic.Model.PaperParameter.D Y)),
      ∀ j : ℤ, |(j : ℝ)| ≤ sqrt (LambertDigits.Arithmetic.Model.PaperParameter.N Y) →
      realRowSquareProbability (LambertDigits.Arithmetic.Model.PaperParameter.N Y)
        (LambertDigits.Arithmetic.Model.PaperParameter.D Y) d s.val j ≤
        2 / (LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) := by
  have hb := realRowSquareBoundEventually LambertDigits.Arithmetic.Model.PaperParameter.N LambertDigits.Arithmetic.Model.PaperParameter.D
    LambertDigits.Arithmetic.Model.PaperParameter.N_tendsto LambertDigits.Arithmetic.Model.PaperParameter.D_tendsto
    (LambertDigits.Foundations.Entropy.ExampleParameters.framework_modulus_le_n_rpow _ (by norm_num))
    realAdditiveSampleAdmissible
  filter_upwards [hb, realAdditiveSampleAdmissible,
    LambertDigits.Arithmetic.Model.PaperParameter.N_tendsto.eventually_ge_atTop 1,
    realDilationLeSqrtEventually LambertDigits.Arithmetic.Model.PaperParameter.N LambertDigits.Arithmetic.Model.PaperParameter.D
      LambertDigits.Arithmetic.Model.PaperParameter.N_tendsto (realAdditiveDilationLeRpow _ (by norm_num))]
      with Y hb hs hN hD
  intro d hd s j hj
  have hd0 : 0 < d := by have := (mem_Ioc.mp hd).1; omega
  rw [realRowSquareProbabilityEq hs s j (fun n hn =>
    (realRowSqrtArgumentBounds hN hd0 (mem_Ioc.mp hd).2 hD s hn j hj).1.le)]
  exact hb d hd s j hj hs

end LambertDigits.Foundations.Analytic
