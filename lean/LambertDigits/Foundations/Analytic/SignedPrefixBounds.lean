import LambertDigits.Foundations.Analytic.PaperGlobalEvent

/-! # Exact signed-prefix adapters for the original real sources -/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology BigOperators
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:res-global-bad (Equation C.9), the signed source retains
its actual integer value on the positive source domain. -/
theorem signedSourceCast {n : ℕ} {b : ℤ} (h : 0 ≤ (n : ℤ) + b) :
    (signedSource n b : ℤ) = (n : ℤ) + b :=
  Int.toNat_of_nonneg h

/-- Paper: eq:res-global-bad (Equation C.9), signed translation is
injective on every set where its natural-valued argument is positive. -/
theorem signedSourceInjOn (S : Finset ℕ) (b : ℤ)
    (hS : ∀ n ∈ S, 0 ≤ (n : ℤ) + b) :
    Set.InjOn (fun n => signedSource n b) S := by
  intro n hn m hm heq
  have hc := congrArg (fun k : ℕ => (k : ℤ)) heq
  rw [signedSourceCast (hS n hn), signedSourceCast (hS m hm)] at hc
  omega

/-- Paper: eq:res-global-bad (Equation C.9), the signed-source sum is
bounded by the positive prefix with no additive endpoint error. -/
theorem signedSourceSumLePrefix (S : Finset ℕ) (b : ℤ) (V : ℕ)
    (f : ℕ → ℝ)
    (hS : ∀ n ∈ S, 1 ≤ (n : ℤ) + b ∧ (n : ℤ) + b ≤ (V : ℤ))
    (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ S, f (signedSource n b)) ≤ ∑ n ∈ Icc 1 V, f n := by
  have hinj := signedSourceInjOn S b (fun n hn => by linarith [(hS n hn).1])
  have hsub : S.image (fun n => signedSource n b) ⊆ Icc 1 V := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    have hc := signedSourceCast (show 0 ≤ (n : ℤ) + b by linarith [(hS n hn).1])
    have hs := hS n hn
    apply mem_Icc.mpr
    omega
  calc
    _ = ∑ n ∈ S.image (fun n => signedSource n b), f n := by
      rw [sum_image]
      exact fun n hn m hm heq => hinj hn hm heq
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)

/-- Paper: eq:res-global-bad (Equation C.9), the simultaneous event has
exactly 2H+1 shifts, with no omission of the negative half or zero. -/
theorem cardPaperSignedGaps (H : ℕ) :
    (paperSignedGaps H).card = 2 * H + 1 := by
  rw [paperSignedGaps, Int.card_Icc]
  omega

/-- Paper: eq:res-global-bad (Equation C.9), every shifted integer in
the actual real dyadic source lies in the same positive prefix [1,floor(3u)]. -/
theorem signedSourceDyadicPrefix {u : ℝ} (hu : 0 ≤ u) {H : ℕ}
    (hH : (H : ℝ) ≤ u) {b : ℤ} (hb : b.natAbs ≤ H)
    {n : ℕ} (hn : n ∈ LambertDigits.Arithmetic.Model.sample u) :
    1 ≤ (n : ℤ) + b ∧ (n : ℤ) + b ≤ (⌊3 * u⌋₊ : ℤ) := by
  have hHfloor : H ≤ ⌊u⌋₊ := (Nat.le_floor_iff hu).mpr hH
  have hnn := mem_Ioc.mp hn
  have habs : |b| ≤ (H : ℤ) := by
    simpa only [Int.natCast_natAbs] using
      (show (b.natAbs : ℤ) ≤ (H : ℤ) from by exact_mod_cast hb)
  have hbL := (abs_le.mp habs).1
  have hbU := (abs_le.mp habs).2
  have hpos : 1 ≤ (n : ℤ) + b := by omega
  refine ⟨hpos, ?_⟩
  have hnr : (n : ℝ) ≤ 2 * u :=
    (show (n : ℝ) ≤ (⌊2 * u⌋₊ : ℝ) from by exact_mod_cast hnn.2).trans
      (Nat.floor_le (by positivity))
  have hbr : (b : ℝ) ≤ u :=
    (show (b : ℝ) ≤ (H : ℝ) from by exact_mod_cast hbU).trans hH
  have hc := signedSourceCast (show 0 ≤ (n : ℤ) + b by omega)
  have hcr : (signedSource n b : ℝ) = (n : ℝ) + (b : ℝ) := by
    exact_mod_cast hc
  have hnat : signedSource n b ≤ ⌊3 * u⌋₊ :=
    (Nat.le_floor_iff (by positivity : 0 ≤ 3 * u)).mpr (by rw [hcr]; linarith)
  omega

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.signedSourceCast
#print axioms LambertDigits.Foundations.Analytic.signedSourceInjOn
#print axioms LambertDigits.Foundations.Analytic.signedSourceSumLePrefix
#print axioms LambertDigits.Foundations.Analytic.cardPaperSignedGaps
#print axioms LambertDigits.Foundations.Analytic.signedSourceDyadicPrefix
