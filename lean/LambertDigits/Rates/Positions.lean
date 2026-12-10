import LambertDigits.Rates.UniformSamples
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ScalesSamples

/-!
# Sharp real-scale and shift errors

The laws are those of the actual integer positions in `(Y,2Y]`.
The constants are `3θ` and `2k/Y`.
-/

noncomputable section
open Finset Real LambertDigits.Averages
open scoped Classical

namespace LambertDigits.Rates

/-- Moving interval endpoints costs only the larger lost strip. -/
theorem interval_law_comparison {α : Type*} [DecidableEq α]
    (a b c d : ℤ) (hab : a < b) (hcd : c < d) (hca : c ≤ a) (hdb : d ≤ b)
    (X : ℤ → α) (v : α) {E L : ℝ} (hL : 0 < L)
    (hsL : L ≤ (b : ℝ) - a) (htL : L ≤ (d : ℝ) - c)
    (hleft : (a : ℝ) - c ≤ E) (hright : (b : ℝ) - d ≤ E) :
    |(intervalSample a b hab).law X v - (intervalSample c d hcd).law X v| ≤ E / L := by
  apply uniformSample_law_abs_sub_le _ _ _ _ X v hL
  · rwa [card_Ico_real a b hab.le]
  · rwa [card_Ico_real c d hcd.le]
  · have hsub : Ico a b \ Ico c d ⊆ Ico d b := by
      intro i hi
      simp only [mem_sdiff, mem_Ico, not_and] at hi
      exact mem_Ico.mpr ⟨by omega, hi.1.2⟩
    exact (by exact_mod_cast card_le_card hsub :
      ((Ico a b \ Ico c d).card : ℝ) ≤ (Ico d b).card).trans
      (by rwa [card_Ico_real d b hdb])
  · have hsub : Ico c d \ Ico a b ⊆ Ico c a := by
      intro i hi
      simp only [mem_sdiff, mem_Ico, not_and] at hi
      exact mem_Ico.mpr ⟨hi.1.1, by omega⟩
    exact (by exact_mod_cast card_le_card hsub :
      ((Ico c d \ Ico a b).card : ℝ) ≤ (Ico c a).card).trans
      (by rwa [card_Ico_real c a hca])

theorem rate_scale_two_le {θ Y : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hY : 2 / θ ≤ Y) : 2 ≤ Y := by
  have hY0 : 0 ≤ Y := (div_nonneg (by norm_num) hθ.le).trans hY
  have h := (div_le_iff₀ hθ).mp hY
  have hm := mul_le_mul_of_nonneg_right hθ1 hY0
  nlinarith

/-- Every observed atom changes by at most `3θ` between the real scales. This includes all events by taking Bool observations. -/
theorem dyadic_law_near_scale {α : Type*} [DecidableEq α]
    (X : ℕ → α) {θ Y V : ℝ} (hθ : 0 < θ) (hθmax : θ ≤ 1 / 6)
    (hY : 2 / θ ≤ Y) (hYV : Y ≤ V) (hV : V ≤ (1 + θ) * Y) (v : α) :
    |(dyadicSample Y (by have := rate_scale_two_le hθ (by linarith) hY; linarith)).law X v -
      (dyadicSample V (by have := rate_scale_two_le hθ (by linarith) hY; linarith)).law X v| ≤
      3 * θ := by
  have hY2 := rate_scale_two_le hθ (by linarith) hY
  have hV2 : 2 ≤ V := hY2.trans hYV
  have hY0 : 0 ≤ Y := by linarith
  have hθY : 2 ≤ θ * Y := by nlinarith [(div_le_iff₀ hθ).mp hY]
  have hlo : ⌊Y⌋ + 1 ≤ ⌊V⌋ + 1 := by
    have := Int.floor_mono hYV
    omega
  have hhi : ⌊2 * Y⌋ + 1 ≤ ⌊2 * V⌋ + 1 := by
    have := Int.floor_mono (show 2 * Y ≤ 2 * V by linarith)
    omega
  have hlen (Z : ℝ) (hYZ : Y ≤ Z) :
      Y - 1 ≤ ((⌊2 * Z⌋ + 1 : ℤ) : ℝ) - (⌊Z⌋ + 1 : ℤ) := by
    push_cast
    linarith [Int.lt_floor_add_one (2 * Z), Int.floor_le Z]
  have hcomp := interval_law_comparison
    (⌊V⌋ + 1) (⌊2 * V⌋ + 1) (⌊Y⌋ + 1) (⌊2 * Y⌋ + 1)
    (dyadicIntEndpoints_lt hV2) (dyadicIntEndpoints_lt hY2) hlo hhi
    (fun n : ℤ => X n.toNat) v (E := 2 * θ * Y + 1) (L := Y - 1)
    (by linarith) (hlen V hYV) (hlen Y le_rfl)
    (by push_cast; nlinarith [Int.floor_le V, Int.lt_floor_add_one Y])
    (by push_cast; nlinarith [Int.floor_le (2 * V), Int.lt_floor_add_one (2 * Y)])
  rw [← progressionSample_one_law_eq hV2, ← progressionSample_one_law_eq hY2,
    progressionSample_one_law_nat hV2 X v, progressionSample_one_law_nat hY2 X v,
    abs_sub_comm] at hcomp
  apply hcomp.trans
  apply (div_le_iff₀ (by linarith : 0 < Y - 1)).mpr
  nlinarith

/-- Translation of the original dyadic positions has error `2k/Y`. -/
theorem dyadic_law_shift {α : Type*} [DecidableEq α]
    {Y : ℝ} (hY : 2 ≤ Y) (k : ℕ) (X : ℕ → α) (v : α) :
    |(dyadicSample Y (by linarith)).law (fun n => X (n + k)) v -
      (dyadicSample Y (by linarith)).law X v| ≤ 2 * (k : ℝ) / Y := by
  rw [dyadicSample_law_shift_eq_int hY,
    ← progressionSample_one_law_nat hY X,
    progressionSample_one_law_eq hY, progressionSample_one_law_eq hY,
    intervalSample_law_add _ _ (k : ℤ) _ (fun n : ℤ => X n.toNat) v]
  have hlen := dyadicInt_length_lower hY
  have hbound := interval_law_comparison
    (⌊Y⌋ + 1 + k) (⌊2 * Y⌋ + 1 + k) (⌊Y⌋ + 1) (⌊2 * Y⌋ + 1)
    (by have := dyadicIntEndpoints_lt hY; omega) (dyadicIntEndpoints_lt hY)
    (by omega) (by omega) (fun n : ℤ => X n.toNat) v
    (E := k) (L := Y / 2) (by linarith)
    (by push_cast at *; linarith) hlen
    (by push_cast; linarith) (by push_cast; linarith)
  convert hbound using 1 <;> ring

/-- Sharp near-scale entropy transfer, in bits. -/
theorem empirical_entropy_near_scale (a : ℕ → ℕ) (r : ℕ)
    (C : Finset (Fin r → ℕ)) (hn : ∀ m, LambertDigits.Foundations.Entropy.name a r m ∈ C)
    {K : ℕ} (hC : C.card ≤ K) {θ Y V : ℝ}
    (hθ : 0 < θ) (hθmax : θ ≤ 1 / 6) (hY : 2 / θ ≤ Y)
    (hYV : Y ≤ V) (hV : V ≤ (1 + θ) * Y) :
    |LambertDigits.Foundations.Entropy.empiricalNamesEntropy a r Y -
      LambertDigits.Foundations.Entropy.empiricalNamesEntropy a r V| ≤ 1 + 3 * θ * logb 2 K := by
  have hY1 : 1 ≤ Y := by have := rate_scale_two_le hθ (by linarith) hY; linarith
  have hV1 : 1 ≤ V := hY1.trans hYV
  rw [LambertDigits.Foundations.Entropy.empirical_names_entropy_eq_dyadic_sample a r Y hY1,
    LambertDigits.Foundations.Entropy.empirical_names_entropy_eq_dyadic_sample a r V hV1]
  apply LambertDigits.Foundations.Entropy.samples_entropy_coarse_finite_alphabet _ _
    (LambertDigits.Foundations.Entropy.name a r) (LambertDigits.Foundations.Entropy.name a r) C hn hn hC
  intro F
  exact dyadic_law_near_scale (fun n => F (LambertDigits.Foundations.Entropy.name a r n))
    hθ hθmax hY hYV hV true

/-- Shift entropy transfer with the sharp binary-entropy remainder. -/
theorem dyadic_entropy_shifted (a : ℕ → ℕ) (r k : ℕ)
    (C : Finset (Fin r → ℕ)) (hn : ∀ m, LambertDigits.Foundations.Entropy.name a r m ∈ C)
    {K : ℕ} (hC : C.card ≤ K) {Y ε : ℝ} (hY : 2 ≤ Y)
    (hk : 2 * (k : ℝ) / Y ≤ ε) (hε : ε ≤ 1 / 2) :
    |(dyadicSample Y (by linarith)).H (fun n => LambertDigits.Foundations.Entropy.name a r (n + k)) -
      LambertDigits.Foundations.Entropy.empiricalNamesEntropy a r Y| ≤
      binEntropy ε / log 2 + ε * logb 2 K := by
  rw [LambertDigits.Foundations.Entropy.empirical_names_entropy_eq_dyadic_sample a r Y (by linarith)]
  apply LambertDigits.Foundations.Entropy.samples_entropy_sharp_finite_alphabet _ _
    (fun n => LambertDigits.Foundations.Entropy.name a r (n + k)) (LambertDigits.Foundations.Entropy.name a r)
    C (fun n => hn (n + k)) hn hC hε
  intro F
  exact (dyadic_law_shift hY k (fun n => F (LambertDigits.Foundations.Entropy.name a r n)) true).trans hk

#print axioms dyadic_law_near_scale
#print axioms dyadic_law_shift
#print axioms dyadic_entropy_shifted

end LambertDigits.Rates
