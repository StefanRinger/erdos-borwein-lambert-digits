import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CrossEntropy
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.NatMeanEntropy
import Mathlib.Data.Fintype.Pi

/-!
# Entropy cost of an actual variable-length finite-alphabet code

An injective code on each length fiber yields
`H(W) ≤ H(length W) + E[length W] * log B`.
The alphabet of W need not be finite: its observed sample image is finite,
and its fiber cardinality is proved from the actual encoder. A natural
first-moment bound then gives a vanishing entropy cost for rare records.
This avoids a continuity modulus on a changing record alphabet.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Sample

variable {ι α : Type*} [DecidableEq α] (S : Sample ι)

/-- The actual observed fiber is bounded by its injective finite word code. -/
theorem code_length_fiber_card_le (W : ι → α) (length : α → ℕ) (B : ℕ)
    (encode : ∀ n, {w : α // length w = n} → Fin n → Fin B)
    (hinj : ∀ n, Function.Injective (encode n)) (n : ℕ) :
    ((S.s.image W).filter (fun w => length w = n)).card ≤ B^n := by
  let f : ↥((S.s.image W).filter (fun w => length w = n)) → Fin n → Fin B :=
    fun w => encode n ⟨w.val,(mem_filter.mp w.property).2⟩
  have hf : Function.Injective f := by
    intro w v h
    have he := hinj n h
    exact Subtype.ext (congrArg (fun z : {w : α // length w = n} => z.val) he)
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

/-- The length is charged by its true entropy; the code content is charged
only by its actual mean length. No global finiteness of α is required. -/
theorem H_le_length_entropy_add_code_cost (W : ι → α) (length : α → ℕ)
    (B : ℕ) (hB : 0 < B)
    (encode : ∀ n, {w : α // length w = n} → Fin n → Fin B)
    (hinj : ∀ n, Function.Injective (encode n)) :
    S.H W ≤ S.H (fun i => length (W i)) +
      S.expectation (fun i => (length (W i) : ℝ))*log B := by
  let Q : ℕ → α → ℝ := fun n w => if length w = n then 1/(B : ℝ)^n else 0
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hQ0 : ∀ n w, 0 ≤ Q n w := by
    intro n w
    dsimp only [Q]
    split_ifs <;> positivity
  have hrows : ∀ n, ∑ w ∈ S.s.image W, Q n w ≤ 1 := by
    intro n
    dsimp only [Q]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hc : (((S.s.image W).filter (fun w => length w = n)).card : ℝ) ≤ (B : ℝ)^n := by
      exact_mod_cast S.code_length_fiber_card_le W length B encode hinj n
    rw [mul_one_div]
    exact (div_le_one (pow_pos hBr n)).mpr hc
  have hpos : ∀ i ∈ S.s, 0 < S.w i → 0 < Q (length (W i)) (W i) := by
    intro i hi hw
    dsimp only [Q]
    rw [if_pos rfl]
    positivity
  have h := S.conditional_crossEntropy_ge (fun i => length (W i)) W Q hQ0 hrows hpos
  have hdetermined : S.H W ≤ S.H (fun i => (length (W i),W i)) := by
    apply S.H_le_of_determined
    intro i hi j hj he
    exact congrArg Prod.snd he
  have he : S.expectation (fun i => -log (Q (length (W i)) (W i))) =
      S.expectation (fun i => (length (W i) : ℝ))*log B := by
    simp only [Q,if_pos rfl,one_div,log_inv,neg_neg,log_pow,expectation,
      ← mul_assoc,← sum_mul]
  rw [he] at h
  exact hdetermined.trans h

/-- An explicit, vanishing cost from a proved natural first moment and
an actual variable-length code. -/
theorem H_le_code_mean_bound (W : ι → α) (length : α → ℕ)
    (B : ℕ) (hB : 0 < B)
    (encode : ∀ n, {w : α // length w = n} → Fin n → Fin B)
    (hinj : ∀ n, Function.Injective (encode n))
    {mu : ℝ} (hmu : 0 < mu)
    (hmean : S.expectation (fun i => (length (W i) : ℝ)) ≤ mu) :
    S.H W ≤ natMeanEntropyBound mu + mu*log B := by
  have hlog : 0 ≤ log (B : ℝ) := log_nonneg (by exact_mod_cast hB)
  exact (S.H_le_length_entropy_add_code_cost W length B hB encode hinj).trans
    (add_le_add (S.H_nat_le_of_mean (fun i => length (W i)) hmu hmean)
      (mul_le_mul_of_nonneg_right hmean hlog))

/-- Both the source and record type may vary with scale. Only the fixed
code alphabet and the actual vanishing mean length enter the conclusion. -/
theorem H_code_tendsto_zero_of_mean
    {Ω C : ℕ → Type*} [∀ N, DecidableEq (C N)]
    (SN : ∀ N, Sample (Ω N)) (W : ∀ N, Ω N → C N) (length : ∀ N, C N → ℕ)
    (B : ℕ) (hB : 0 < B)
    (encode : ∀ N n, {w : C N // length N w = n} → Fin n → Fin B)
    (hinj : ∀ N n, Function.Injective (encode N n))
    (mu : ℕ → ℝ) (hmu : ∀ᶠ N in atTop, 0 < mu N)
    (hmean : ∀ᶠ N in atTop, (SN N).expectation (fun i => (length N (W N i) : ℝ)) ≤ mu N)
    (hlim : Tendsto mu atTop (𝓝 0)) :
    Tendsto (fun N => (SN N).H (W N)) atTop (𝓝 0) := by
  have hupper := (natMeanEntropyBound_tendsto_zero hlim).add (hlim.mul_const (log B))
  simp only [zero_mul,add_zero] at hupper
  apply squeeze_zero' (Eventually.of_forall fun N => (SN N).H_nonneg (W N)) _ hupper
  filter_upwards [hmu,hmean] with N hp hm
  exact (SN N).H_le_code_mean_bound (W N) (length N) B hB (encode N) (hinj N) hp hm

end Sample
end
end LambertDigits.Digits.Foundation.EntropyTransfer
