import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.Reconstruction

/-! # Exact near-field and centered far-field reconstruction

The near-field term in the relevant section is an explicitly finite function of the integer
remainder vector. The far-field term is split into its deterministic mean and
a centered error. These are identities over the reals, before grid coding.
-/

open Finset

namespace LambertDigits.Averages

/-- A corner's shift dominates its positive tail index (the relevant section).
-/
theorem cornerShift_ge_succ {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ) (s : ℤ)
    (j : ℕ) : (j + 1 : ℕ) ≤ cornerShift c s j := by
  have hbase := cornerBase_nonneg c s
  have hd : (1 : ℤ) ≤ c.divisor := by exact_mod_cast c.divisor_pos
  have hj : (0 : ℤ) ≤ (j + 1 : ℕ) := by positivity
  dsimp only [cornerShift]
  nlinarith

/-- A near-field shift selects the corresponding entry of the consecutive
integer remainder vector (the relevant section).
-/
def cornerShiftIndex {D W ℓ M : ℕ} (c : SubwindowCorner D W ℓ) (s : ℤ) (j : ℕ)
    (h : cornerShift c s j ≤ M) : Fin M :=
  ⟨(cornerShift c s j).toNat - 1, by
    have hp := cornerShift_pos c s j
    have hc : ((cornerShift c s j).toNat : ℤ) = cornerShift c s j :=
      Int.toNat_of_nonneg (by omega)
    omega⟩

/-- The selected vector entry has exactly the original integer shift (the relevant section).
-/
theorem cornerShiftIndex_succ_cast {D W ℓ M : ℕ} (c : SubwindowCorner D W ℓ)
    (s : ℤ) (j : ℕ) (h : cornerShift c s j ≤ M) :
    ((cornerShiftIndex c s j h).val + 1 : ℕ) = (cornerShift c s j : ℤ) := by
  have hp := cornerShift_pos c s j
  have hc : ((cornerShift c s j).toNat : ℤ) = cornerShift c s j :=
    Int.toNat_of_nonneg (by omega)
  dsimp only [cornerShiftIndex]
  omega

/-- The finite linear near-field map of the remainder vector (the relevant section). It is
written as a finite function so the general code reconstruction lemma applies.
-/
noncomputable def cornerNearMap {D W ℓ M : ℕ} (B : ℕ) (c : SubwindowCorner D W ℓ)
    (s : ℤ) (R : Fin M → ℤ) : ℝ :=
  ∑ j ∈ range M, if h : cornerShift c s j ≤ M then
    (R (cornerShiftIndex c s j h) : ℝ) / (B : ℝ) ^ (j + 1) else 0

/-- Evaluation of the near-field map recovers the finite truncated remainder
sum, with no approximation of shifts (the relevant section).
-/
theorem cornerNearMap_nearRemainder {D W ℓ M : ℕ} (B : ℕ) (f : ℕ → ℤ)
    (L : ℕ) (y : ℝ) (c : SubwindowCorner D W ℓ) (s n : ℤ) :
    cornerNearMap B c s (nearRemainder f L y M n) =
      ∑ j ∈ range M, if cornerShift c s j ≤ M then
        arithmeticRemainder f L y (n + cornerShift c s j) / (B : ℝ) ^ (j + 1)
      else 0 := by
  apply sum_congr rfl
  intro j _
  split_ifs with h
  · simp only [nearRemainder, integerRemainder_cast, cornerShiftIndex_succ_cast]
  · rfl

/-- A selected subseries of an absolutely summable real series is summable
(the relevant section, near/far decomposition).
-/
theorem summable_select {κ : Type*} (f : κ → ℝ) (hf : Summable f) (P : κ → Prop)
    [DecidablePred P] : Summable (fun k => if P k then f k else 0) := by
  apply hf.norm.of_norm_bounded
  intro k
  split_ifs <;> simp

/-- The finite near-field map equals the corresponding selected infinite
series because every selected index is less than the vector length (the relevant section).
-/
theorem cornerNearMap_eq_tsum {D W ℓ M : ℕ} (B : ℕ) (f : ℕ → ℤ) (L : ℕ)
    (y : ℝ) (c : SubwindowCorner D W ℓ) (s n : ℤ) :
    cornerNearMap B c s (nearRemainder f L y M n) =
      ∑' j : ℕ, if cornerShift c s j ≤ M then
        arithmeticRemainder f L y (n + cornerShift c s j) / (B : ℝ) ^ (j + 1)
      else 0 := by
  rw [cornerNearMap_nearRemainder]
  symm
  apply tsum_eq_sum
  intro j hj
  have hj' : M ≤ j := by simpa only [mem_range, not_lt] using hj
  have hshift := cornerShift_ge_succ c s j
  have hnot : ¬ cornerShift c s j ≤ M := by omega
  simp only [hnot, ↓reduceIte]

/-- The raw far-field remainder is the part beyond the near-field horizon
`M=W+H₀` of the relevant section.
-/
noncomputable def cornerFarTail {D W ℓ : ℕ} (B : ℕ) (f : ℕ → ℤ) (L : ℕ)
    (y : ℝ) (M : ℕ) (c : SubwindowCorner D W ℓ) (s n : ℤ) : ℝ :=
  ∑' j : ℕ, if M < cornerShift c s j then
    arithmeticRemainder f L y (n + cornerShift c s j) / (B : ℝ) ^ (j + 1) else 0

/-- Exact near/far splitting of the remainder series (the relevant section).
-/
theorem cornerRemainderTail_eq_near_add_far {D W ℓ : ℕ} (B : ℕ) (f : ℕ → ℤ)
    (L : ℕ) (y : ℝ) (M : ℕ) (c : SubwindowCorner D W ℓ) (s n : ℤ)
    (hs : Summable (fun j : ℕ => arithmeticRemainder f L y (n + cornerShift c s j) /
      (B : ℝ) ^ (j + 1))) :
    cornerRemainderTail B f L y c s n =
      cornerNearMap B c s (nearRemainder f L y M n) + cornerFarTail B f L y M c s n := by
  rw [cornerNearMap_eq_tsum, cornerFarTail,
    ← (summable_select _ hs (fun j => cornerShift c s j ≤ M)).tsum_add
      (summable_select _ hs (fun j => M < cornerShift c s j))]
  apply tsum_congr
  intro j
  by_cases h : cornerShift c s j ≤ M
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

/-- The centered far-field error `E_{d,t}` of the relevant section, defined on the actual finite
sample.
-/
noncomputable def cornerFarError {D W ℓ : ℕ} (S : Sample ℤ) (B : ℕ) (f : ℕ → ℤ)
    (L : ℕ) (y : ℝ) (M : ℕ) (c : SubwindowCorner D W ℓ) (s n : ℤ) : ℝ :=
  cornerFarTail B f L y M c s n - S.mean (cornerFarTail B f L y M c s)

/-- The deterministic shift combines the mean far remainder and the exact
dilation correction (the relevant section).
-/
noncomputable def cornerDeterministicShift {D W ℓ : ℕ} (S : Sample ℤ) (B : ℕ)
    (f : ℕ → ℤ) (L : ℕ) (y : ℝ) (M : ℕ) (c : SubwindowCorner D W ℓ) (s : ℤ) : ℝ :=
  S.mean (cornerFarTail B f L y M c s) - (f c.divisor : ℝ) / ((B : ℝ) - 1)

/-- Exact arithmetic reconstruction in the form used after Fourier inversion:
small-prime phase, deterministic shift, finite near remainder, centered far
error (the relevant section).
-/
theorem cornerTail_eq_reconstruction {B D W ℓ : ℕ} (hB : 2 ≤ B) {f : ℕ → ℤ}
    (hf : IsCompletelyAdditive f)
    (hs : Summable (fun n : ℕ => (f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)))
    (S : Sample ℤ) (L : ℕ) (y : ℝ) (M : ℕ) (c : SubwindowCorner D W ℓ) (s n : ℤ)
    (hn : 0 ≤ n) (hdiv : (c.divisor : ℤ) ∣ n + residueLift c.divisor s) :
    arithmeticTail B f (cornerRoot c s n) =
      cornerPhase B f L y c s n + cornerDeterministicShift S B f L y M c s +
        cornerNearMap B c s (nearRemainder f L y M n) + cornerFarError S B f L y M c s n := by
  rw [cornerTail_eq_phase_add_remainder hB hf hs L y c s n hn hdiv,
    cornerRemainderTail_eq_near_add_far B f L y M c s n
      (summable_cornerRemainderTail hB hf hs L y c s n hn hdiv)]
  dsimp only [cornerDeterministicShift, cornerFarError]
  ring

/-- The centered far-field error is controlled by the geometrically weighted
centered single-shift remainder costs (the relevant section).
-/
theorem mean_abs_cornerFarError_le {B D W ℓ : ℕ} (S : Sample ℤ) (f : ℕ → ℤ)
    (L : ℕ) (y : ℝ) (M : ℕ) (c : SubwindowCorner D W ℓ) (s : ℤ)
    (hs : ∀ n ∈ S.s, Summable (fun j : ℕ =>
      arithmeticRemainder f L y (n + cornerShift c s j) / (B : ℝ) ^ (j + 1))) :
    S.mean (fun n => |cornerFarError S B f L y M c s n|) ≤
      ∑' j : ℕ, if M < cornerShift c s j then
        S.mean (fun n => |arithmeticRemainder f L y (n + cornerShift c s j) -
          S.mean (fun n => arithmeticRemainder f L y (n + cornerShift c s j))|) /
            (B : ℝ) ^ (j + 1) else 0 := by
  refine (S.mean_abs_centered_tsum_le
    (fun j n => if M < cornerShift c s j then
      arithmeticRemainder f L y (n + cornerShift c s j) / (B : ℝ) ^ (j + 1) else 0)
    (fun n hn => summable_select _ (hs n hn) _)).trans_eq ?_
  apply tsum_congr
  intro j
  split_ifs with hj
  · exact S.mean_abs_centered_div _ (by positivity)
  · simp [S.mean_const]

end LambertDigits.Averages
