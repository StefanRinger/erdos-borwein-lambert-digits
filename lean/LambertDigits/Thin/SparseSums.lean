import LambertDigits.Thin.DyadicSums
import LambertDigits.Thin.DivisorBound

/-! # The quotient sums in Lemma

The map `a ↦ (D a, a / D a)` is injective whenever `D a ∣ a`. Here the
counting bound used in the summation after scaling is proved explicitly
for finite sets.
-/

noncomputable section
open Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin

/-- The set H_d in the final paragraph of the proof of Lemma.
-/
def scaledSupport (S : Set ℕ) (d : ℕ) : Set ℕ := {w | d * w ∈ S}

theorem supportCount_scaled_le (S : Set ℕ) {d : ℕ} (hd : 1 ≤ d)
    {V : ℝ} (hV : 1 ≤ V) :
    supportCount (scaledSupport S d) V ≤ supportCount S ((d : ℝ) * V) := by
  unfold supportCount
  apply Finset.card_le_card_of_injOn (fun w : ℕ => d * w)
  · intro w hw
    obtain ⟨hwI, hwS⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw1, hwV⟩ := Finset.mem_Icc.mp hwI
    have hwR : (w : ℝ) ≤ V :=
      (Nat.cast_le.mpr hwV).trans (Nat.floor_le (zero_le_one.trans hV))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hwS⟩
    · exact Nat.mul_pos hd hw1
    · apply Nat.le_floor
      push_cast
      exact mul_le_mul_of_nonneg_left hwR (Nat.cast_nonneg d)
  · intro w _ w' _ h
    exact mul_left_cancel₀ (by omega : d ≠ 0) h

theorem supportCount_scaled_bound (S : Set ℕ) (C_S : ℝ) (hC_S : 0 ≤ C_S)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount S V : ℝ) ≤ C_S * V ^ ((1 : ℝ) / 10))
    {d b : ℕ} (hd : 1 ≤ d) (hdb : d ≤ b) {V : ℝ} (hV : 1 ≤ V) :
    (supportCount (scaledSupport S d) V : ℝ) ≤
      (C_S * (b : ℝ) ^ ((1 : ℝ) / 10)) * V ^ ((1 : ℝ) / 10) := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdV : 1 ≤ (d : ℝ) * V := by nlinarith
  calc
    (supportCount (scaledSupport S d) V : ℝ) ≤ supportCount S ((d : ℝ) * V) :=
      Nat.cast_le.mpr (supportCount_scaled_le S hd hV)
    _ ≤ C_S * ((d : ℝ) * V) ^ ((1 : ℝ) / 10) := hcount _ hdV
    _ = (C_S * (d : ℝ) ^ ((1 : ℝ) / 10)) * V ^ ((1 : ℝ) / 10) := by
      rw [Real.mul_rpow (Nat.cast_nonneg d) (zero_le_one.trans hV)]
      ring
    _ ≤ (C_S * (b : ℝ) ^ ((1 : ℝ) / 10)) * V ^ ((1 : ℝ) / 10) := by
      gcongr

/-- The dyadic sum over all divisors d of b, first for arbitrary
finite subsets of H_d. -/
theorem sparse_divisor_sums_le (S : Set ℕ) (C_S : ℝ) (hC_S : 0 ≤ C_S)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount S V : ℝ) ≤ C_S * V ^ ((1 : ℝ) / 10))
    {b : ℕ} (hb : 1 ≤ b) {z : ℝ} (hz : 1 ≤ z) (A : ℕ → Finset ℕ)
    (hA : ∀ d ∈ b.divisors, ∀ w ∈ A d, d * w ∈ S ∧ z ≤ (w : ℝ)) :
    (∑ d ∈ b.divisors, ∑ w ∈ A d,
      (Real.logb 2 (4 * (b : ℝ) * (w : ℝ))) ^ 2 / (w : ℝ)) ≤
      dyadicConstant * C_S * (b.divisors.card : ℝ) *
        (b : ℝ) ^ ((1 : ℝ) / 10) * z ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * (b : ℝ) * z)) ^ 2 := by
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hinner (d : ℕ) (hd : d ∈ b.divisors) :
      (∑ w ∈ A d, (Real.logb 2 (4 * (b : ℝ) * (w : ℝ))) ^ 2 / (w : ℝ)) ≤
        dyadicConstant * (C_S * (b : ℝ) ^ ((1 : ℝ) / 10)) *
          z ^ (-(9 : ℝ) / 10) * (Real.logb 2 (4 * (b : ℝ) * z)) ^ 2 := by
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hb
    have hdb : d ≤ b := Nat.le_of_dvd hb hdvd
    exact dyadic_finite_sum_le (scaledSupport S d)
      (C_S * (b : ℝ) ^ ((1 : ℝ) / 10)) (by positivity)
      (fun V hV => supportCount_scaled_bound S C_S hC_S hcount hdpos hdb hV)
      hz hbR (A d) (hA d hd)
  calc
    _ ≤ ∑ _d ∈ b.divisors,
        dyadicConstant * (C_S * (b : ℝ) ^ ((1 : ℝ) / 10)) *
          z ^ (-(9 : ℝ) / 10) * (Real.logb 2 (4 * (b : ℝ) * z)) ^ 2 :=
      Finset.sum_le_sum hinner
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- The injective decomposition a ↦ (D a,a/D a) and the dyadic bound
applied to it. The hypotheses are precisely the arithmetic properties of
the two gcd quotients appearing in the paper. -/
theorem sparse_quotient_sum_le (S : Set ℕ) (C_S : ℝ) (hC_S : 0 ≤ C_S)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount S V : ℝ) ≤ C_S * V ^ ((1 : ℝ) / 10))
    {b : ℕ} (hb : 1 ≤ b) {z : ℝ} (hz : 1 ≤ z)
    (A : Finset ℕ) (D : ℕ → ℕ)
    (hA : ∀ a ∈ A, a ∈ S)
    (hDb : ∀ a ∈ A, D a ∣ b)
    (hDa : ∀ a ∈ A, D a ∣ a)
    (hzA : ∀ a ∈ A, z ≤ ((a / D a : ℕ) : ℝ)) :
    (∑ a ∈ A, (Real.logb 2 (4 * (b : ℝ) * ((a / D a : ℕ) : ℝ))) ^ 2 /
      ((a / D a : ℕ) : ℝ)) ≤
      dyadicConstant * C_S * (b.divisors.card : ℝ) *
        (b : ℝ) ^ ((1 : ℝ) / 10) * z ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * (b : ℝ) * z)) ^ 2 := by
  let f : ℕ → ℝ := fun w => (Real.logb 2 (4 * (b : ℝ) * (w : ℝ))) ^ 2 / (w : ℝ)
  let F : ℕ → Finset ℕ := fun d => A.filter (fun a => D a = d)
  let Q : ℕ → Finset ℕ := fun d => (F d).image (fun a => a / d)
  have hF (d a : ℕ) (ha : a ∈ F d) : a ∈ A ∧ D a = d := Finset.mem_filter.mp ha
  have hdA (a : ℕ) (ha : a ∈ A) : D a ∈ b.divisors :=
    Nat.mem_divisors.mpr ⟨hDb a ha, by omega⟩
  have hf (w : ℕ) : 0 ≤ f w := by dsimp [f]; positivity
  have hcover : (∑ a ∈ A, f (a / D a)) ≤
      ∑ d ∈ b.divisors, ∑ a ∈ F d, f (a / D a) := by
    dsimp [F]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro a ha
    have hsingle := Finset.single_le_sum
      (f := fun d => if D a = d then f (a / D a) else 0)
      (fun d _ => by split_ifs <;> first | exact hf _ | exact le_rfl) (hdA a ha)
    simpa only [eq_self, ite_true] using hsingle
  have hQ (d : ℕ) (_hd : d ∈ b.divisors) :
      ∀ w ∈ Q d, d * w ∈ S ∧ z ≤ (w : ℝ) := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨haA, hDa_eq⟩ := hF d a ha
    have hdvd : d ∣ a := hDa_eq ▸ hDa a haA
    rw [Nat.mul_div_cancel' hdvd]
    exact ⟨hA a haA, by simpa only [hDa_eq] using hzA a haA⟩
  have hsumQ (d : ℕ) : (∑ a ∈ F d, f (a / D a)) = ∑ w ∈ Q d, f w := by
    have hinj : Set.InjOn (fun a : ℕ => a / d) (F d) := by
      intro a ha a' ha' heq
      obtain ⟨haA, hDa_eq⟩ := hF d a ha
      obtain ⟨haA', hDa_eq'⟩ := hF d a' ha'
      have hda : d ∣ a := hDa_eq ▸ hDa a haA
      have hda' : d ∣ a' := hDa_eq' ▸ hDa a' haA'
      calc
        a = d * (a / d) := (Nat.mul_div_cancel' hda).symm
        _ = d * (a' / d) := congrArg (fun w => d * w) heq
        _ = a' := Nat.mul_div_cancel' hda'
    dsimp [Q]
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro a ha
    rw [(hF d a ha).2]
  calc
    (∑ a ∈ A, f (a / D a)) ≤ ∑ d ∈ b.divisors, ∑ a ∈ F d, f (a / D a) := hcover
    _ = ∑ d ∈ b.divisors, ∑ w ∈ Q d, f w := by
      apply Finset.sum_congr rfl
      exact fun d _ => hsumQ d
    _ ≤ _ := sparse_divisor_sums_le S C_S hC_S hcount hb hz Q hQ

/-- The same estimate for an infinite subset of the support.
Summability follows from the finite bounds already proved. -/
theorem sparse_quotient_tsum_le (S R : Set ℕ) (C_S : ℝ) (hC_S : 0 ≤ C_S)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount S V : ℝ) ≤ C_S * V ^ ((1 : ℝ) / 10))
    {b : ℕ} (hb : 1 ≤ b) {z : ℝ} (hz : 1 ≤ z) (D : ℕ → ℕ)
    (hRS : R ⊆ S) (hDb : ∀ a ∈ R, D a ∣ b)
    (hDa : ∀ a ∈ R, D a ∣ a)
    (hzR : ∀ a ∈ R, z ≤ ((a / D a : ℕ) : ℝ)) :
    Summable (fun a : ℕ => if a ∈ R then
      (Real.logb 2 (4 * (b : ℝ) * ((a / D a : ℕ) : ℝ))) ^ 2 /
        ((a / D a : ℕ) : ℝ) else 0) ∧
    (∑' a : ℕ, if a ∈ R then
      (Real.logb 2 (4 * (b : ℝ) * ((a / D a : ℕ) : ℝ))) ^ 2 /
        ((a / D a : ℕ) : ℝ) else 0) ≤
      dyadicConstant * C_S * (b.divisors.card : ℝ) *
        (b : ℝ) ^ ((1 : ℝ) / 10) * z ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * (b : ℝ) * z)) ^ 2 := by
  let f : ℕ → ℝ := fun a => if a ∈ R then
    (Real.logb 2 (4 * (b : ℝ) * ((a / D a : ℕ) : ℝ))) ^ 2 /
      ((a / D a : ℕ) : ℝ) else 0
  have hf : 0 ≤ f := by intro a; dsimp [f]; split_ifs <;> positivity
  have hfinite (A : Finset ℕ) : (∑ a ∈ A, f a) ≤
      dyadicConstant * C_S * (b.divisors.card : ℝ) *
        (b : ℝ) ^ ((1 : ℝ) / 10) * z ^ (-(9 : ℝ) / 10) *
        (Real.logb 2 (4 * (b : ℝ) * z)) ^ 2 := by
    have hh := sparse_quotient_sum_le S C_S hC_S hcount hb hz
      (A.filter (· ∈ R)) D
      (fun a ha => hRS (Finset.mem_filter.mp ha).2)
      (fun a ha => hDb a (Finset.mem_filter.mp ha).2)
      (fun a ha => hDa a (Finset.mem_filter.mp ha).2)
      (fun a ha => hzR a (Finset.mem_filter.mp ha).2)
    simpa only [Finset.sum_filter, f] using hh
  exact ⟨summable_of_sum_le hf hfinite, Real.tsum_le_of_sum_le hf hfinite⟩

end LambertDigits.Thin
