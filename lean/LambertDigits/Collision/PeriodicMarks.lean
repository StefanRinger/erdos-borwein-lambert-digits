import LambertDigits.Collision.TestFunctions
import LambertDigits.Digits.Laws.MarksDensitiesExistence

/-!
# Fixed periodic approximation of marks after weight summation

The fixed period
parameter is chosen independently of the outer scale parameter.
The established periodic mark approximation gives error at most `6/K`
for two sources at positive gap `b≤u`. A subsequent sum with bounded
absolute weight mass introduces no extra factor counting the gaps.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

def truePairMarkIndicator (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (b n : ℕ) : ℝ :=
  if LambertDigits.Digits.Laws.markU n % 2 ^ R = γ.val.val ∧
      LambertDigits.Digits.Laws.markU (n + b) % 2 ^ R = γ.val.val then 1 else 0

def periodicPairMarkIndicator (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (b n : ℕ) : ℝ :=
  if LambertDigits.Digits.Laws.periodicMark K n % 2 ^ R = γ.val.val ∧
      LambertDigits.Digits.Laws.periodicMark K (n + b) % 2 ^ R = γ.val.val then 1 else 0

private theorem abs_bool_sub_le_one (P Q : Prop) [Decidable P] [Decidable Q] :
    |(if P then 1 else 0 : ℝ) - (if Q then 1 else 0 : ℝ)| ≤ 1 := by
  split_ifs <;> norm_num

theorem pairMarkIndicator_difference_le (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (b n : ℕ) (hn : n ≠ 0) (hnb : n + b ≠ 0) :
    |truePairMarkIndicator R γ b n - periodicPairMarkIndicator K R γ b n| ≤
      (if LambertDigits.Digits.Laws.HasLargeSquare K n then 1 else 0 : ℝ) +
        (if LambertDigits.Digits.Laws.HasLargeSquare K (n + b) then 1 else 0 : ℝ) := by
  have hb : |truePairMarkIndicator R γ b n -
      periodicPairMarkIndicator K R γ b n| ≤ 1 := abs_bool_sub_le_one _ _
  by_cases h₀ : LambertDigits.Digits.Laws.HasLargeSquare K n
  · by_cases h₁ : LambertDigits.Digits.Laws.HasLargeSquare K (n + b)
    · simpa only [h₀, h₁, if_true] using hb.trans (by norm_num : (1 : ℝ) ≤ 1 + 1)
    · simpa only [h₀, h₁, if_true, if_false, add_zero] using hb
  · by_cases h₁ : LambertDigits.Digits.Laws.HasLargeSquare K (n + b)
    · simpa only [h₀, h₁, if_true, if_false, zero_add] using hb
    · have he₀ := LambertDigits.Digits.Laws.markU_eq_periodicMark_of_no_large_square hn h₀
      have he₁ := LambertDigits.Digits.Laws.markU_eq_periodicMark_of_no_large_square hnb h₁
      simp only [truePairMarkIndicator, periodicPairMarkIndicator, he₀, he₁,
        sub_self, abs_zero, h₀, h₁, if_false, zero_add, le_refl]

/-- A translation is injective. The error for the second source therefore
costs exactly one prefix error, not a factor counting the shifts. -/
theorem sum_largeSquare_shift_le {K N : ℕ} (hK : 1 ≤ K) (S : Finset ℕ) (b : ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n + b ∧ n + b ≤ N) :
    (∑ n ∈ S, if LambertDigits.Digits.Laws.HasLargeSquare K (n + b) then 1 else 0 : ℝ) ≤
      (N : ℝ) / K := by
  have himage : (S.filter (fun n => LambertDigits.Digits.Laws.HasLargeSquare K (n + b))).image
      (fun n => n + b) ⊆ (Icc 1 N).filter (LambertDigits.Digits.Laws.HasLargeSquare K) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr (hS n (mem_filter.mp hn).1), (mem_filter.mp hn).2⟩
  have hcard : (S.filter (fun n => LambertDigits.Digits.Laws.HasLargeSquare K (n + b))).card ≤
      ((Icc 1 N).filter (LambertDigits.Digits.Laws.HasLargeSquare K)).card := by
    have hinj : Function.Injective (fun n : ℕ => n + b) :=
      fun m n h => Nat.add_right_cancel h
    rw [← card_image_of_injective _ hinj]
    exact card_le_card himage
  calc
    _ = ((S.filter (fun n => LambertDigits.Digits.Laws.HasLargeSquare K (n + b))).card : ℝ) := by
      simp only [Finset.sum_boole]
    _ ≤ (((Icc 1 N).filter (LambertDigits.Digits.Laws.HasLargeSquare K)).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ _ := LambertDigits.Digits.Laws.largeSquare_count_le_div hK N

theorem pairMark_sum_difference_le {K N : ℕ} (hK : 1 ≤ K) (R : ℕ)
    (γ : LambertDigits.Digits.Laws.OddResidue R) (S : Finset ℕ) (b : ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n + b ≤ N) :
    |(∑ n ∈ S, truePairMarkIndicator R γ b n) -
      ∑ n ∈ S, periodicPairMarkIndicator K R γ b n| ≤ 2 * ((N : ℝ) / K) := by
  have hzero := sum_largeSquare_shift_le hK S 0 (fun n hn => by
    have hs := hS n hn
    simpa only [add_zero] using (show 1 ≤ n ∧ n ≤ N from ⟨hs.1, by omega⟩))
  have hshift := sum_largeSquare_shift_le hK S b (fun n hn => by
    have hs := hS n hn
    exact ⟨by omega, hs.2⟩)
  calc
    _ = |∑ n ∈ S, (truePairMarkIndicator R γ b n -
          periodicPairMarkIndicator K R γ b n)| := by rw [sum_sub_distrib]
    _ ≤ ∑ n ∈ S, |truePairMarkIndicator R γ b n -
          periodicPairMarkIndicator K R γ b n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ S, ((if LambertDigits.Digits.Laws.HasLargeSquare K n then 1 else 0 : ℝ) +
          (if LambertDigits.Digits.Laws.HasLargeSquare K (n + b) then 1 else 0 : ℝ)) := by
      apply sum_le_sum
      intro n hn
      have hs := hS n hn
      exact pairMarkIndicator_difference_le K R γ b n (by omega) (by omega)
    _ ≤ _ := by
      rw [sum_add_distrib]
      simp only [add_zero] at hzero
      linarith

def truePairMarkAverage (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (b : ℕ) (u : ℝ) : ℝ :=
  (∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, truePairMarkIndicator R γ b n) / u

def periodicPairMarkAverage (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (b : ℕ) (u : ℝ) : ℝ :=
  (∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, periodicPairMarkIndicator K R γ b n) / u

/-- Paper 2665–2667 with an explicit constant: the fixed mark cutoff
has error at most `6/K`, uniformly for positive shifts `b≤u`. -/
theorem pairMarkAverage_periodic_error {K : ℕ} (hK : 1 ≤ K) (R : ℕ)
    (γ : LambertDigits.Digits.Laws.OddResidue R) (b : ℕ) {u : ℝ}
    (hu : 1 ≤ u) (hb : (b : ℝ) ≤ u) :
    |truePairMarkAverage R γ b u - periodicPairMarkAverage K R γ b u| ≤ 6 / (K : ℝ) := by
  have hup : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hKp : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hS : ∀ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, 1 ≤ n ∧ n + b ≤ ⌊3 * u⌋₊ := by
    intro n hn
    have hi := mem_Ioc.mp hn
    have hnfloor : (n : ℝ) ≤ (⌊2 * u⌋₊ : ℝ) := by exact_mod_cast hi.2
    have hnR : (n : ℝ) ≤ 2 * u := hnfloor.trans (Nat.floor_le (by positivity))
    refine ⟨by omega, (Nat.le_floor_iff (by positivity : 0 ≤ 3 * u)).mpr ?_⟩
    push_cast
    linarith
  have hraw := pairMark_sum_difference_le hK R γ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) b hS
  have hfloor : (⌊3 * u⌋₊ : ℝ) ≤ 3 * u := Nat.floor_le (by positivity)
  have hraw' : |(∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, truePairMarkIndicator R γ b n) -
      ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, periodicPairMarkIndicator K R γ b n| ≤
      6 * u / (K : ℝ) := by
    apply hraw.trans
    calc
      2 * ((⌊3 * u⌋₊ : ℝ) / (K : ℝ)) ≤ 2 * (3 * u / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfloor hKp.le) (by norm_num)
      _ = _ := by ring
  unfold truePairMarkAverage periodicPairMarkAverage
  rw [← sub_div, abs_div, abs_of_pos hup]
  calc
    _ ≤ (6 * u / (K : ℝ)) / u := div_le_div_of_nonneg_right hraw' hup.le
    _ = _ := by field_simp

/-- The relevant summation is against the absolute weight mass.
In particular, a uniform error is not multiplied by the number of gaps
when the weight mass is bounded. -/
theorem weighted_complex_error_le {ι : Type*} (S : Finset ι)
    (w a b : ι → ℂ) (ε : ℝ) (_hε : 0 ≤ ε)
    (herror : ∀ i ∈ S, ‖a i - b i‖ ≤ ε) :
    ‖(∑ i ∈ S, w i * a i) - ∑ i ∈ S, w i * b i‖ ≤
      ε * ∑ i ∈ S, ‖w i‖ := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, ‖w i * a i - w i * b i‖ := norm_sum_le _ _
    _ = ∑ i ∈ S, ‖w i‖ * ‖a i - b i‖ := by
      apply sum_congr rfl
      intro i hi
      rw [← mul_sub, norm_mul]
    _ ≤ ∑ i ∈ S, ‖w i‖ * ε :=
      sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (herror i hi) (norm_nonneg _))
    _ = _ := by rw [← sum_mul]; ring

theorem weighted_pairMarkAverage_periodic_error {K : ℕ} (hK : 1 ≤ K) (R : ℕ)
    (γ : LambertDigits.Digits.Laws.OddResidue R) (B : Finset ℕ) (w : ℕ → ℂ) {u : ℝ}
    (hu : 1 ≤ u) (hB : ∀ b ∈ B, (b : ℝ) ≤ u) :
    ‖(∑ b ∈ B, w b * (truePairMarkAverage R γ b u : ℂ)) -
      ∑ b ∈ B, w b * (periodicPairMarkAverage K R γ b u : ℂ)‖ ≤
      (6 / (K : ℝ)) * ∑ b ∈ B, ‖w b‖ := by
  apply weighted_complex_error_le
  · positivity
  · intro b hb
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact pairMarkAverage_periodic_error hK R γ b hu (hB b hb)

/-- The exact average over a fixed period with positive representatives
`1,...,q`. The period is the mark period at K. -/
def periodicClassDensity (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) : ℝ :=
  (@Nat.count (fun n => LambertDigits.Digits.Laws.periodicMark K (n + 1) % 2 ^ R = γ.val.val)
    (fun n => Classical.propDecidable
      (LambertDigits.Digits.Laws.periodicMark K (n + 1) % 2 ^ R = γ.val.val))
    (LambertDigits.Digits.Laws.markPeriod K) : ℝ) / (LambertDigits.Digits.Laws.markPeriod K : ℝ)

theorem periodicClassDensity_nonneg (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) :
    0 ≤ periodicClassDensity K R γ := by
  unfold periodicClassDensity
  positivity

theorem periodicClassDensity_le_one (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) :
    periodicClassDensity K R γ ≤ 1 := by
  unfold periodicClassDensity
  apply (div_le_one (by exact_mod_cast LambertDigits.Digits.Laws.markPeriod_pos K)).mpr
  exact_mod_cast (@Nat.count_le (fun n =>
    LambertDigits.Digits.Laws.periodicMark K (n + 1) % 2 ^ R = γ.val.val)
    (fun n => Classical.propDecidable
      (LambertDigits.Digits.Laws.periodicMark K (n + 1) % 2 ^ R = γ.val.val)) (LambertDigits.Digits.Laws.markPeriod K))

theorem periodicClassFrequency_tendsto (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) :
    Tendsto (LambertDigits.Digits.Laws.prefixPredicateFrequency
      (fun n => LambertDigits.Digits.Laws.periodicMark K n % 2 ^ R = γ.val.val)) atTop
      (𝓝 (periodicClassDensity K R γ)) := by
  have hper : Function.Periodic
      (fun n => LambertDigits.Digits.Laws.periodicMark K (n + 1) % 2 ^ R = γ.val.val)
      (LambertDigits.Digits.Laws.markPeriod K) := by
    intro n
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      congrArg (fun m : ℕ => m % 2 ^ R = γ.val.val)
        ((LambertDigits.Digits.Laws.periodicMark_periodic K) (n + 1))
  have hfreq := LambertDigits.Digits.Laws.tendsto_periodic_count_frequency _
    (LambertDigits.Digits.Laws.markPeriod_pos K) hper
  unfold periodicClassDensity LambertDigits.Digits.Laws.prefixPredicateFrequency
  simpa only [LambertDigits.Digits.Laws.card_positive_filter_eq_count_shift] using hfreq

/-- The period averages approximate the **existing canonical** mark density.
No new density function is chosen as a replacement for the interface. -/
theorem periodicClassDensity_error {K : ℕ} (hK : 1 ≤ K) (R : ℕ) (hR : 1 ≤ R)
    (γ : LambertDigits.Digits.Laws.OddResidue R) :
    |periodicClassDensity K R γ - LambertDigits.Digits.Laws.elementaryMarkDensity R γ| ≤ 1 / (K : ℝ) := by
  have htrue : Tendsto (LambertDigits.Digits.Laws.prefixPredicateFrequency
      (fun n => LambertDigits.Digits.Laws.markU n % 2 ^ R = γ.val.val)) atTop
      (𝓝 (LambertDigits.Digits.Laws.elementaryMarkDensity R γ)) := by
    exact (LambertDigits.Digits.Laws.elementaryMarkDensity_spec R hR γ).congr (fun N => by
      unfold LambertDigits.Digits.Laws.prefixPredicateFrequency
      congr)
  have hper := periodicClassFrequency_tendsto K R γ
  have hlim := htrue.dist hper
  have hle : dist (LambertDigits.Digits.Laws.elementaryMarkDensity R γ)
      (periodicClassDensity K R γ) ≤ 1 / (K : ℝ) :=
    le_of_tendsto hlim (Eventually.of_forall (fun N =>
      LambertDigits.Digits.Laws.markEvent_periodic_error (fun u => u % 2 ^ R = γ.val.val) hK N))
  simpa only [Real.dist_eq, abs_sub_comm] using hle

theorem periodicClassDensity_tendsto (R : ℕ) (hR : 1 ≤ R)
    (γ : LambertDigits.Digits.Laws.OddResidue R) :
    Tendsto (fun K : ℕ => periodicClassDensity K R γ) atTop
      (𝓝 (LambertDigits.Digits.Laws.elementaryMarkDensity R γ)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hinv : Tendsto (fun K : ℕ => 1 / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hinv.eventually_lt_const hε)
  refine ⟨max 1 K₀, ?_⟩
  intro K hK
  rw [Real.dist_eq]
  exact (periodicClassDensity_error (by omega) R hR γ).trans_lt (hK₀ K (by omega))

theorem periodicClassDensity_sq_tendsto (R : ℕ) (hR : 1 ≤ R)
    (γ : LambertDigits.Digits.Laws.OddResidue R) :
    Tendsto (fun K : ℕ => periodicClassDensity K R γ ^ 2) atTop
      (𝓝 (LambertDigits.Digits.Laws.elementaryMarkDensity R γ ^ 2)) :=
  (periodicClassDensity_tendsto R hR γ).pow 2

/-- The finite algebraic step after Poisson summation, paper 2708–2716.
For `G=ZMod q` and `c=1/q`, the left side is the average periodic
two-source weight and the right side is the square of the period average. -/
theorem periodic_autocorrelation_mean {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (c : ℝ) :
    c * (∑ b : G, c * ∑ a : G, f a * f (a + b)) =
      (c * ∑ a : G, f a) ^ 2 := by
  have hshift (a : G) : (∑ b : G, f (a + b)) = ∑ b : G, f b :=
    Fintype.sum_bijective _ (AddGroup.addLeft_bijective a) _ _ (fun b => rfl)
  have hsum : (∑ b : G, ∑ a : G, f a * f (a + b)) = (∑ a : G, f a) ^ 2 := by
    rw [sum_comm]
    simp only [← mul_sum, hshift, sum_mul, pow_two]
  rw [← mul_sum, hsum]
  ring

/-- Periodic autocorrelation is invariant under reversal of the gap sign.
Thus, after coupling, nonnegative model shifts can be completed to a
two sided lattice sum. -/
theorem periodic_autocorrelation_neg {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (b : G) :
    (∑ a : G, f a * f (a + -b)) = ∑ a : G, f a * f (a + b) := by
  calc
    _ = ∑ a : G, f (a + b) * f ((a + b) + -b) :=
      (Fintype.sum_bijective _ (AddGroup.addRight_bijective b) _ _ (fun a => rfl)).symm
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      simp only [add_neg_cancel_right, mul_comm]

#print axioms pairMarkAverage_periodic_error
#print axioms weighted_pairMarkAverage_periodic_error
#print axioms periodicClassDensity_error
#print axioms periodicClassDensity_sq_tendsto
#print axioms periodic_autocorrelation_mean
#print axioms periodic_autocorrelation_neg

end LambertDigits.Collision
