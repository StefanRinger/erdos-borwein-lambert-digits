import LambertDigits.Binary.ProxyCollision
import LambertDigits.Binary.ProxyCollisionKernel
import LambertDigits.Foundations.Canonical.Binary.ProxyHighFrequency

/-!
# Exact finite-code Fourier decomposition of the actual proxy pairs

Both the artificial configuration class and the original source progression
are literal indicators. The low-frequency term is the genuine full-omega
kernel already compared to the Poisson model. The high-frequency term is
exactly the progressions correlation covered by the imported estimate.
-/

noncomputable section
open Finset MeasureTheory
open scoped BigOperators Classical

namespace LambertDigits.Binary.ProxyFourier
open LambertDigits.Collision FiniteEncoding ProxyCollision ProxyCollisionKernel ProxyHighFrequency

variable {sites S₀ : Finset ℕ} {k c R : ℕ} [NeZero c]

def pairHolds (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a b : (ZMod (c ^ R))ˣ) (W : ℕ) (ξ : ℤ) (gap n : ℕ) : Prop :=
  (n : ℤ) % W = ξ % W ∧
    (valuationCode tags n : ZMod (c ^ R)) = a ∧
    (valuationCode tags (n + gap) : ZMod (c ^ R)) = b

def pairWeight (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a b : (ZMod (c ^ R))ˣ) (W : ℕ) (ξ : ℤ) (gap n : ℕ) : ℂ :=
  if pairHolds tags a b W ξ gap n then 1 else 0

theorem pairWeight_eq (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a b : (ZMod (c ^ R))ˣ) (W : ℕ) (ξ : ℤ) (gap n : ℕ) :
    pairWeight tags a b W ξ gap n =
      if (n : ℤ) % W = ξ % W then
        codeClassIndicator tags a n * codeClassIndicator tags b (n + gap) else 0 := by
  by_cases hp : (n : ℤ) % W = ξ % W <;>
    by_cases ha : (valuationCode tags n : ZMod (c ^ R)) = a <;>
    by_cases hb : (valuationCode tags (n + gap) : ZMod (c ^ R)) = b <;>
    simp [pairWeight, pairHolds, codeClassIndicator, hp, ha, hb]

theorem pairWeight_bound (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a b : (ZMod (c ^ R))ˣ) (W : ℕ) (ξ : ℤ) (gap n : ℕ) :
    ‖pairWeight tags a b W ξ gap n‖ ≤ 1 := by
  unfold pairWeight
  split_ifs <;> norm_num

def phaseMean (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a b : (ZMod (c ^ R))ˣ) (W : ℕ) (ξ : ℤ)
    (gap target : ℕ) (u θ : ℝ) : ℂ :=
  sourcesMean u (fun n => pairWeight tags a b W ξ gap n *
    ePhase (θ * (fullDefect gap target n)))

theorem continuous_phaseMean (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a b : (ZMod (c ^ R))ˣ) (W : ℕ) (ξ : ℤ) (gap target : ℕ) (u : ℝ) :
    Continuous (phaseMean tags a b W ξ gap target u) := by
  apply Continuous.div_const
  apply continuous_finset_sum
  intro n hn
  exact continuous_const.mul (continuous_ePhase.comp (continuous_id.mul continuous_const))

theorem fullDefect_cast (gap target n : ℕ) :
    fullDefect gap target n = ((omegaDifference n (n + gap) - target : ℤ) : ℝ) := by
  simp only [fullDefect, omegaDifference, Int.cast_sub, Int.cast_natCast]
  rfl

theorem phaseMean_eq_correlation (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a b : (ZMod (c ^ R))ˣ) (W : ℕ) (hW : 0 < W) (ξ : ℤ)
    (gap target : ℕ) (u θ : ℝ) :
    phaseMean tags a b W ξ gap target u θ = (1 / (W : ℂ)) *
      (ePhase (-θ * target) *
        normalizedCorrelation (codeMarkTest tags a (-θ)) (codeMarkTest tags b θ)
          W ξ 0 (gap : ℤ) u) := by
  have hW0 : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have hsum : (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
      pairWeight tags a b W ξ gap n * ePhase (θ * fullDefect gap target n)) =
      ePhase (-θ * target) *
        ∑ n ∈ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter
            (fun n : ℕ => (n : ℤ) % W = ξ % W),
          integerValuedExtension (codeMarkTest tags a (-θ)) ((n : ℤ) + 0) *
            integerValuedExtension (codeMarkTest tags b θ) ((n : ℤ) + gap) := by
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro n hn
    have hn0 : 0 < n := by have hh := (mem_Ioc.mp hn).1; omega
    have hng0 : 0 < n + gap := by omega
    rw [pairWeight_eq, fullDefect_cast]
    by_cases hp : (n : ℤ) % W = ξ % W
    · rw [if_pos hp, if_pos hp, add_zero, ← Nat.cast_add,
        integer_valued_extension_nat hn0, integer_valued_extension_nat hng0,
        quotient_phase_factorization]
      unfold codeMarkTest
      simp only [Int.cast_natCast]
      ring
    · simp only [if_neg hp, zero_mul, mul_zero]
  unfold phaseMean sourcesMean normalizedCorrelation
  rw [hsum]
  field_simp
  <;> ring

def fullSum (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a b : (ZMod (c ^ R))ˣ) (W : ℕ) (ξ : ℤ)
    (u : ℝ) (S : Finset ℕ) (gap : ℕ → ℕ) : ℂ :=
  ∑ q ∈ S, ∫ θ, phaseMean tags a b W ξ (gap q) q u θ ∂frequencyMass

theorem lowSum_eq_phaseMean (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a b : (ZMod (c ^ R))ˣ) (W : ℕ) (ξ : ℤ)
    {X : ℝ} (hL : 4 ≤ L₀ X) (u : ℝ) (S : Finset ℕ) (gap : ℕ → ℕ) :
    kernelSum X u S gap (fun q => pairWeight tags a b W ξ (gap q)) =
      ∑ q ∈ S, ∫ θ, (eta (L₀ X * θ) : ℂ) *
        phaseMean tags a b W ξ (gap q) q u θ ∂frequencyMass := by
  unfold kernelSum
  apply sum_congr rfl
  intro q hq
  unfold kernelMean phaseMean sourcesMean
  have hpoint (θ : ℝ) : (eta (L₀ X * θ) : ℂ) *
      ((∑ n ∈ LambertDigits.Arithmetic.Model.sample u, pairWeight tags a b W ξ (gap q) n *
        ePhase (θ * fullDefect (gap q) q n)) / (u : ℂ)) =
      (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, pairWeight tags a b W ξ (gap q) n *
        ((eta (L₀ X * θ) : ℂ) * ePhase (θ * fullDefect (gap q) q n))) / (u : ℂ) := by
    rw [← mul_div_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intro n hn
    ring
  simp_rw [hpoint]
  rw [integral_div, integral_finsetSum]
  · congr 1
    apply sum_congr rfl
    intro n hn
    rw [integral_const_mul]
    congr 1
    simpa only [frequencyMass, neg_div] using
      kernel_eq_setIntegral hL (fullDefect (gap q) q n)
  · intro n hn
    exact (continuous_const.mul ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
        (continuous_ePhase.comp (continuous_id.mul continuous_const)))).continuousOn.integrableOn_Icc

theorem highSum_eq_phaseMean (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a b : (ZMod (c ^ R))ˣ) (W : ℕ) (hW : 0 < W) (ξ : ℤ)
    (X u : ℝ) (S : Finset ℕ) (gap : ℕ → ℕ) :
    (1 / (W : ℂ)) * highSum (fun θ => codeMarkTest tags a (-θ))
      (codeMarkTest tags b) W ξ X u S gap =
      ∑ q ∈ S, ∫ θ, (highWeight X θ : ℂ) *
        phaseMean tags a b W ξ (gap q) q u θ ∂frequencyMass := by
  unfold highSum
  rw [mul_sum]
  apply sum_congr rfl
  intro q hq
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [phaseMean_eq_correlation tags a b W hW]
  unfold highFactor
  ring

theorem fullSum_eq_low_add_high (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a b : (ZMod (c ^ R))ˣ) (W : ℕ) (hW : 0 < W) (ξ : ℤ)
    {X : ℝ} (hL : 4 ≤ L₀ X) (u : ℝ) (S : Finset ℕ) (gap : ℕ → ℕ) :
    fullSum tags a b W ξ u S gap =
      kernelSum X u S gap (fun q => pairWeight tags a b W ξ (gap q)) +
        (1 / (W : ℂ)) * highSum (fun θ => codeMarkTest tags a (-θ))
          (codeMarkTest tags b) W ξ X u S gap := by
  rw [lowSum_eq_phaseMean tags a b W ξ hL, highSum_eq_phaseMean tags a b W hW,
    ← sum_add_distrib]
  unfold fullSum
  apply sum_congr rfl
  intro q hq
  have hl : Integrable (fun θ => (eta (L₀ X * θ) : ℂ) *
      phaseMean tags a b W ξ (gap q) q u θ) frequencyMass :=
    ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
        (continuous_phaseMean tags a b W ξ (gap q) q u)).continuousOn.integrableOn_Icc
  have hh : Integrable (fun θ => (highWeight X θ : ℂ) *
      phaseMean tags a b W ξ (gap q) q u θ) frequencyMass :=
    ((Complex.continuous_ofReal.comp (high_weight_continuous X)).mul
      (continuous_phaseMean tags a b W ξ (gap q) q u)).continuousOn.integrableOn_Icc
  rw [← integral_add hl hh]
  apply integral_congr_ae
  filter_upwards [] with θ
  simp only [highWeight, Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem binary_pairSources_fourier (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a b : (ZMod (c ^ R))ˣ) (W : ℕ) (ξ : ℤ)
    {t : ℕ} (ht : 0 < t) (q : ℕ) (u : ℝ) :
    (∫ θ, phaseMean tags a b W ξ (t * q) q u θ ∂frequencyMass) =
      (((LambertDigits.Arithmetic.Model.sample u).filter (fun n => pairHolds tags a b W ξ (t * q) n ∧
        proxyHeight 1 t (n + t * q) = proxyHeight 1 t n)).card : ℂ) / (u : ℂ) := by
  let S := (LambertDigits.Arithmetic.Model.sample u).filter (pairHolds tags a b W ξ (t * q))
  have hf := binary_collision_sources_fourier S ht q
  have hpoint (θ : ℝ) : (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
      pairWeight tags a b W ξ (t * q) n * ePhase (θ * fullDefect (t * q) q n)) =
      ∑ n ∈ S, ePhase (θ * ((omegaDifference n (n + t * q) - q : ℤ) : ℝ)) := by
    simp only [S, sum_filter, pairWeight, fullDefect_cast]
    apply sum_congr rfl
    intro n hn
    split_ifs <;> simp
  unfold phaseMean sourcesMean
  simp_rw [hpoint]
  rw [integral_div]
  congr 1
  rw [frequencyMass, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), ← hf]
  congr 1
  simp only [S, filter_filter, and_assoc]

#print axioms phaseMean_eq_correlation
#print axioms fullSum_eq_low_add_high
#print axioms binary_pairSources_fourier

end LambertDigits.Binary.ProxyFourier
