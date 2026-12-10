import LambertDigits.Pisot.Transfer.ActiveRemainderSource
import LambertDigits.Pisot.Twist.KernelLiftArithmetic
import LambertDigits.Pisot.Twist.KernelLiftEntropy

/-!
# The remainder record with a single additional residue digit

On the same coupled source, the existing finite remainder record is
extended by the digit of the lift modulo `k₀ Q`. The additional digit
costs at most `log₂ k₀` bits, regardless of any coupling. Under the
existing normalization by the number of dilations times the block
length, this constant additional budget also vanishes.
-/

noncomputable section
open Finset Filter LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Twist

set_option backward.isDefEq.respectTransparency false

def twistRestCode (k₀ : ℕ) (hk : 0 < k₀) (f : ℕ → ℤ) (c Y : ℝ) :
    SourcesCode (Fin k₀ × (↥(activeShifts f c Y) → ℤ)) := by
  letI : Nonempty (Fin k₀) := ⟨⟨0, hk⟩⟩
  exact natSourcesCode _

def twistWNat (k₀ : ℕ) (hk : 0 < k₀) (f : ℕ → ℤ) (C c Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) (ω : ℕ) : ℕ :=
  (twistRestCode k₀ hk f c Y).code
    (sourceLiftDigit k₀ hk (frameworkModulus (activeD f Y))
      (activeRemainderSource f C c Y s ω),
     activeRemainderRecord f c Y s (activeRemainderSource f C c Y s ω))

def twistRestAlphabet (k₀ : ℕ) (hk : 0 < k₀) (f : ℕ → ℤ) (c Y : ℝ) : Finset ℕ :=
  Finset.univ.biUnion fun s : Fin (frameworkModulus (activeD f Y)) =>
    (insert 0 (probe (activeN f Y) (frameworkModulus (activeD f Y)) s)).image
      (fun n => (twistRestCode k₀ hk f c Y).code
        (sourceLiftDigit k₀ hk (frameworkModulus (activeD f Y)) n,
         activeRemainderRecord f c Y s n))

theorem twistWNat_mem (k₀ : ℕ) (hk : 0 < k₀) (f : ℕ → ℤ) (C c Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) (ω : ℕ) :
    twistWNat k₀ hk f C c Y s ω ∈ twistRestAlphabet k₀ hk f c Y := by
  apply mem_biUnion.mpr
  refine ⟨s, mem_univ _, mem_image.mpr ⟨activeRemainderSource f C c Y s ω, ?_, rfl⟩⟩
  unfold activeRemainderSource
  split_ifs with h
  · exact mem_insert_of_mem h
  · exact mem_insert_self _ _

theorem twist_w_nat_decode_at_source {k₀ : ℕ} (hk : 0 < k₀)
    {f : ℕ → ℤ} {C c Y : ℝ}
    {s : Fin (frameworkModulus (activeD f Y))} {ω : ℕ}
    (hω : activeSourceNat f C c Y s ω ∈
      probe (activeN f Y) (frameworkModulus (activeD f Y)) s) :
    (twistRestCode k₀ hk f c Y).decode (twistWNat k₀ hk f C c Y s ω) =
      (sourceLiftDigit k₀ hk (frameworkModulus (activeD f Y))
         (activeSourceNat f C c Y s ω),
       activeRemainderRecord f c Y s (activeSourceNat f C c Y s ω)) := by
  simp only [twistWNat, activeRemainderSource, if_pos hω,
    LambertDigits.Examples.Poisson.sources_code_decode_code]

/-- The coded entropy equals the joint entropy on the original arithmetic
sample, with no change to the source law. -/
theorem twist_w_nat_entropy_eq (k₀ : ℕ) (hk : 0 < k₀)
    {f : ℕ → ℤ} {C c Y : ℝ}
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (s : Fin (frameworkModulus (activeD f Y)))
    (hK : Nonempty (activeCoupling f C c hbound Y s))
    (hS : (probe (activeN f Y) (frameworkModulus (activeD f Y)) s).Nonempty) :
    discreteEntropyBit (activeMassNat f C c hbound Y s)
        (twistWNat k₀ hk f C c Y s) =
      (activeAPSample (activeN f Y) (frameworkModulus (activeD f Y)) s hS).H
        (fun n => (sourceLiftDigit k₀ hk (frameworkModulus (activeD f Y)) n,
          activeRemainderRecord f c Y s n)) := by
  let S := activeAPSample (activeN f Y) (frameworkModulus (activeD f Y)) s hS
  let R (n : ℕ) :=
    (sourceLiftDigit k₀ hk (frameworkModulus (activeD f Y)) n,
      activeRemainderRecord f c Y s n)
  let U (n : ℕ) : ℕ := (twistRestCode k₀ hk f c Y).code
    (R (if n ∈ probe (activeN f Y) (frameworkModulus (activeD f Y)) s then n else 0))
  have hsource : imageMass (activeMassNat f C c hbound Y s) (activeSourceNat f C c Y s) =
      samplesMass S := by
    rw [active_source_nat_uniform f C c hbound Y s hK, ← LambertDigits.Examples.Poisson.sieve_sample_eq_framework_sample,
      uniform_mass_eq_sample _ hS]
    rfl
  have hW : discreteEntropyBit (activeMassNat f C c hbound Y s)
      (twistWNat k₀ hk f C c Y s) = S.H U := by
    change discreteEntropyBit (activeMassNat f C c hbound Y s)
      (fun ω => U (activeSourceNat f C c Y s ω)) = _
    exact LambertDigits.Examples.Poisson.discrete_entropy_bit_source_law
      (active_mass_nat_has_sum f C c hbound Y s).summable
      (activeSourceNat f C c Y s) S hsource U
  rw [hW]
  change S.H U = S.H R
  apply le_antisymm
  · apply S.H_le_of_determined U R
    intro n hn m hm heq
    have hnS : n ∈ probe (activeN f Y) (frameworkModulus (activeD f Y)) s := hn
    have hmS : m ∈ probe (activeN f Y) (frameworkModulus (activeD f Y)) s := hm
    simpa only [U, if_pos hmS, if_pos hnS] using
      congrArg (twistRestCode k₀ hk f c Y).code heq
  · apply S.H_le_of_determined R U
    intro n hn m hm heq
    have hnS : n ∈ probe (activeN f Y) (frameworkModulus (activeD f Y)) s := hn
    have hmS : m ∈ probe (activeN f Y) (frameworkModulus (activeD f Y)) s := hm
    exact (twistRestCode k₀ hk f c Y).leftInverse.injective
      (by simpa only [U, if_pos hmS, if_pos hnS] using heq)

theorem twist_w_nat_entropy_le (k₀ : ℕ) (hk : 0 < k₀)
    {f : ℕ → ℤ} {C c Y : ℝ}
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (s : Fin (frameworkModulus (activeD f Y)))
    (hK : Nonempty (activeCoupling f C c hbound Y s))
    (hS : (probe (activeN f Y) (frameworkModulus (activeD f Y)) s).Nonempty) :
    discreteEntropyBit (activeMassNat f C c hbound Y s)
        (twistWNat k₀ hk f C c Y s) ≤
      discreteEntropyBit (activeMassNat f C c hbound Y s)
        (activeWNat f C c Y s) + Real.logb 2 (k₀ : ℝ) := by
  rw [twist_w_nat_entropy_eq k₀ hk hbound s hK hS,
    active_w_nat_entropy_eq hbound s hK hS]
  exact entropy_fin_lift _ _ _

def twistMeanRemainderEntropy (k₀ : ℕ) (hk : 0 < k₀) (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ) : ℝ :=
  (∑ s : Fin (frameworkModulus (activeD f Y)),
    discreteEntropyBit (activeMassNat f C c hbound Y s)
      (twistWNat k₀ hk f C c Y s)) / (frameworkModulus (activeD f Y) : ℝ)

theorem twist_mean_remainder_entropy_nonneg (k₀ : ℕ) (hk : 0 < k₀)
    (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ) :
    0 ≤ twistMeanRemainderEntropy k₀ hk f C c hbound Y := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro s _
  exact discrete_entropy_bit_nonneg (active_mass_nat_nonneg f C c hbound Y s)
    (active_mass_nat_has_sum f C c hbound Y s)
    (twistWNat k₀ hk f C c Y s) (twistRestAlphabet k₀ hk f c Y)
    (twistWNat_mem k₀ hk f C c Y s)

theorem twist_mean_remainder_entropy_le (k₀ : ℕ) (hk : 0 < k₀)
    {f : ℕ → ℤ} {C c Y : ℝ}
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hK : ∀ s : Fin (frameworkModulus (activeD f Y)),
      Nonempty (activeCoupling f C c hbound Y s))
    (hS : ∀ s : Fin (frameworkModulus (activeD f Y)),
      (probe (activeN f Y) (frameworkModulus (activeD f Y)) s).Nonempty) :
    twistMeanRemainderEntropy k₀ hk f C c hbound Y ≤
      activeMeanRemainderEntropy f C c hbound Y + Real.logb 2 (k₀ : ℝ) := by
  have hQ : (frameworkModulus (activeD f Y) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (framework_modulus_pos _).ne'
  unfold twistMeanRemainderEntropy activeMeanRemainderEntropy
  calc
    _ ≤ (∑ s : Fin (frameworkModulus (activeD f Y)),
        (discreteEntropyBit (activeMassNat f C c hbound Y s) (activeWNat f C c Y s) +
          Real.logb 2 (k₀ : ℝ))) / (frameworkModulus (activeD f Y) : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact sum_le_sum fun s _ => twist_w_nat_entropy_le k₀ hk hbound s (hK s) (hS s)
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hQ]

theorem eventually_twist_mean_remainder_entropy_le (k₀ : ℕ) (hk : 0 < k₀)
    {f : ℕ → ℤ} {C c : ℝ} (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, twistMeanRemainderEntropy k₀ hk f C c hbound Y ≤
      activeMeanRemainderEntropy f C c hbound Y + Real.logb 2 (k₀ : ℝ) := by
  filter_upwards [eventually_active_model hc hbound hdiv,
    eventually_four_active_modulus_le hdiv] with Y hK hsize
  have hQN : (frameworkModulus (activeD f Y) : ℝ) ≤ activeN f Y := by
    linarith [Nat.cast_nonneg (α := ℝ) (frameworkModulus (activeD f Y))]
  apply twist_mean_remainder_entropy_le k₀ hk hbound hK
  intro s
  exact initial_class_nonempty_sharp (activeN f Y) (frameworkModulus (activeD f Y)) s.val
    (framework_modulus_pos _) hQN

theorem twist_mean_remainder_entropy_tendsto (k₀ : ℕ) (hk : 0 < k₀)
    {f : ℕ → ℤ} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => twistMeanRemainderEntropy k₀ hk f C c hbound Y /
      (((dilations (activeD f Y)).card : ℝ) * (activeEll f Y : ℝ)))
      atTop (𝓝 0) := by
  have hell : Tendsto (fun Y => (activeEll f Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (active_ell_tendsto hdiv)
  have hden : Tendsto (fun Y =>
      ((dilations (activeD f Y)).card : ℝ) * (activeEll f Y : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ hell
    intro Y
    have hM : (1 : ℝ) ≤ (dilations (activeD f Y)).card := by
      exact_mod_cast Nat.succ_le_of_lt (dilations_card_pos (active_d_pos f Y))
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) hM
  have hlog : Tendsto (fun Y => Real.logb 2 (k₀ : ℝ) /
      (((dilations (activeD f Y)).card : ℝ) * (activeEll f Y : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hmajor := (active_mean_remainder_entropy_tendsto hC hc hbound hdiv).add hlog
  simp only [add_zero] at hmajor
  apply squeeze_zero' _ _ hmajor
  · exact Eventually.of_forall fun Y => div_nonneg
      (twist_mean_remainder_entropy_nonneg k₀ hk f C c hbound Y)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [eventually_twist_mean_remainder_entropy_le k₀ hk hc hbound hdiv] with Y hY
    rw [← add_div]
    exact div_le_div_of_nonneg_right hY (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.twist_w_nat_decode_at_source
#print axioms LambertDigits.Pisot.Twist.twist_w_nat_entropy_eq
#print axioms LambertDigits.Pisot.Twist.twist_mean_remainder_entropy_le
#print axioms LambertDigits.Pisot.Twist.twist_mean_remainder_entropy_tendsto
