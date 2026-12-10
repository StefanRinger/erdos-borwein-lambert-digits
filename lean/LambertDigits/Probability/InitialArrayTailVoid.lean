import LambertDigits.Probability.InitialArrayTailBasis

/-!
# Void limits after removing a finite initial segment

The contract Integrable K_n ∧ 0<J_n is required only eventually.
All quantitative limit assumptions remain on the original array.
The fixed-B limit is still taken before the limit B→∞.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical Topology
open Filter Finset Asymptotics MeasureTheory
namespace LambertDigits.Probability
section Arrays
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {J k I c mStar : ℕ → ℕ}
  (F : ∀ n, MeasurableReadField (Ω n) (J n) (k n))
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {m : ∀ n, Ω n → Fin (k n) → ℕ}
  (G : ∀ n s, Geometry ((F n).field s) (I n) (c n) (mStar n) (fun _ => m n s))
  (hTail : ∀ᶠ n in atTop, Integrable (fun s => ((F n).field s).K ()) (μ n) ∧ 0 < J n)
include G hTail

/-- First the array index at fixed B, with no assumptions on finitely many initial terms. -/
theorem initial_array_void_fixed_b_tail (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / J n) atTop (𝓝 0))
    (hb : limsup (fun n => (F n).bMean (μ n)) atTop ≤ lam)
    (B : ℝ) (hB : 4 < B) (halpha : 1 / 2 < 1 - lam / Real.log B) :
    Real.exp (-(lam + binaryEntropy (1 - lam / Real.log B)) /
      (1 - lam / Real.log B)) ≤ liminf (fun n => (F n).emptyMean (μ n)) atTop := by
  obtain ⟨N, hN⟩ := initial_array_tail_start hTail
  have hs := tendsto_add_atTop_nat N
  have hb' : limsup (fun n => (F (n + N)).bMean (μ (n + N))) atTop ≤ lam := by
    simpa only [limsup_nat_add (fun n => (F n).bMean (μ n)) N] using hb
  have ht := initial_array_void_fixed_b
    (fun n => F (n + N)) (fun n => μ (n + N)) (fun n => G (n + N))
    (fun n => (hN n).1) (fun n => (hN n).2) lam
    (hI.comp_tendsto hs) (hK.comp hs) (hS2.comp hs) hb' B hB halpha
  simpa only [liminf_nat_add (fun n => (F n).emptyMean (μ n)) N] using ht

/-- Proposition with an eventually integrable budget and eventually J>0.
The second limit B→∞ follows only after the fixed-B array limit.
-/
theorem initial_array_void_liminf_tail (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / J n) atTop (𝓝 0))
    (hb : limsup (fun n => (F n).bMean (μ n)) atTop ≤ lam) :
    Real.exp (-lam) ≤ liminf (fun n => (F n).emptyMean (μ n)) atTop := by
  obtain ⟨N, hN⟩ := initial_array_tail_start hTail
  have hs := tendsto_add_atTop_nat N
  have hb' : limsup (fun n => (F (n + N)).bMean (μ (n + N))) atTop ≤ lam := by
    simpa only [limsup_nat_add (fun n => (F n).bMean (μ n)) N] using hb
  have ht := initial_array_void_liminf
    (fun n => F (n + N)) (fun n => μ (n + N)) (fun n => G (n + N))
    (fun n => (hN n).1) (fun n => (hN n).2) lam
    (hI.comp_tendsto hs) (hK.comp hs) (hS2.comp hs) hb'
  simpa only [liminf_nat_add (fun n => (F n).emptyMean (μ n)) N] using ht

/-- Convergence of the original mean intensity remains a special case. -/
theorem initial_array_void_of_tendsto_tail (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / J n) atTop (𝓝 0))
    (hb : Tendsto (fun n => (F n).bMean (μ n)) atTop (𝓝 lam)) :
    Real.exp (-lam) ≤ liminf (fun n => (F n).emptyMean (μ n)) atTop :=
  initial_array_void_liminf_tail F μ G hTail lam hI hK hS2 hb.limsup_eq.le

/-- Both little-o assumptions remain independent and unchanged. -/
theorem initial_array_void_liminf_little_o_tail (lam : ℝ)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : (fun n => (c n : ℝ) * (F n).kMean (μ n)) =o[atTop] (fun n => (J n : ℝ)))
    (hS2 : (fun n => (F n).s2Mean (μ n)) =o[atTop] (fun n => (J n : ℝ)))
    (hb : limsup (fun n => (F n).bMean (μ n)) atTop ≤ lam) :
    Real.exp (-lam) ≤ liminf (fun n => (F n).emptyMean (μ n)) atTop := by
  have hJ := hTail.mono (fun _ hn => hn.2)
  exact initial_array_void_liminf_tail F μ G hTail lam hI
    (initial_array_quotient_zero_of_little_o hJ hK)
    (initial_array_quotient_zero_of_little_o hJ hS2) hb

end Arrays
#print axioms initial_array_void_fixed_b_tail
#print axioms initial_array_void_liminf_tail
#print axioms initial_array_void_liminf_little_o_tail
end LambertDigits.Probability
