import LambertDigits.Pairs.Arithmetic.PairBoundary

/-! # A genuine relation's prefix limit determines its dyadic limit -/

noncomputable section
open Filter
open scoped Topology Classical

namespace LambertDigits.Pairs.Arithmetic

/-- Paper: cor:res-natural-conditional (Corollary 3.10). The exact
crossing partition transports a cumulative limit to the actual dyadic
source-pair count, for any relation and any real constant.
-/
theorem relationWindowLimitOfPrefix (R : ℕ → ℕ → Prop) {Γ : ℝ}
    (hN : Tendsto (fun x : ℝ => (relationPrefix R x : ℝ) / x)
      atTop (𝓝 Γ))
    (hcross : Tendsto (fun u : ℝ =>
      ((relationCrossing R ⌊u⌋₊ ⌊2*u⌋₊).card : ℝ) / u) atTop (𝓝 0)) :
    Tendsto (fun u : ℝ => (relationWindow R u : ℝ) / u) atTop (𝓝 Γ) := by
  have hdouble : Tendsto (fun u : ℝ =>
      (relationPrefix R (2*u) : ℝ) / (2*u)) atTop (𝓝 Γ) :=
    hN.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h := ((hdouble.const_mul 2).sub hN).sub hcross
  have hlim : Tendsto (fun u : ℝ =>
      2 * ((relationPrefix R (2*u) : ℝ) / (2*u)) -
        (relationPrefix R u : ℝ) / u -
        ((relationCrossing R ⌊u⌋₊ ⌊2*u⌋₊).card : ℝ) / u)
      atTop (𝓝 Γ) := by
    convert h using 1 <;> ring
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hs : (relationPrefix R (2*u) : ℝ) =
      (relationPrefix R u : ℝ) + (relationWindow R u : ℝ) +
        ((relationCrossing R ⌊u⌋₊ ⌊2*u⌋₊).card : ℝ) := by
    exact_mod_cast relationDyadicDecomposition R hu.le
  calc
    _ = ((relationPrefix R (2*u) : ℝ) - (relationPrefix R u : ℝ) -
        ((relationCrossing R ⌊u⌋₊ ⌊2*u⌋₊).card : ℝ)) / u := by
      field_simp [hu.ne'] <;> ring
    _ = _ := by rw [hs]; congr 1; ring

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.relationWindowLimitOfPrefix
