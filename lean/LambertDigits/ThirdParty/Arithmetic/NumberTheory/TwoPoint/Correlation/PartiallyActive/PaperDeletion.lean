/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperPrimeFamily
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualProhibitedDensity
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.ProhibitedCircuitBounds

/-! Adapted from `Correlation/FullPaddingDeletion.lean` and
`Bounds/ActualProhibitedDensity.lean` (OpenAI, Apache-2.0).
The numerical minimal witnesses use precisely the prime columns and
truncated padding pool; no extra witness class is inserted.
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical

/-- Paper: as:graph (Lemma E.9), the prescribed deletion density, uniformly
in the shift after the scale threshold. -/
theorem eventually_paperProhibitedDensity (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (h : ℕ) (hL : 1 ≤ L)
      (hlocal : ∀ p ∈ paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W
        (primeSupplyCount W L), ¬p ∣ h) (eligible : ℕ → ℕ → Prop),
      let data := paperTraceFamily h W L eligible hL hW hlocal
      let B := ⌊Real.exp L⌋₊
      let hB := paperTraceFamily_residue_bound h W L eligible hL hW hlocal
      (data.residueLaw B hB).probability (data.deletedEvent ⌊L ^ (1 / 10 : ℝ)⌋₊ B) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := by
  have hs := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually
    (eventually_ge_atTop 1)
  filter_upwards [eventually_prohibited_density 101 (by norm_num),
    eventually_paperPrimePoolMasses W hW, hs] with L hd hm hs
  intro h hL hlocal eligible
  let J := primeSupplyCount W L
  let M := ⌊100 * Real.log L⌋₊
  let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
  let data := paperTraceFamily h W L eligible hL hW hlocal
  let B := ⌊Real.exp L⌋₊
  let H := ⌈Real.exp (L ^ (199 / 200 : ℝ))⌉₊
  let hB := paperTraceFamily_residue_bound h W L eligible hL hW hlocal
  have hspos : 1 ≤ s := by
    apply (Nat.le_floor_iff (Real.rpow_nonneg (zero_le_one.trans hL) _)).mpr
    simpa only [Nat.cast_one] using hs
  have hsupper : (s : ℝ) ≤ L ^ (1 / 10 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hL) _)
  have hslots : ((s * (J + M) : ℕ) : ℝ) ≤ 101 * s * Real.log L := by
    have hb := mul_le_mul_of_nonneg_left (prime_trace_degree_budget W L hW hL).1
      (show (0 : ℝ) ≤ s by positivity)
    push_cast at hb ⊢
    nlinarith
  have hlo (p : ℕ) (hp : p ∈ data.P) : H ≤ p := by
    apply Nat.ceil_le.mpr
    exact (paperCenteredPrimePool_bounds (L ^ (199 / 200 : ℝ)) W L J
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW)
      (primeSupplyScale_endpoint W L (zero_lt_one.trans_le hW) hL) hp).1
  exact hd h s J M B H data hB hspos hsupper hslots hm.2.2.1 hm.2.2.2.2.1
    hm.2.2.2.2.2 (Nat.le_ceil _) (prime_trace_endpoints L hL).1
    (prime_trace_endpoints L hL).2.1 hlo

/-- Paper: as:graph (Lemma E.9), the numerical circuit recognizes exactly
positive minimal prohibited witnesses, including reversed subwords in minimality. -/
theorem paperProhibitedCircuit_correct (h : ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hlocal : ∀ p ∈ paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W
      (primeSupplyCount W L), ¬p ∣ h) (n : ℤ) :
    let data := paperTraceFamily h W L eligible hL hW hlocal
    let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
    (prohibitedCircuit data.pairs h s).eval
      (prohibitedInputAt data.pairs h s n) = true ↔
      ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n := by
  dsimp only
  exact prohibitedCircuit_correct _ _ _ _
    (paperTraceFamily h W L eligible hL hW hlocal).whole_squarefree

/-- Paper: as:graph (Lemma E.9), witness circuits have depth at most two,
which is stronger than the required depth-six bound. -/
theorem paperProhibitedCircuit_depth (h : ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hlocal : ∀ p ∈ paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W
      (primeSupplyCount W L), ¬p ∣ h) :
    (prohibitedCircuit (paperTraceFamily h W L eligible hL hW hlocal).pairs h
      ⌊L ^ (1 / 10 : ℝ)⌋₊).depth ≤ 2 := prohibitedCircuit_depth _ _ _

/-- Paper: as:graph (Lemma E.9), the prescribed exponential circuit-size bound
for every actual bin, without a tuple-degree cutoff. -/
theorem paperProhibitedCircuit_size (h : ℕ) (W L η : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 110 ≤ L) (hW : 1 ≤ W)
    (hlocal : ∀ p ∈ paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W
      (primeSupplyCount W L), ¬p ∣ h)
    (hη : 0 < η) (hηone : η ≤ 1)
    (he : ∀ d q, eligible d q → PaddingPairEligible L η d q) :
    let hLone : 1 ≤ L := by linarith
    let data := paperTraceFamily h W L eligible hLone hW hlocal
    ((prohibitedCircuit data.pairs h ⌊L ^ (1 / 10 : ℝ)⌋₊).size : ℝ) ≤
      Real.exp (L ^ (3 : ℕ)) := by
  have hLone : 1 ≤ L := by linarith
  dsimp only
  let J := primeSupplyCount W L
  let M := ⌊100 * Real.log L⌋₊
  let data := paperTraceFamily h W L eligible hLone hW hlocal
  have hJM : ((J + M : ℕ) : ℝ) ≤ L ^ 2 :=
    (prime_trace_degree_budget W L hW hLone).1.trans (by
      have hlog : Real.log L ≤ L :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      nlinarith)
  have hs : (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ L := by
    apply (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hLone) _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le hLone (show (1 / 10 : ℝ) ≤ 1 by norm_num)
  have hpairs : (data.pairs.card : ℝ) ≤ Real.exp (101 * L) :=
    paperPrimeFamily_pairs_card h J M (L ^ (199 / 200 : ℝ)) W L η eligible
      (Real.rpow_nonneg (zero_le_one.trans hLone) _) (zero_le_one.trans hW) hlocal
      hLone hη hηone he
  exact prohibitedCircuit_size_scale data.pairs h _ (J + M) L hL hs hJM hpairs
    data.whole_factor_card_le

#print axioms eventually_paperProhibitedDensity
#print axioms paperProhibitedCircuit_correct
#print axioms paperProhibitedCircuit_depth
#print axioms paperProhibitedCircuit_size

end LambertDigits.Correlation.Construction
