import LambertDigits.Pairs.FixedGap.SquareFreeAPFinite

/-! # A positive two-site squarefree mass in each permitted progression -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Averages LambertDigits.Profiles.Adaptive LambertDigits.Profiles.Adaptive.Adaptive LambertDigits.Foundations.Entropy

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), squarefreeness at both
sites outside the two fixed primes used for the positive τ pattern. -/
def squareFreePairOutsideTwoThree (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 4 < p → ¬p^2 ∣ n ∧ ¬p^2 ∣ n+1

/-- Paper: cor:single-gap (Corollary 4.7), the actual finite prime
range containing every bad square on the same real dyadic source. -/
def pairSquarePrimes (N : ℝ) : Finset ℕ :=
  (⌊sqrt (2*N+1)⌋₊).primesLE.filter (fun p => 4 < p)

/-- Paper: cor:single-gap (Corollary 4.7), every bad large square
belongs to the true finite square-root range, including the shifted endpoint. -/
theorem pairSquareCover {N : ℝ} (hN : 0 ≤ N) {n : ℕ}
    (hn : n ∈ Ioc ⌊N⌋₊ ⌊2*N⌋₊) (hbad : ¬squareFreePairOutsideTwoThree n) :
    ∃ p ∈ pairSquarePrimes N, p^2 ∣ n ∨ p^2 ∣ n+1 := by
  unfold squareFreePairOutsideTwoThree at hbad
  push_neg at hbad
  obtain ⟨p, hp, hp4, hd⟩ := hbad
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1
  have hnR : (n : ℝ) ≤ 2*N :=
    (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (Nat.floor_le (by positivity))
  have hdiv : p^2 ∣ n ∨ p^2 ∣ n+1 := by tauto
  have hsq : (p : ℝ)^2 ≤ 2*N+1 := by
    rcases hdiv with h | h
    · have h' : (p : ℝ)^2 ≤ n := by exact_mod_cast Nat.le_of_dvd hn0 h
      linarith
    · have h' : (p : ℝ)^2 ≤ (n+1 : ℕ) := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < n+1) h
      push_cast at h'
      linarith
  have hpK : p ≤ ⌊sqrt (2*N+1)⌋₊ :=
    Nat.le_floor ((le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr hsq)
  exact ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpK,hp⟩,hp4⟩, hdiv⟩

/-- Paper: cor:single-gap (Corollary 4.7), the full good squarefree
pair has a concrete positive lower mass, up to the exact square-root rounding error. -/
theorem progressionSquareFreeBound {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2*(Q : ℝ) ≤ N) (s : Fin Q)
    (hcop : ∀ p : ℕ, p.Prime → 4 < p → Nat.Coprime Q p) :
    1/2-4*(Q : ℝ)*sqrt (2*N+1)/N ≤
      sampleEvent (naturalAPSample N Q s hQ hN) squareFreePairOutsideTwoThree := by
  let S := naturalAPSample N Q s hQ hN
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNp : 0 < N := by linarith
  have hcover : sampleEvent S (fun n => ¬squareFreePairOutsideTwoThree n) ≤
      sampleEvent S (fun n => ∃ p ∈ pairSquarePrimes N, p^2 ∣ n ∨ p^2 ∣ n+1) := by
    apply sampleEventMono
    intro n hn hbad
    change n ∈ residueClassesSample N Q s at hn
    exact pairSquareCover hNp.le (mem_filter.mp hn).1 hbad
  have hbound := progressionSquareUnionBound hQ hN s (pairSquarePrimes N)
    (fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos)
    (fun p hp => hcop p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2 (mem_filter.mp hp).2)
  have hcard : ((pairSquarePrimes N).card : ℝ) ≤ sqrt (2*N+1) := by
    have hc : (pairSquarePrimes N).card ≤ ⌊sqrt (2*N+1)⌋₊ :=
      (card_filter_le _ _).trans (LambertDigits.Resonance.ZeroBlocks.primesLE_card_le _)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  have htail := primeSquareTailBudget ⌊sqrt (2*N+1)⌋₊
  change 2*(∑ p ∈ pairSquarePrimes N, (1 : ℝ)/(p : ℝ)^2) ≤ 1/2 at htail
  have hr : 4*(Q : ℝ)*((pairSquarePrimes N).card : ℝ)/N ≤
      4*(Q : ℝ)*sqrt (2*N+1)/N :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) hNp.le
  rw [sampleEventComplement] at hcover
  linarith

/-- Paper: cor:single-gap (Corollary 4.7), every progression whose
modulus has no prime factor at least five retains at least one quarter
of its own mass in genuine squarefree pairs, eventually at every real scale. -/
theorem progressionSquareFreeEventually (Q : ℕ) (hQ : 0 < Q) (s : Fin Q)
    (hcop : ∀ p : ℕ, p.Prime → 4 < p → Nat.Coprime Q p) :
    ∀ᶠ N : ℝ in atTop, ∀ hN : 2*(Q : ℝ) ≤ N,
      (1/4 : ℝ) ≤ sampleEvent (naturalAPSample N Q s hQ hN) squareFreePairOutsideTwoThree := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((16*(Q : ℝ)*sqrt 3)^2)] with N hN1 hlarge
  intro hN
  have hNp : 0 < N := by linarith
  have hroot : 16*(Q : ℝ)*sqrt 3 ≤ sqrt N := le_sqrt_of_sq_le hlarge
  have hs : sqrt (2*N+1) ≤ sqrt 3*sqrt N := by
    rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact sqrt_le_sqrt (by linarith)
  have hsq := sq_sqrt hNp.le
  have hnroot := sqrt_nonneg N
  have hround : 4*(Q : ℝ)*sqrt (2*N+1)/N ≤ 1/4 := by
    apply (div_le_iff₀ hNp).mpr
    have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4*(Q : ℝ))
    have ht := mul_le_mul_of_nonneg_right hroot hnroot
    nlinarith
  exact (by linarith : (1/4 : ℝ) ≤ 1/2-4*(Q : ℝ)*sqrt (2*N+1)/N).trans
    (progressionSquareFreeBound hQ hN s hcop)

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.progressionSquareFreeEventually
