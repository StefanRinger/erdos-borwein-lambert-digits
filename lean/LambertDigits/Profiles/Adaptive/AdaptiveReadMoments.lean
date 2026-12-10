import LambertDigits.Profiles.Adaptive.AdaptiveReadSource
import LambertDigits.Profiles.Adaptive.AdaptiveMomentFirst

/-! # Both finite moments on the actual adaptive ceiling-read source -/
noncomputable section
open Filter Finset Real
open scoped Classical BigOperators Topology
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages PositiveSource LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Foundations.Entropy
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the actual window read is bounded by either full arithmetic count.
-/
theorem readCounterLe {f : ℕ → ℕ} (hf : IsFactorCount f)
    {s : ℕ → ℝ} {Y : ℝ} {d j : ℕ} (hd : 0 < d) (hdD : d ≤ dilation s Y)
    (hP : ∀ p ∈ primeWindow s Y, dilation s Y < p) {n : ℤ}
    (hn : 0 < readCeilingPosition d j n) :
    readCounter s Y d j n ≤ f (readNumber d j n) := by
  rw [readCounter, primeDivisorCountSmallFactor _ (primeWindowPrime s Y) hd hdD hP]
  exact primeDivisorCountLeFactorCount hf _ (primeWindowPrime s Y) _
    (Int.natAbs_ne_zero.mpr hn.ne')

/-- Paper: prop:positive (Proposition F.32), the read count and its genuine remainder reconstruct f exactly.
-/
theorem readCounterAddRemainder {f : ℕ → ℕ} (hf : IsFactorCount f)
    {s : ℕ → ℝ} {Y : ℝ} {d j : ℕ} (hd : 0 < d) (hdD : d ≤ dilation s Y)
    (hP : ∀ p ∈ primeWindow s Y, dilation s Y < p) {n : ℤ}
    (hn : 0 < readCeilingPosition d j n) :
    readCounter s Y d j n + readRemainder f s Y d j n = f (readNumber d j n) :=
  Nat.add_sub_of_le (readCounterLe hf hd hdD hP hn)

/-- Paper: prop:positive (Proposition F.32), the real adaptive remainder is bounded by the previously controlled base-window remainder.
-/
theorem readRemainderLeBase {s : ℕ → ℝ} {Y : ℝ} (hY : 0 < Y)
    (f : ℕ → ℕ) {d j : ℕ} (hd : 0 < d) (hdD : d ≤ dilation s Y)
    (hP : ∀ p ∈ primeWindow s Y, dilation s Y < p) (n : ℤ) :
    readRemainder f s Y d j n ≤ primeRemainder f (Window.primeWindow Y) (readNumber d j n) := by
  have hcount : primeDivisorCount (Window.primeWindow Y) (readNumber d j n) ≤
      primeDivisorCount (primeWindow s Y) (readNumber d j n) :=
    card_le_card (filter_subset_filter _ (basePrimeWindowSubset s hY))
  rw [readRemainder, readCounter,
    primeDivisorCountSmallFactor _ (primeWindowPrime s Y) hd hdD hP, primeRemainder]
  omega

/-- Paper: prop:positive (Proposition F.32), the actual adaptive read has the finite quadratic remainder moment.
-/
theorem readRemainderSecondMomentFinite {s : ℕ → ℝ} {Y : ℝ} (hY : 1 ≤ Y)
    (hN : 2 * (frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {d j : ℕ}
    (hd : 0 < d) (hdD : d ≤ dilation s Y)
    (hhalf : (dilation s Y : ℝ) / 2 < (d : ℝ)) (hj : (j : ℝ) + 1 ≤ Y)
    (hP : ∀ p ∈ primeWindow s Y, dilation s Y < p)
    (hXx : (⌊5 * Y⌋₊ : ℝ) < (Y ^ (1 / 3 : ℝ)) ^ 4) :
    (readSample s Y hN).mean (fun an => (readRemainder f s Y d j an.2 : ℝ) ^ 2) ≤
      3 * (10 * (primeSubsetMass (Window.omittedPrimes Y) ^ 2 +
        3 * primeSubsetMass (Window.omittedPrimes Y) + 6) + 9 + 10 * (16 * exp 9)) := by
  obtain ⟨hX, hm, hmass⟩ := readPointMasses hY hN hd hdD hhalf hj
  have hO : ∀ p ∈ Window.omittedPrimes Y, p.Prime := by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
  have hcard : ((Window.omittedPrimes Y).card : ℝ) ^ 2 ≤ (⌊5 * Y⌋₊ : ℝ) := by
    exact_mod_cast Window.omittedPrimesCardSquaredBound hY
  apply remainderSecondMomentUnderPointMasses (readSample s Y hN)
    (fun an => readCeilingPosition d j an.2) (fun an => readRemainder f s Y d j an.2)
    (Window.omittedPrimes Y) hO ⌊5 * Y⌋₊ hX hcard 10 (by norm_num) hm (fun k _ => hmass k)
  intro an han
  have hb := mem_Ico.mp (hm an han)
  have hpos : 0 < readCeilingPosition d j an.2 := by omega
  have hcast : ((readNumber d j an.2 : ℕ) : ℤ) = readCeilingPosition d j an.2 :=
    Int.natAbs_of_nonneg hpos.le
  have hnat : 0 < readNumber d j an.2 := Int.natAbs_pos.mpr hpos.ne'
  have hmX : readNumber d j an.2 ≤ ⌊5 * Y⌋₊ := by omega
  have hsize : (readNumber d j an.2 : ℝ) < (Y ^ (1 / 3 : ℝ)) ^ 4 :=
    (by exact_mod_cast hmX : (readNumber d j an.2 : ℝ) ≤ (⌊5 * Y⌋₊ : ℝ)).trans_lt hXx
  have hbase := primeRemainderBound hf (Window.primeWindow Y)
    (fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2) _ hnat
    (one_le_rpow hY (by norm_num : (0 : ℝ) ≤ 1 / 3)) hsize
  have hle : (readRemainder f s Y d j an.2 : ℝ) ≤
      (primeRemainder f (Window.primeWindow Y) (readNumber d j an.2) : ℝ) := by
    exact_mod_cast readRemainderLeBase (by linarith : 0 < Y) f hd hdD hP an.2
  rw [hcast] at hbase
  exact hle.trans (by simpa only [Window.omittedPrimes, readNumber] using hbase)

/-- Paper: prop:positive (Proposition F.32), the first f(m)+Z moment on exactly the same actual read source.
-/
theorem readCountPairFirstMomentFinite {s : ℕ → ℝ} {Y : ℝ} (hY : 1 ≤ Y)
    (hN : 2 * (frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {d j : ℕ}
    (hd : 0 < d) (hdD : d ≤ dilation s Y)
    (hhalf : (dilation s Y : ℝ) / 2 < (d : ℝ)) (hj : (j : ℝ) + 1 ≤ Y)
    (hP : ∀ p ∈ primeWindow s Y, dilation s Y < p) :
    (readSample s Y hN).mean (fun an =>
      (f (readNumber d j an.2) : ℝ) + (readCounter s Y d j an.2 : ℝ)) ≤
      20 * (primeReciprocalMass (⌊5 * Y⌋₊ : ℝ) + 1 + 16 * exp 9) := by
  obtain ⟨hX, hm, hmass⟩ := readPointMasses hY hN hd hdD hhalf hj
  have hraw := countPairFirstMomentUnderPointMasses (readSample s Y hN)
    (fun an => readCeilingPosition d j an.2) hf (fun an => readCounter s Y d j an.2)
    ⌊5 * Y⌋₊ hX 10 (by norm_num) hm (fun k _ => hmass k) (by
      intro an han
      exact readCounterLe hf hd hdD hP (by have := (mem_Ico.mp (hm an han)).1; omega))
  simpa only [readNumber, show (2 : ℝ) * 10 = 20 by norm_num] using hraw

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.readRemainderSecondMomentFinite
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.readCountPairFirstMomentFinite
