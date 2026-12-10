import LambertDigits.Pisot.Rates.RadixRate
import LambertDigits.Pisot.Rates.LogLogTransfer
import LambertDigits.Pisot.Transfer.LambertIdentity
import LambertDigits.Resonance.ZeroBlocks.Coefficients

/-! # The Pisot rate at the original radix point

`thm:rate-pisot`: the asymptotic statements, including a common
threshold, arbitrary normalizing powers, and the iterated-logarithm
specializations. The separate algorithmic effectiveness assertion is
not part of these heads.
-/

noncomputable section
open Filter Real LambertDigits.Pisot.Geometry LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Pisot LambertDigits.Pisot.Rates
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits

/-- `thm:rate-pisot`: the literal dyadic frequency after the original
radix point, with the printed absolute-value convention.
-/
abbrev dyadicRadixWordFrequency (β x : ℝ) (r : ℕ) (Y : ℝ)
    (w : Fin r → ℕ) : ℝ := wordFrequency (radixDigit β x) r Y w

/-- `thm:rate-pisot`: starts `0,...,N-1` after the original radix
point, with words allowed to extend past the final start.
-/
abbrev prefixRadixWordFrequency (β x : ℝ) (r N : ℕ)
    (w : Fin r → ℕ) : ℝ := prefixWordFrequency (radixDigit β x) r N w

/-- `thm:rate-pisot`: the exact triple- and fourth-logarithm rate.
-/
abbrev pisotIteratedLogRate (N : ℝ) : ℝ := pisotTripleLogRate N

/-- `thm:rate-pisot`: the expanded iterated-logarithm expression.
-/
theorem pisot_iterated_log_rate_eq (N : ℝ) :
    pisotIteratedLogRate N =
      (log (log (log N))) ^ (-wordExponent) *
        (log (log (log (log N)))) ^ (2 / 3 : ℝ) := rfl

/-- `thm:rate-pisot`: the main dyadic and prefix estimates share one
threshold, simultaneously for every permitted normalizing exponent.
All positive word lengths and all natural-valued words are covered.
-/
theorem pisot_word_rate_has_common_threshold {a : ℕ} {β : ℝ}
    (hβ : IsPisot β) (hq : 2 ≤ pisotDegree β) (d : MStarDataDiv a)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    ∃ C Y₀ : ℝ, 0 < C ∧ 3 ≤ Y₀ ∧
      ∀ M : ℕ, |betaSeries β g| < β ^ M →
      (∀ Y : ℝ, Y₀ ≤ Y → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |wordFrequency (fun n => greedyDigit β (|betaSeries β g| / β ^ M)
            (n + M)) r Y w - (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (log (activeMass d.P₀ Y))) ∧
      (∀ N : ℕ, Y₀ ^ 2 ≤ (N : ℝ) → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |prefixWordFrequency (fun n => greedyDigit β (|betaSeries β g| / β ^ M)
            (n + M)) r N w - (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (log (activeMass d.P₀ N - 1)) + 5 / sqrt N) := by
  have he : betaSeries β g = betaSeries β d.coeff := by
    unfold betaSeries
    apply tsum_congr
    intro n
    rw [hg n n.pos]
  simpa only [he, activeNu, MStarDataDiv.activeScale, prefixNu] using
    common_threshold_radix_pisot_word_rate d hβ hq

/-- `thm:rate-pisot`: the printed extended coefficient class.
The witness retains the actual active prime set and every positive
coefficient of the specified series.
-/
theorem pisot_word_rate {a : ℕ} {β : ℝ}
    (hβ : IsPisot β) (hq : 2 ≤ pisotDegree β)
    {g : ℕ → ℤ} (hg : IsMStarDiv a g) :
    ∃ d : MStarDataDiv a, (∀ n : ℕ, 0 < n → g n = d.coeff n) ∧
      ∃ C Y₀ : ℝ, 0 < C ∧ 3 ≤ Y₀ ∧
        ∀ M : ℕ, |betaSeries β g| < β ^ M →
        (∀ Y : ℝ, Y₀ ≤ Y → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
          |wordFrequency (fun n => greedyDigit β (|betaSeries β g| / β ^ M)
              (n + M)) r Y w - (parryMeasure β).real (greedyCylinder β r w)| ≤
            C * pisotWordRate (log (activeMass d.P₀ Y))) ∧
        (∀ N : ℕ, Y₀ ^ 2 ≤ (N : ℝ) → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
          |prefixWordFrequency (fun n => greedyDigit β (|betaSeries β g| / β ^ M)
              (n + M)) r N w - (parryMeasure β).real (greedyCylinder β r w)| ≤
            C * pisotWordRate (log (activeMass d.P₀ N - 1)) + 5 / sqrt N) := by
  obtain ⟨d, hd⟩ := hg
  exact ⟨d, hd, pisot_word_rate_has_common_threshold hβ hq d hd⟩

/-- `thm:rate-pisot`: positive active Mertens density gives the
iterated-logarithm rate at all starts after the original radix point.
-/
theorem pisot_word_rate_of_active_mertens {a : ℕ} {β : ℝ}
    (hβ : IsPisot β) (hq : 2 ≤ pisotDegree β) (d : MStarDataDiv a)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    {density : ℝ} (hdensity : 0 < density)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens d.P₀ density) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |prefixRadixWordFrequency β (betaSeries β g) r N w -
          (parryMeasure β).real (greedyCylinder β r w)| ≤ C * pisotIteratedLogRate N := by
  have he : betaSeries β g = betaSeries β d.coeff := by
    unfold betaSeries
    apply tsum_congr
    intro n
    rw [hg n n.pos]
  obtain ⟨C, hC, _, hprefix⟩ := uniform_radix_pisot_word_rate d hβ hq
  refine ⟨pisotLogLogConstant C, pisotLogLogConstant_pos hC.le, ?_⟩
  have hh := prefix_pisot_loglog_rate_of_active_mertens
    (radixDigit β (betaSeries β d.coeff))
    (fun r w => (parryMeasure β).real (greedyCylinder β r w)) d.P₀
    hdensity hC.le hM hprefix
  simpa only [prefixRadixWordFrequency, pisotIteratedLogRate, he] using hh

/-- `thm:rate-pisot`: the original active-Mertens coefficient class.
-/
theorem pisot_word_rate_mertens_class {a : ℕ} {β : ℝ}
    (hβ : IsPisot β) (hq : 2 ≤ pisotDegree β)
    {g : ℕ → ℤ} (hg : LambertDigits.Resonance.ZeroBlocks.IsMStar a g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |prefixRadixWordFrequency β (betaSeries β g) r N w -
          (parryMeasure β).real (greedyCylinder β r w)| ≤ C * pisotIteratedLogRate N := by
  obtain ⟨d, hd⟩ := hg
  exact pisot_word_rate_of_active_mertens hβ hq (MStarDataDiv.ofMertens d)
    hd d.κ₀_pos d.active_mertens

/-- `thm:rate-pisot`: the full-prime coefficient class.
-/
theorem pisot_word_rate_multiplicative_class {a : ℕ} {β : ℝ}
    (hβ : IsPisot β) (hq : 2 ≤ pisotDegree β)
    {g : ℕ → ℤ} (hg : LambertDigits.Resonance.ZeroBlocks.IsM a g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |prefixRadixWordFrequency β (betaSeries β g) r N w -
          (parryMeasure β).real (greedyCylinder β r w)| ≤ C * pisotIteratedLogRate N :=
  pisot_word_rate_mertens_class hβ hq hg.isMStar

/-- `thm:rate-pisot`: the actual Lambert series `E(beta)`, including
the printed iterated-logarithm rate for all word lengths.
-/
theorem erdos_borwein_pisot_word_rate {β : ℝ}
    (hβ : IsPisot β) (hq : 2 ≤ pisotDegree β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |prefixRadixWordFrequency β (LambertDigits.Pisot.Transfer.erdosBorweinBeta β) r N w -
          (parryMeasure β).real (greedyCylinder β r w)| ≤ C * pisotIteratedLogRate N := by
  rw [← LambertDigits.Pisot.Transfer.betaSeries_tau_eq_erdosBorweinBeta hβ.1]
  exact pisot_word_rate_multiplicative_class hβ hq LambertDigits.Resonance.ZeroBlocks.tauCoefficients_isM

/-- `thm:rate-pisot`: the literal Lambert series has the common
dyadic/prefix threshold, with all primes active and any normalizing power.
-/
theorem erdos_borwein_pisot_common_threshold {β : ℝ}
    (hβ : IsPisot β) (hq : 2 ≤ pisotDegree β) :
    ∃ C Y₀ : ℝ, 0 < C ∧ 3 ≤ Y₀ ∧
      ∀ M : ℕ, |LambertDigits.Pisot.Transfer.erdosBorweinBeta β| < β ^ M →
      (∀ Y : ℝ, Y₀ ≤ Y → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |wordFrequency (fun n => greedyDigit β (|LambertDigits.Pisot.Transfer.erdosBorweinBeta β| / β ^ M)
            (n + M)) r Y w - (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (log (activeMass {p : ℕ | Nat.Prime p} Y))) ∧
      (∀ N : ℕ, Y₀ ^ 2 ≤ (N : ℝ) → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |prefixWordFrequency (fun n => greedyDigit β (|LambertDigits.Pisot.Transfer.erdosBorweinBeta β| / β ^ M)
            (n + M)) r N w - (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (log (activeMass {p : ℕ | Nat.Prime p} N - 1)) +
            5 / sqrt N) := by
  obtain ⟨d, hd⟩ := LambertDigits.Resonance.ZeroBlocks.tauCoefficients_isM
  have hcoeff : ∀ n : ℕ, 0 < n → LambertDigits.Resonance.ZeroBlocks.tauCoefficients n =
      (MStarDataDiv.ofMertens d.toStar).coeff n := by
    intro n hn
    simpa only [MStarDataDiv.coeff_ofMertens, LambertDigits.Resonance.ZeroBlocks.MData.toStar_coeff] using hd n hn
  rw [← LambertDigits.Pisot.Transfer.betaSeries_tau_eq_erdosBorweinBeta hβ.1]
  exact pisot_word_rate_has_common_threshold hβ hq (MStarDataDiv.ofMertens d.toStar) hcoeff

end LambertDigits

#print axioms LambertDigits.pisot_word_rate_has_common_threshold
#print axioms LambertDigits.pisot_iterated_log_rate_eq
#print axioms LambertDigits.pisot_word_rate
#print axioms LambertDigits.pisot_word_rate_of_active_mertens
#print axioms LambertDigits.pisot_word_rate_mertens_class
#print axioms LambertDigits.pisot_word_rate_multiplicative_class
#print axioms LambertDigits.erdos_borwein_pisot_word_rate
#print axioms LambertDigits.erdos_borwein_pisot_common_threshold
