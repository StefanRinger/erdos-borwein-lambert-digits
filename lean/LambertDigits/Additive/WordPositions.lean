import LambertDigits.Arithmetic.Model.PositionsTransfer

/-! # Free window-position adapters for active and phase-restricted words

Only the two fixed endpoints of the readable word and the actual sample
modulus are parameters. The original source AP mixture is retained.
-/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a bounded
test averaged on the literal readable target interval. -/
def intervalWordTest (a : ℕ → ℝ) (x₀ ell m : ℕ) : ℝ :=
  (∑ x ∈ Ioc x₀ ell, a (m+x)) / ((ell-x₀ : ℕ) : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), nonnegative
word averages. -/
theorem intervalWordTestNonnegative (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (x₀ ell m : ℕ) :
    0 ≤ intervalWordTest a x₀ ell m :=
  div_nonneg (sum_nonneg fun _ _ => ha _) (Nat.cast_nonneg _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), word averages
retain the original unit bound. -/
theorem intervalWordTestLeOne (a : ℕ → ℝ) (ha : ∀ n, a n ≤ 1)
    {x₀ ell : ℕ} (hx : x₀ < ell) (m : ℕ) : intervalWordTest a x₀ ell m ≤ 1 := by
  have hlen : (0 : ℝ) < ((ell-x₀ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hx
  unfold intervalWordTest
  apply (div_le_iff₀ hlen).mpr
  calc
    _ ≤ ∑ _x ∈ Ioc x₀ ell, (1 : ℝ) := sum_le_sum (fun _ _ => ha _)
    _ = _ := by simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), exact
interchange of the finite word average and the dyadic output average. -/
theorem dyadicIntervalWordTest (a : ℕ → ℝ) (x₀ ell : ℕ) (u : ℝ) :
    dyadicMean (intervalWordTest a x₀ ell) u =
      (∑ x ∈ Ioc x₀ ell, dyadicMean (fun m => a (m+x)) u) / ((ell-x₀ : ℕ) : ℝ) := by
  unfold dyadicMean intervalSum intervalWordTest
  simp_rw [← sum_div]
  rw [sum_comm]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), shifting the
literal target window costs at most its right endpoint divided by scale. -/
theorem dyadicIntervalWordTestError (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) {x₀ ell : ℕ} (hx : x₀ < ell) {u : ℝ} (hu : 0 < u) :
    |dyadicMean (intervalWordTest a x₀ ell) u-dyadicMean a u| ≤ (ell : ℝ)/u := by
  rw [dyadicIntervalWordTest]
  have hs : (Ioc x₀ ell).Nonempty := ⟨ell,mem_Ioc.mpr ⟨hx,le_rfl⟩⟩
  have h := abs_finset_mean_sub_le (Ioc x₀ ell) hs
    (fun x => dyadicMean (fun m => a (m+x)) u) (dyadicMean a u) ((ell : ℝ)/u) ?_
  · simpa only [Nat.card_Ioc] using h
  · intro x hx'
    exact (dyadicMean_shift_le a ha0 ha1 hu x).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast (mem_Ioc.mp hx').2) hu.le)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the free
single-word position transfer on the actual source sample N=D Y. -/
theorem sampleIntervalWordError (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) {D Q d x₀ ell : ℕ} {Y : ℝ}
    (hY : 0 < Y) (hQ : 0 < Q) (hd : 0 < d) (hdD : d ≤ D) (hx : x₀ < ell) :
    |samplesMean ((D : ℝ)*Y) Q
      (fun n => intervalWordTest a x₀ ell (coverIndex d n)) -
      dyadicMean a (((D : ℝ)*Y)/d)| ≤
        4*((Q : ℝ)+D)/((D : ℝ)*Y) + 2*(ell : ℝ)/Y := by
  have hD : 0 < D := hd.trans_le hdD
  have hN : 0 < (D : ℝ)*Y := mul_pos (by exact_mod_cast hD) hY
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hu : 0 < ((D : ℝ)*Y)/(d : ℝ) := div_pos hN hdR
  have hYu : Y ≤ ((D : ℝ)*Y)/(d : ℝ) := by
    apply (le_div_iff₀ hdR).mpr
    have hD' : (d : ℝ) ≤ D := by exact_mod_cast hdD
    nlinarith
  have hw0 := intervalWordTestNonnegative a ha0 x₀ ell
  have hw1 := intervalWordTestLeOne a ha1 hx
  have hp := positions_bound hN hQ hd hdD (intervalWordTest a x₀ ell) hw0 hw1
  have hn := positions_mean_near_dyadic_mean hN hd (intervalWordTest a x₀ ell) hw0 hw1
  have hs := dyadicIntervalWordTestError a ha0 ha1 hx hu
  have htr1 := abs_sub_le
    (samplesMean ((D : ℝ)*Y) Q (fun n => intervalWordTest a x₀ ell (coverIndex d n)))
    (positionsMean ((D : ℝ)*Y) d (intervalWordTest a x₀ ell))
    (dyadicMean (intervalWordTest a x₀ ell) (((D : ℝ)*Y)/d))
  have htr2 := abs_sub_le
    (samplesMean ((D : ℝ)*Y) Q (fun n => intervalWordTest a x₀ ell (coverIndex d n)))
    (dyadicMean (intervalWordTest a x₀ ell) (((D : ℝ)*Y)/d))
    (dyadicMean a (((D : ℝ)*Y)/d))
  have hell : (1 : ℝ) ≤ ell := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt hx))
  have hround : 1/(((D : ℝ)*Y)/d) + (ell : ℝ)/(((D : ℝ)*Y)/d) ≤ 2*(ell : ℝ)/Y := by
    calc
      _ = (1+(ell : ℝ))/(((D : ℝ)*Y)/d) := by ring
      _ ≤ (1+(ell : ℝ))/Y := div_le_div_of_nonneg_left (by positivity) hY hYu
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hY.le
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the true
AP average over the prescribed restricted dilations and readable words. -/
def sampleRestrictedWordMean (a : ℕ → ℝ) (D Q x₀ ell : ℕ) (η Y : ℝ) : ℝ :=
  (∑ d ∈ dilations D η, samplesMean ((D : ℝ)*Y) Q
    (fun n => intervalWordTest a x₀ ell (coverIndex d n))) / (dilations D η).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the full
restricted position comparison, uniform over every bounded output test. -/
theorem sampleRestrictedWordError (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) {D Q x₀ ell : ℕ} {Y η : ℝ}
    (hD : 0 < D) (hQ : 0 < Q) (hY : 0 < Y)
    (hη : 0 < η) (hη1 : η ≤ 1) (hx : x₀ < ell) :
    |sampleRestrictedWordMean a D Q x₀ ell η Y - nearMean a D η Y| ≤
      4*((Q : ℝ)+D)/((D : ℝ)*Y) + 2*(ell : ℝ)/Y := by
  have h := abs_finset_mean_sub_mean_le (dilations D η)
    (dilations_nonempty hD hη hη1)
    (fun d => samplesMean ((D : ℝ)*Y) Q
      (fun n => intervalWordTest a x₀ ell (coverIndex d n)))
    (fun d => dyadicMean a (((D : ℝ)*Y)/d))
    (4*((Q : ℝ)+D)/((D : ℝ)*Y) + 2*(ell : ℝ)/Y) ?_
  · simpa only [sampleRestrictedWordMean,nearMean,nearDilations,dilations] using h
  · intro d hd
    exact sampleIntervalWordError a ha0 ha1 hY hQ (dilations_pos hd) (dilations_le hd) hx

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), actual
restricted word lower bounds transfer to the unchanged dyadic output scale. -/
theorem sampleRestrictedWordUpperDyadic (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) {D Q x₀ ell : ℕ} {Y η : ℝ}
    (hD : 0 < D) (hQ : 0 < Q) (hY : 0 < Y)
    (hη : 0 < η) (hη1 : η ≤ 1) (hx : x₀ < ell) :
    sampleRestrictedWordMean a D Q x₀ ell η Y ≤ dyadicMean a Y + 4*η + 3/Y +
      (4*((Q : ℝ)+D)/((D : ℝ)*Y) + 2*(ell : ℝ)/Y) := by
  have hpos := (abs_le.mp (sampleRestrictedWordError a ha0 ha1 hD hQ hY hη hη1 hx)).2
  have habs : ∀ n, |a n| ≤ 1 := fun n => by rw [abs_of_nonneg (ha0 n)]; exact ha1 n
  have hnear := near_mean_le a habs hD hη hY
  linarith

end LambertDigits.Additive
#print axioms LambertDigits.Additive.sampleRestrictedWordUpperDyadic
