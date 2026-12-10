import LambertDigits.Additive.ColoredPhaseLanding

/-! # Exact source divisibility for the fixed incidence-wise wild filter

Only the small quotient of the actual initial residue class is tested by
the fixed filter. A true nonwild source always passes that test, independently
of the read value and independently of all other incidences.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal wild-source predicate is upward closed under divisibility. -/
theorem badTypeOfDvd {P k a b : ℕ} (hab : a ∣ b)
    (ha : LambertDigits.Binary.badType P k a) : LambertDigits.Binary.badType P k b := by
  rcases ha with ⟨p, hp, hP, hdiv⟩ | ⟨p, hp, hdiv⟩
  · exact Or.inl ⟨p, hp, hP, hdiv.trans hab⟩
  · exact Or.inr ⟨p, hp, hdiv.trans hab⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual fixed gcd quotient divides its genuine ceiling-indexed source. -/
theorem coloredSmallQuotientDvdSource {Q a n d j t : ℕ}
    (hd : 0 < d) (hdQ : d ∣ Q) (hna : Nat.ModEq Q n a)
    (ht : sourceShift d a j = t) :
    coloredSmallPart Q a t / d ∣ coverIndex d n + j := by
  have hsource : d * (coverIndex d n + j) = n + t := by
    simpa only [ht] using fixed_shifts hd hdQ hna j
  have hdnt : d ∣ n + t := ⟨_, hsource.symm⟩
  have hdg : d ∣ Nat.gcd Q (n + t) := Nat.dvd_gcd hdQ hdnt
  have h := (Nat.div_dvd_div_iff_right hdg hdnt).mpr (Nat.gcd_dvd_right Q (n + t))
  rw [← hsource, Nat.mul_div_cancel_left _ hd] at h
  unfold coloredSmallPart
  rw [← coloredSmallPartAtSource hna t]
  simpa only [hsource] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every actual nonwild source survives the fixed small-quotient incidence
filter; no arithmetic or stochastic independence is involved. -/
theorem coloredSmallQuotientNotWild {P k Q a n d j t : ℕ}
    (hd : 0 < d) (hdQ : d ∣ Q) (hna : Nat.ModEq Q n a)
    (ht : sourceShift d a j = t)
    (hgood : ¬LambertDigits.Binary.badType P k (coverIndex d n + j)) :
    ¬LambertDigits.Binary.badType P k (coloredSmallPart Q a t / d) := by
  exact fun h => hgood (badTypeOfDvd (coloredSmallQuotientDvdSource hd hdQ hna ht) h)

end LambertDigits.Additive
