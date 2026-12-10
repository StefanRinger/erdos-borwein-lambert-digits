import LambertDigits.Pisot.Rates.ItineraryGeometry
import LambertDigits.Pisot.Rates.ItineraryLaws
import LambertDigits.Pisot.Parry.RadixTorus

/-! # The sharp itinerary-to-digit lemma for every starting-index law

The entropy is the Shannon entropy in bits of the actual pushforward
probability law. The original signed torus orbit and the digits after
the original radix point are both retained exactly.
-/

noncomputable section
open Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Pisot.Rates
open scoped Classical

namespace LambertDigits

/-- `lem:itinerary-digits`: the exact displayed comparison
constant for every probability law of m, every translated cube
partition, every real value and every permitted normalizing exponent.
The theorem also includes the empty word.
-/
theorem itinerary_digits_entropy {β α : ℝ} (hβ : IsPisot β)
    (M : ℕ) (hM : |α| < β^M) (r J : ℕ) (hJ : 0 < J)
    (θ : Fin (pisotDegree β) → ℝ) (μ : PMF ℕ) :
    observableEntropy μ (fun m =>
      cubeItinerary (companionMatrix (minpoly ℤ β)) J hJ θ
        (torusPowerOrbit β α (pisotDegree β) m) r 0) ≤
      observableEntropy μ (fun m => greedyWord β (|α|/β^M) r (m+M)) +
        (pisotDegree β : ℝ)*logb 2
          (2*((pisotDegree β : ℝ)*r+J*itineraryWidthConstant hβ+1)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ.1
  have hx : |α|/β^M ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (abs_nonneg _) (pow_nonneg hβ0.le _),
      (div_lt_one (pow_pos hβ0 _)).mpr hM⟩
  let ε : ℤ := if 0 ≤ α then 1 else -1
  have hε : |(ε : ℝ)| ≤ 1 := by
    dsimp [ε]
    split_ifs <;> norm_num
  have hsign : (ε : ℝ)*|α| = α := by
    dsimp [ε]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have he : (ε : ℝ)*(|α|/β^M) = α/β^M := by
    rw [← mul_div_assoc, hsign]
  have hh := greedy_entropy_comparison_for_all_laws hβ0.le hx r
    (fun m => m+M)
    (fun m => cubeItinerary (companionMatrix (minpoly ℤ β)) J hJ θ
      (torusPowerOrbit β ((ε : ℝ)*(|α|/β^M)) (pisotDegree β) (m+M)) r 0)
    ((pisotDegree β : ℝ)*logb 2
      (2*((pisotDegree β : ℝ)*r+J*itineraryWidthConstant hβ+1)))
    (fun S => signed_itinerary_entropy_le hβ hx ε hε r J hJ θ (fun m => m+M) S) μ
  simp_rw [he] at hh
  have ho : (fun m => cubeItinerary (companionMatrix (minpoly ℤ β)) J hJ θ
      (torusPowerOrbit β (α/β^M) (pisotDegree β) (m+M)) r 0) =
      (fun m => cubeItinerary (companionMatrix (minpoly ℤ β)) J hJ θ
        (torusPowerOrbit β α (pisotDegree β) m) r 0) := by
    funext m
    rw [congrFun (torusPowerOrbit_div_pow_shift hβ0.ne' α (pisotDegree β) M) m]
  rw [ho] at hh
  exact hh

end LambertDigits

#print axioms LambertDigits.itinerary_digits_entropy
