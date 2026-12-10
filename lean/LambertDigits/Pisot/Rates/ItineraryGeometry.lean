import LambertDigits.Pisot.Rates.CubeWidthCount
import LambertDigits.Pisot.Rates.GreedyWidths
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Joint

/-! # The sharp itinerary-to-digit entropy comparison

`lem:itinerary-digits`: the explicit constant, every translated
half-open partition, either integer sign and every deterministic
starting-index map are included in the finite-sample statement.
-/

noncomputable section
open Finset Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Rates.Pisot
open scoped Classical

namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false

def itineraryFiberCapacity {β : ℝ} (hβ : IsPisot β) (r J : ℕ) : ℕ :=
  (pisotDegree β+1)*
    (⌊(pisotDegree β : ℝ)*r+J*itineraryWidthConstant hβ⌋₊+1)^(pisotDegree β)

theorem itineraryWidthConstant_nonneg {β : ℝ} (hβ : IsPisot β) :
    0 ≤ itineraryWidthConstant hβ := by
  have hb : 0<β := zero_lt_one.trans hβ.1
  have hρ1 : 0<1-conjugateRadius hβ := sub_pos.mpr (conjugateRadius_lt_one hβ)
  unfold itineraryWidthConstant
  positivity

theorem signed_itinerary_fiber_card_le {β x : ℝ} (hβ : IsPisot β)
    (hx : x∈Set.Ico (0:ℝ) 1) (ε : ℤ) (hε : |(ε:ℝ)|≤1)
    (r J : ℕ) (hJ : 0<J) (θ : Fin (pisotDegree β)→ℝ)
    (start : ℕ→ℕ) (s : Finset ℕ) (w : Fin r→ℕ) :
    ((s.filter (fun n => greedyWord β x r (start n)=w)).image
      (fun n => cubeItinerary (companionMatrix (minpoly ℤ β)) J hJ θ
        (torusPowerOrbit β ((ε:ℝ)*x) (pisotDegree β) (start n)) r 0)).card ≤
      itineraryFiberCapacity hβ r J := by
  let D (ij : Fin r × Fin (pisotDegree β)) :=
    itineraryCoordinateWidth hβ r ij.1.val ij.2.val
  have hh := cube_names_card_le_width (companionMatrix (minpoly ℤ β)) J hJ θ
    (s.filter (fun n => greedyWord β x r (start n)=w))
    (fun n => (ε:ℝ) • greedyOrbitLift hβ x (start n)) D
    (fun ij => itineraryCoordinateWidth_nonneg hβ _ _ _) (by
      intro n hn m hm ij
      apply signed_greedyOrbitLift_coordinate_width hβ hx hε
      exact (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm)
  simp_rw [signed_greedyOrbitLift_quotient hβ ⟨hx.1,hx.2.le⟩] at hh
  apply hh.trans
  unfold itineraryFiberCapacity
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  apply Nat.floor_mono
  have hs := itineraryCoordinateWidth_sum_le hβ r
  have hJ0 : (0:ℝ)≤J := Nat.cast_nonneg _
  change (r:ℝ)*(pisotDegree β)+(J:ℝ)*(∑ ij : Fin r × Fin (pisotDegree β),
    itineraryCoordinateWidth hβ r ij.1.val ij.2.val) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hs hJ0]

theorem dimension_capacity_log_le (q : ℕ) (T : ℝ) (hT : 0≤T) :
    logb 2 ((q+1)*(⌊T⌋₊+1)^q : ℕ) ≤ (q:ℝ)*logb 2 (2*(T+1)) := by
  have hq : (q:ℝ)+1≤(2:ℝ)^q := by exact_mod_cast q.lt_two_pow_self
  have hfloor : (⌊T⌋₊:ℝ)+1≤T+1 := add_le_add (Nat.floor_le hT) le_rfl
  have hcap : (((q+1)*(⌊T⌋₊+1)^q : ℕ):ℝ)≤(2*(T+1))^q := by
    push_cast
    calc
      _ ≤ (2:ℝ)^q*(T+1)^q := mul_le_mul hq
        (pow_le_pow_left₀ (by positivity) hfloor q) (by positivity) (by positivity)
      _ = _ := (mul_pow _ _ _).symm
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ)<((q+1)*(⌊T⌋₊+1)^q : ℕ)) hcap
  simpa only [Real.logb_pow] using hh

/-- `lem:itinerary-digits`, with the exact displayed constant
for every finite weighted sample and all actual boundary values.
-/
theorem signed_itinerary_entropy_le {β x : ℝ} (hβ : IsPisot β)
    (hx : x∈Set.Ico (0:ℝ) 1) (ε : ℤ) (hε : |(ε:ℝ)|≤1)
    (r J : ℕ) (hJ : 0<J) (θ : Fin (pisotDegree β)→ℝ)
    (start : ℕ→ℕ) (S : LambertDigits.Averages.Sample ℕ) :
    S.H (fun n => cubeItinerary (companionMatrix (minpoly ℤ β)) J hJ θ
      (torusPowerOrbit β ((ε:ℝ)*x) (pisotDegree β) (start n)) r 0) ≤
      S.H (fun n => greedyWord β x r (start n))+
        (pisotDegree β:ℝ)*logb 2
          (2*((pisotDegree β:ℝ)*r+J*itineraryWidthConstant hβ+1)) := by
  let U := fun n => cubeItinerary (companionMatrix (minpoly ℤ β)) J hJ θ
    (torusPowerOrbit β ((ε:ℝ)*x) (pisotDegree β) (start n)) r 0
  let V := fun n => greedyWord β x r (start n)
  have hf : S.H U≤S.H V+logb 2 (itineraryFiberCapacity hβ r J) := by
    apply S.H_le_add_logb_of_fiber U V (itineraryFiberCapacity hβ r J)
    intro w
    have he : ((S.s.image (fun n => (U n,V n))).filter (fun p => p.2=w))=
        ((S.s.filter (fun n => V n=w)).image U).image (fun v => (v,w)) := by
      ext p
      constructor
      · intro hp
        obtain ⟨n,hn,hnp⟩ := mem_image.mp (mem_filter.mp hp).1
        have hv : V n=w := by rw [←hnp] at hp; exact (mem_filter.mp hp).2
        exact mem_image.mpr ⟨U n,mem_image.mpr ⟨n,mem_filter.mpr ⟨hn,hv⟩,rfl⟩,
          by rw [←hnp,hv]⟩
      · intro hp
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
        obtain ⟨n,hn,hnv⟩ := mem_image.mp hv
        exact mem_filter.mpr ⟨mem_image.mpr ⟨n,(mem_filter.mp hn).1,
          by rw [hnv,(mem_filter.mp hn).2]⟩,rfl⟩
    rw [he]
    exact Finset.card_image_le.trans (signed_itinerary_fiber_card_le hβ hx ε hε r J hJ θ start S.s w)
  apply hf.trans
  apply add_le_add le_rfl
  exact dimension_capacity_log_le (pisotDegree β)
    ((pisotDegree β:ℝ)*r+J*itineraryWidthConstant hβ) (by
      have hh := itineraryWidthConstant_nonneg hβ
      positivity)

#print axioms itineraryWidthConstant_nonneg
#print axioms signed_itinerary_fiber_card_le
#print axioms dimension_capacity_log_le
#print axioms signed_itinerary_entropy_le

end LambertDigits.Pisot.Rates
