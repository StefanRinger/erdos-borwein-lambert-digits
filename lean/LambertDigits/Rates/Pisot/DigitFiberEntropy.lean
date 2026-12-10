import LambertDigits.Rates.Pisot.DigitFiberCount
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Joint

/-! # The finite entropy comparison for actual greedy digits

The fixed grid gives an explicit polynomial
fiber capacity. Its logarithm is independent of the empirical sample.
-/
noncomputable section
open Finset Filter Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Averages.MatrixCore
open scoped Classical Topology Matrix
namespace LambertDigits.Rates.Pisot
set_option backward.isDefEq.respectTransparency false

def digitFiberCapacity {β : ℝ} (hβ : IsPisot β) (K r : ℕ) : ℕ :=
  ((⌊2*(K:ℝ)*endpointRadius hβ⌋₊+1)^(pisotDegree β)*(K+1))*
    ((pisotDegree β+1)*(2*r*pisotDegree β+1)^(pisotDegree β))

/-- Every literal torus word above an actual digit word is counted. -/
theorem actual_digit_fiber_card_le {β x : ℝ} (hβ : IsPisot β)
    (D : PisotSpectralData (companionMatrix (minpoly ℤ β)) β)
    (hx : x∈Set.Ico (0:ℝ) 1) (r K J : ℕ) (hK : 0<K) (hJ : 0<J)
    (θ : Fin (pisotDegree β) → ℝ) (s : Finset ℕ) (w : Fin r → ℕ)
    (hsmall : (‖powerVector (pisotDegree β) β‖+D.bound)/(K:ℝ)<1/(J:ℝ)) :
    ((s.filter (fun n => greedyWord β x r n=w)).image (fun n =>
      cubeItinerary (companionMatrix (minpoly ℤ β)) J hJ θ
        (torusPowerOrbit β x (pisotDegree β) n) r 0)).card ≤ digitFiberCapacity hβ K r := by
  have hxc : x∈Set.Icc (0:ℝ) 1 := ⟨hx.1,hx.2.le⟩
  have hh := finite_digit_fiber_card_le hβ.1.le D (powerVector (pisotDegree β) β)
    (greedyOrbitLift hβ x) (fun n => (betaMap β)^[n+r] x) (endpointRadius hβ)
    (greedyOrbitLift_norm_le hβ hxc) (fun n => betaMap_iterate_mem_Icc β hxc (n+r))
    r K J hK hJ θ (s.filter (fun n => greedyWord β x r n=w)) (by
      intro n hn m hm
      exact greedyLift_projection_of_word_eq hβ D hx r n m
        ((mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm)) hsmall
  simpa only [greedyOrbitLift_quotient hβ hxc,digitFiberCapacity,pisotDegree] using hh

/-- The actual cube-name entropy exceeds greedy-word entropy by at most
the logarithm of one fixed-grid polynomial capacity. -/
theorem actual_digit_cube_entropy_le {β x : ℝ} (hβ : IsPisot β)
    (D : PisotSpectralData (companionMatrix (minpoly ℤ β)) β)
    (hx : x∈Set.Ico (0:ℝ) 1) (r K J : ℕ) (hK : 0<K) (hJ : 0<J)
    (θ : Fin (pisotDegree β) → ℝ) (S : LambertDigits.Averages.Sample ℕ)
    (hsmall : (‖powerVector (pisotDegree β) β‖+D.bound)/(K:ℝ)<1/(J:ℝ)) :
    S.H (fun n => cubeItinerary (companionMatrix (minpoly ℤ β)) J hJ θ
      (torusPowerOrbit β x (pisotDegree β) n) r 0) ≤
      S.H (fun n => greedyWord β x r n)+logb 2 (digitFiberCapacity hβ K r) := by
  let U := fun n => cubeItinerary (companionMatrix (minpoly ℤ β)) J hJ θ
      (torusPowerOrbit β x (pisotDegree β) n) r 0
  let V := fun n => greedyWord β x r n
  apply S.H_le_add_logb_of_fiber U V (digitFiberCapacity hβ K r)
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
  exact Finset.card_image_le.trans (actual_digit_fiber_card_le hβ D hx r K J hK hJ θ S.s w hsmall)

#print axioms actual_digit_fiber_card_le
#print axioms actual_digit_cube_entropy_le
end LambertDigits.Rates.Pisot
