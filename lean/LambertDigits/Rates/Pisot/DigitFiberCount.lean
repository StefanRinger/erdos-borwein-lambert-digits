import LambertDigits.Rates.Pisot.DigitGrid

/-! # A polynomial itinerary count over each literal digit word -/
noncomputable section
open Finset Filter Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Averages.MatrixCore
open scoped Classical Topology Matrix
namespace LambertDigits.Rates.Pisot
set_option backward.isDefEq.respectTransparency false

/-- A fixed grid in the bounded stable box and in the final remainder
gives a polynomial count, including every half-open cube boundary. -/
theorem finite_digit_fiber_card_le {Ω : Type*} {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hβ : 1≤β)
    (D : PisotSpectralData A β) (u : Fin q → ℝ)
    (X : Ω → Fin q → ℝ) (t : Ω → ℝ) (R : ℝ)
    (hX : ∀ x, ‖X x‖≤R) (ht : ∀ x, t x∈Set.Icc (0:ℝ) 1)
    (r K J : ℕ) (hK : 0<K) (hJ : 0<J) (θ : Fin q → ℝ) (s : Finset Ω)
    (hp : ∀ x∈s, ∀ y∈s, D.expandingProjection (X x-X y)=
      ((β^r)⁻¹*(t x-t y)) • u)
    (hsmall : (‖u‖+D.bound)/(K:ℝ)<1/(J:ℝ)) :
    (s.image (fun x => cubeItinerary A J hJ θ (torusQuotient (X x)) r 0)).card ≤
      ((⌊2*(K:ℝ)*R⌋₊+1)^q*(K+1))*((q+1)*(2*r*q+1)^q) := by
  let C := (Fin q → Fin (⌊2*(K:ℝ)*R⌋₊+1)) × Fin (K+1)
  let cell : Ω → C := fun x =>
    (boundedGridIndex K R (X x) (hX x),endpointGridIndex K (t x) (ht x))
  let word := fun x => cubeItinerary A J hJ θ (torusQuotient (X x)) r 0
  have hsplit : s.image word=univ.biUnion (fun c : C =>
      (s.filter (fun x => cell x=c)).image word) := by
    ext w
    constructor
    · intro hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      exact mem_biUnion.mpr ⟨cell x,mem_univ _,mem_image.mpr
        ⟨x,mem_filter.mpr ⟨hx,rfl⟩,rfl⟩⟩
    · intro hw
      obtain ⟨c,_,hc⟩ := mem_biUnion.mp hw
      obtain ⟨z,hz,hzw⟩ := mem_image.mp hc
      exact mem_image.mpr ⟨z,(mem_filter.mp hz).1,hzw⟩
  have hcount (c : C) : ((s.filter (fun x => cell x=c)).image word).card ≤
      (q+1)*(2*r*q+1)^q := by
    by_cases hc : ∃ z∈s, cell z=c
    · obtain ⟨z,hzs,hzc⟩ := hc
      have hh := cubeWords_finite_cell_card_le A J hJ θ (X z)
        ((s.filter (fun x => cell x=c)).image X) (r:=r) (by
          intro v hv k
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
          have hxs := (mem_filter.mp hx).1
          have he : cell x=cell z := (mem_filter.mp hx).2.trans hzc.symm
          exact spectral_digit_cell_close hβ D u (X x) (X z) r k K J hK hJ
            k.isLt.le (t x) (t z) (hp x hxs z hzs)
            (boundedGridIndex_close hK (hX x) (hX z) (congrArg Prod.fst he)).le
            (endpointGridIndex_close hK (ht x) (ht z) (congrArg Prod.snd he)).le hsmall)
      simpa only [Finset.image_image,Function.comp_def,word] using hh
    · have he : s.filter (fun x => cell x=c)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hc ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
      simp [he]
  change (s.image word).card ≤ _
  rw [hsplit]
  calc
    _ ≤ ∑ c : C, ((s.filter (fun x => cell x=c)).image word).card := card_biUnion_le
    _ ≤ ∑ _c : C, ((q+1)*(2*r*q+1)^q) := sum_le_sum (fun c _ => hcount c)
    _ = _ := by simp [C]

/-- Equal actual greedy words give the exact final-remainder formula for
the expanding projections of their bounded lifts. -/
theorem greedyLift_projection_of_word_eq {β x : ℝ} (hβ : IsPisot β)
    (D : PisotSpectralData (companionMatrix (minpoly ℤ β)) β)
    (hx : x∈Set.Ico (0:ℝ) 1) (r n m : ℕ)
    (hw : greedyWord β x r n=greedyWord β x r m) :
    D.expandingProjection (greedyOrbitLift hβ x n-greedyOrbitLift hβ x m)=
      ((β^r)⁻¹*((betaMap β)^[n+r] x-(betaMap β)^[m+r] x)) •
        powerVector (pisotDegree β) β := by
  have hb : 0<β := zero_lt_one.trans hβ.1
  have hn : (betaMap β)^[n] x∈greedyCylinder β r (greedyWord β x r n) := by
    refine ⟨betaMap_iterate_mem_Ico β hx n,?_⟩
    simpa only [greedyWord_iterate,Nat.zero_add]
  have hm : (betaMap β)^[m] x∈greedyCylinder β r (greedyWord β x r n) := by
    refine ⟨betaMap_iterate_mem_Ico β hx m,?_⟩
    simpa only [greedyWord_iterate,Nat.zero_add] using hw.symm
  have hfn := betaMap_iterate_eq_on_greedyCylinder hb r _ hn
  have hfm := betaMap_iterate_eq_on_greedyCylinder hb r _ hm
  have he : (β^r)⁻¹*((betaMap β)^[n+r] x-(betaMap β)^[m+r] x)=
      (betaMap β)^[n] x-(betaMap β)^[m] x := by
    rw [Function.iterate_add_apply,Function.iterate_add_apply]
    rw [show (betaMap β)^[n] ((betaMap β)^[r] x)=(betaMap β)^[r] ((betaMap β)^[n] x) by
      rw [←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.add_comm]]
    rw [show (betaMap β)^[m] ((betaMap β)^[r] x)=(betaMap β)^[r] ((betaMap β)^[m] x) by
      rw [←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.add_comm]]
    rw [hfn,hfm]
    field_simp
    ring
  rw [map_sub,expandingProjection_greedyOrbitLift,expandingProjection_greedyOrbitLift,
    ←sub_smul,he]

#print axioms finite_digit_fiber_card_le
#print axioms greedyLift_projection_of_word_eq
end LambertDigits.Rates.Pisot
