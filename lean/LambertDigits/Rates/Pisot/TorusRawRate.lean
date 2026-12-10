import LambertDigits.Rates.Pisot.TorusScalarPrefix
import LambertDigits.Pisot.Transfer.TorusImages

/-! Removal of the actual sign and radix normalization from companion torus rates. -/
noncomputable section
open Filter Finset Real Set MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Normality.Divergence LambertDigits.Probability LambertDigits.Averages
open scoped Classical Topology NNReal
namespace LambertDigits.Rates.Pisot
set_option backward.isDefEq.respectTransparency false
variable {a : ℕ} {β : ℝ}

/-- Reflection preserves the actual product Haar reference. -/
theorem haar_complex_integral_neg {q : ℕ} (F : C(UnitAddTorus (Fin q),ℂ)) :
    (∫z,F (-z) ∂jointTorusHaar (Fin q))=∫z,F z ∂jointTorusHaar (Fin q) := by
  letI : Measure.IsAddHaarMeasure (jointTorusHaar (Fin q)) := by
    dsimp [jointTorusHaar]
    infer_instance
  let negHom : UnitAddTorus (Fin q) →+ UnitAddTorus (Fin q) :=
    { toFun := fun z => -z
      map_zero' := neg_zero
      map_add' := by intro z w; simp [add_comm] }
  have hm : MeasurePreserving negHom (jointTorusHaar (Fin q)) (jointTorusHaar (Fin q)) :=
    negHom.measurePreserving continuous_neg (fun z => ⟨-z,neg_neg z⟩) rfl
  calc
    _ = ∫ z,F z ∂(jointTorusHaar (Fin q)).map negHom :=
      (integral_map hm.measurable.aemeasurable F.continuous.aestronglyMeasurable).symm
    _ = _ := by rw [hm.map_eq]

/-- The fixed normalization changes only the test's sign and a fixed orbit shift. -/
theorem exists_raw_torus_test (hβ : IsPisot β) (t : ℝ)
    (F : C(UnitAddTorus (Fin (pisotDegree β)),ℂ)) (L : ℝ≥0)
    (hLip : LipschitzWith L F) (hF : ∀z,‖F z‖≤1) :
    ∃ G : C(UnitAddTorus (Fin (pisotDegree β)),ℂ),LipschitzWith L G ∧
      (∀z,‖G z‖≤1) ∧
      (∫z,G z ∂jointTorusHaar (Fin (pisotDegree β)))=
        (∫z,F z ∂jointTorusHaar (Fin (pisotDegree β))) ∧
      ∀n:ℕ,F (torusPowerOrbit β t (pisotDegree β) n)=
        G (torusPowerOrbit β (normalizedValue β t) (pisotDegree β)
          (n+normalizationExponent β t)) := by
  have hshift (n:ℕ) : torusPowerOrbit β (normalizedValue β t) (pisotDegree β)
      (n+normalizationExponent β t)=torusPowerOrbit β |t| (pisotDegree β) n :=
    congrFun (torusPowerOrbit_div_pow_shift (ne_of_gt (zero_lt_one.trans hβ.1))
      |t| (pisotDegree β) (normalizationExponent β t)) n
  by_cases ht : 0≤t
  · refine ⟨F,hLip,hF,rfl,?_⟩
    intro n
    rw [hshift,abs_of_nonneg ht]
  · let G : C(UnitAddTorus (Fin (pisotDegree β)),ℂ):=F.comp ⟨fun z=>-z,continuous_neg⟩
    have hG : LipschitzWith L G := by
      apply LipschitzWith.of_dist_le_mul
      intro z w
      have hh:=hLip.dist_le_mul (-z) (-w)
      change dist (F (-z)) (F (-w)) ≤ (L:ℝ) * dist z w
      simpa only [dist_neg_neg] using hh
    refine ⟨G,hG,(fun z=>hF (-z)),haar_complex_integral_neg F,?_⟩
    intro n
    change F (torusPowerOrbit β t (pisotDegree β) n)=
      F (-torusPowerOrbit β (normalizedValue β t) (pisotDegree β) (n+normalizationExponent β t))
    rw [hshift,abs_of_neg (lt_of_not_ge ht),torusPowerOrbit_neg]
    simp only [Pi.neg_apply,neg_neg]

/-- The corrected companion rate for the original signed coefficient
series, before any normalization or deletion of initial digits. -/
theorem raw_torus_lipschitz_rate_real (d : MStarDataDiv a) (hβ : IsPisot β)
    (hq : 2≤pisotDegree β) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y : ℝ in atTop,∀hY:2≤Y,
      ∀ F : C(UnitAddTorus (Fin (pisotDegree β)),ℂ),∀ L:ℝ≥0,
        LipschitzWith L F → (∀z,‖F z‖≤1) →
        ‖(dyadicSample Y (by linarith)).complexMean
            (fun m=>F (torusPowerOrbit β (betaSeries β d.coeff) (pisotDegree β) m))-
          ∫z,F z ∂jointTorusHaar (Fin (pisotDegree β))‖≤
          C*((L:ℝ)/activeNu d Y+pisotWordRate (activeNu d Y)) := by
  obtain ⟨C,hC,hbound⟩:=normalized_torus_lipschitz_rate_real d hβ hq
  let M:=normalizationExponent β (betaSeries β d.coeff)
  refine ⟨C+8*(M:ℝ),by positivity,?_⟩
  filter_upwards [hbound,floor_rounding_le_wordRate d.active_divergence,
    (activeNu_tendsto d).eventually_ge_atTop (exp 1),eventually_ge_atTop (2:ℝ)]
    with Y hY hround hν hY2
  intro hY' F L hLip hF
  obtain ⟨G,hGLip,hG,hint,heq⟩:=exists_raw_torus_test hβ (betaSeries β d.coeff) F L hLip hF
  have hh:=hY hY' G L hGLip hG
  have hs:=Parry.dyadic_complexMean_shift hY2
    (fun m=>G (torusPowerOrbit β (normalizedValue β (betaSeries β d.coeff)) (pisotDegree β) m))
    (fun m=>hG _) M
  have hνpos : 0<activeNu d Y:=(exp_pos 1).trans_le hν
  have hn : (0:ℝ)<⌊Y⌋₊:=by exact_mod_cast (show 0<⌊Y⌋₊ by
    have :=(Nat.one_le_floor_iff Y).mpr (show 1≤Y by linarith);omega)
  have hsmall : 1/Y≤2*pisotWordRate (activeNu d Y) := by
    have hf:=one_div_le_one_div_of_le hn (Nat.floor_le (by linarith : 0≤Y))
    have hw:=wordRate_le_pisotWordRate hν
    exact (hf.trans hround).trans (mul_le_mul_of_nonneg_left hw (by norm_num))
  have hshift : 4*(M:ℝ)/Y≤8*(M:ℝ)*pisotWordRate (activeNu d Y) := by
    convert mul_le_mul_of_nonneg_left hsmall (by positivity : 0≤4*(M:ℝ)) using 1 <;> ring
  have hpoint : (fun m=>F (torusPowerOrbit β (betaSeries β d.coeff) (pisotDegree β) m))=
      (fun m=>G (torusPowerOrbit β (normalizedValue β (betaSeries β d.coeff))
        (pisotDegree β) (m+M))) := funext heq
  rw [hpoint,←hint]
  have ht:=dist_triangle
    ((dyadicSample Y (by linarith)).complexMean
      (fun m=>G (torusPowerOrbit β (normalizedValue β (betaSeries β d.coeff)) (pisotDegree β) (m+M))))
    ((dyadicSample Y (by linarith)).complexMean
      (fun m=>G (torusPowerOrbit β (normalizedValue β (betaSeries β d.coeff)) (pisotDegree β) m)))
    (∫z,G z ∂jointTorusHaar (Fin (pisotDegree β)))
  simp only [dist_eq_norm] at ht
  have hp:=mul_nonneg (by positivity : 0≤8*(M:ℝ)) (div_nonneg L.coe_nonneg hνpos.le)
  nlinarith

/-- Ordinary prefixes for the original signed scalar series retain the
same Haar reference and the exact `5/sqrt N` endpoint remainder. -/
theorem raw_torus_lipschitz_rate_prefix (d : MStarDataDiv a) (hβ : IsPisot β)
    (hq : 2≤pisotDegree β) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ F : C(UnitAddTorus (Fin (pisotDegree β)),ℂ),∀ L:ℝ≥0,
        LipschitzWith L F → (∀z,‖F z‖≤1) →
        ‖(∑m∈range N,F (torusPowerOrbit β (betaSeries β d.coeff) (pisotDegree β) m))/(N:ℂ)-
          ∫z,F z ∂jointTorusHaar (Fin (pisotDegree β))‖≤
          C*((L:ℝ)/prefixNu d.P₀ N+pisotWordRate (prefixNu d.P₀ N))+5/sqrt N := by
  obtain ⟨C,hC,hreal⟩:=raw_torus_lipschitz_rate_real d hβ hq
  let ι:={t:C(UnitAddTorus (Fin (pisotDegree β)),ℂ)×ℝ≥0 //
    LipschitzWith t.2 t.1 ∧ ∀z,‖t.1 z‖≤1}
  let f (i:ι) (m:ℕ):=i.1.1 (torusPowerOrbit β (betaSeries β d.coeff) (pisotDegree β) m)
  let reference (i:ι):=∫z,i.1.1 z ∂jointTorusHaar (Fin (pisotDegree β))
  let lip (i:ι):ℝ:=i.1.2
  have hfam : ∀ᶠ Y:ℝ in atTop,∀hY:2≤Y,∀i:ι,
      ‖(dyadicSample Y (by linarith)).complexMean (f i)-reference i‖≤
        C*(lip i/log (activeMass d.P₀ Y)+pisotWordRate (log (activeMass d.P₀ Y))) := by
    filter_upwards [hreal] with Y hY hy i
    exact hY hy i.1.1 i.1.2 i.2.1 i.2.2
  have hp:=prefix_complex_torus_rate_of_real f reference lip (fun i n=>i.2.2 _)
    (fun i=>haar_complex_reference_norm_le_one i.1.1 i.2.2) (fun i=>i.1.2.coe_nonneg)
    d.active_divergence hC.le hfam
  refine ⟨C,hC,?_⟩
  filter_upwards [hp] with N hN F L hLip hF
  exact hN ⟨(F,L),hLip,hF⟩

#print axioms haar_complex_integral_neg
#print axioms exists_raw_torus_test
#print axioms raw_torus_lipschitz_rate_real
#print axioms raw_torus_lipschitz_rate_prefix
end LambertDigits.Rates.Pisot
