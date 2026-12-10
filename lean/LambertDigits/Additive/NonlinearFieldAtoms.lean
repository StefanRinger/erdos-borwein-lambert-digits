import LambertDigits.Additive.NonlinearBudgetAtoms

/-! # Exact nonlinear reference atoms in the actual finite field -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
Decoding the original cell code gives exact membership in the literal
nonlinear target list. -/
theorem memNonlinearList {transform : ℕ → ℕ} {ds : Finset ℕ}
    {x₀ ell L a : ℕ} {κ : ℕ → ℕ → ℕ} {read : ℕ → Prop} {t y : ℕ}
    {c : Fin (ds.card*(ell-x₀))} :
    c ∈ nonlinearList transform ds x₀ ell L a κ read t y ↔
      ((cellsEncoding ds x₀ ell).symm c).val ∈
        nonlinearRawTargets transform ds x₀ ell L a κ read t y := by
  constructor
  · intro hc
    obtain ⟨v,hv,hvc⟩ := mem_map.mp hc
    have he : v=(cellsEncoding ds x₀ ell).symm c :=
      (cellsEncoding ds x₀ ell).injective
        (hvc.trans ((cellsEncoding ds x₀ ell).apply_symm_apply c).symm)
    simpa only [he,mem_subtype] using hv
  · intro hc
    apply mem_map.mpr
    refine ⟨(cellsEncoding ds x₀ ell).symm c,?_,
      (cellsEncoding ds x₀ ell).apply_symm_apply c⟩
    simpa only [mem_subtype] using hc

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
A hit of one original cell lies in a single transformed-value fibre of
the true scalar reference law; the prime-count fibre may have many points. -/
theorem nonlinearProjectedHitAtomLe (p : DiscreteDistribution ℕ)
    (transform : ℕ → ℕ) (ds : Finset ℕ) (hpos : ∀ d ∈ ds, 0 < d)
    (x₀ ell L a : ℕ) (κ : ℕ → ℕ → ℕ) (read : ℕ → Prop) (t : ℕ)
    {eta : ℝ} (heta : 0 ≤ eta)
    (hatom : ∀ d ∈ ds, read t → d ∣ a+t → ∀ b : ℕ,
      (p.image (fun y => transform (y+κ d t))).mass b ≤ eta)
    (c : Fin (ds.card*(ell-x₀))) :
    (∑ z ∈ nonlinearAlphabet transform ds x₀ ell L a κ read t,
      if c ∈ z then (p.image (nonlinearList transform ds x₀ ell L a κ read t)).mass z
        else 0) ≤ eta := by
  rw [finiteProjectedHitMass _ _ _
    (nonlinearListAdmissible transform ds x₀ ell L a κ read t) c]
  by_cases hex : ∃ y, c ∈ nonlinearList transform ds x₀ ell L a κ read t y
  · obtain ⟨y₀,hy₀⟩ := hex
    let dx := ((cellsEncoding ds x₀ ell).symm c).val
    have hraw : dx ∈ nonlinearRawTargets transform ds x₀ ell L a κ read t y₀ :=
      memNonlinearList.mp hy₀
    have hmem := memNonlinearRawTargets.mp hraw
    obtain ⟨j,_,_,hj,_⟩ := hmem.2.2.2.2
    have hdv : dx.1 ∣ a+t := hj ▸ dvd_add_source_shift (hpos dx.1 hmem.2.1)
    have he := p.event_mass_mono
      (fun y => c ∈ nonlinearList transform ds x₀ ell L a κ read t y)
      (fun y => transform (y+κ dx.1 t)=transform (y₀+κ dx.1 t))
      (fun y hy => nonlinearTargetTransformedValue hpos (memNonlinearList.mp hy) hraw)
    exact he.trans (by
      simpa only [eventMass,image_mass] using hatom dx.1 hmem.2.1 hmem.1 hdv
        (transform (y₀+κ dx.1 t)))
  · have hn : ∀ y, c ∉ nonlinearList transform ds x₀ ell L a κ read t y := by
      simpa using hex
    simpa only [eventMass,hn,ite_false,tsum_zero] using heta

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
The actual finite field's reference hit mass is exactly its scalar
preimage event under the unchanged budget reference marginal. -/
theorem nonlinearOmegaFieldReferenceHit (transform : ℕ → ℕ) (cap : ℕ) (upper : ℝ)
    (ds T P : Finset ℕ) (hC : ∀ p ∈ P, omega p ≤ 1)
    (x₀ ell L Q : ℕ) (hQ : 0 < Q) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor omega 1 P hC) a)
    (read : Fin Q → ℕ → Prop) (a : Fin Q) (i : Fin T.card)
    (c : Fin (ds.card*(ell-x₀))) :
    (nonlinearOmegaField transform cap upper ds T P hC x₀ ell L Q hQ K read).referenceHitMass a i c=
      ((coloredBudgetData omega 1 cap upper T P hC (K a) (fun t => read a t.val)).q i).eventMass
        (fun y => c ∈ nonlinearList transform ds x₀ ell L a.val
          (fun d v => omega (coloredSmallPart Q a.val v/d)) (read a)
          (coloredOffsetEquiv T i).val y) :=
  finiteProjectedHitMass _ _ _ (nonlinearListAdmissible _ _ _ _ _ _ _ _ _) c

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
Every shifted scalar Poisson-fibre estimate transports to the true finite
field, with its dependent arithmetic rest and original class weights. -/
theorem nonlinearOmegaFieldPoissonAtomLe (transform : ℕ → ℕ) (cap : ℕ) (upper : ℝ)
    (ds T P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hC : ∀ p ∈ P, omega p ≤ 1)
    (x₀ ell L Q : ℕ) (hQ : 0 < Q) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor omega 1 P hC) a)
    (read : Fin Q → ℕ → Prop) (hpos : ∀ d ∈ ds, 0 < d) {eta : ℝ} (heta : 0 ≤ eta)
    (hatom : ∀ a : Fin Q, ∀ i : Fin T.card, ∀ d ∈ ds,
      read a (coloredOffsetEquiv T i).val → d ∣ a.val+(coloredOffsetEquiv T i).val →
      ∀ r : ℕ, r ≤ cap → ∀ b : ℕ,
      ((poissonDistribution (ModelImport.mean P) (mean_nonneg P)).image
        (fun z => transform (z+r+omega (coloredSmallPart Q a.val (coloredOffsetEquiv T i).val/d)))).mass b ≤ eta)
    (a : Fin Q) (i : Fin T.card) (c : Fin (ds.card*(ell-x₀))) :
    (nonlinearOmegaField transform cap upper ds T P hC x₀ ell L Q hQ K read).referenceHitMass a i c ≤ eta := by
  apply nonlinearProjectedHitAtomLe _ transform ds hpos x₀ ell L a.val
    (fun d v => omega (coloredSmallPart Q a.val v/d)) (read a)
    (coloredOffsetEquiv T i).val heta _ c
  intro d hd hr hdv b
  exact nonlinearOmegaReferenceAtomLe transform cap
    (omega (coloredSmallPart Q a.val (coloredOffsetEquiv T i).val/d)) upper T P hP hC
    (K a) (fun t => read a t.val) i (hatom a i d hd hr hdv) b

end LambertDigits.Additive
