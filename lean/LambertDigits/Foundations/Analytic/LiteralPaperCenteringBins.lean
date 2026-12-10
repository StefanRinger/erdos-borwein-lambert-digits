import LambertDigits.Foundations.Analytic.LiteralPaperTupleSupport
import LambertDigits.Foundations.Analytic.LiteralPaperDilation
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIFormulaA

noncomputable section
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical BigOperators

/-- Paper: as:centering, exactly the printed unit and local
power rules on the actual finite union of tuple and padding supplies.
-/
def literalSupplyPowers (W L : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀p∈paperCenteredPrimePool (L^(199/200:ℝ)) W (primeSupplyCount W L) ∪
    truncatedPaddingSupply L, ‖f p‖=1 ∧ ∀k:ℕ,f (p^k)=f p^k

/-- Paper: as:centering, the centered remainder bound over
the actual prime columns and actual truncated padding divisors. Only
the printed SI and supply-local power rules are inputs; no centering
estimate or stronger full-prime power prescription is assumed. The
analytic constant is chosen before the fixed graph parameter W.
-/
theorem literalPaperCenteringBins :
    ∃ C_R : ℝ, 0<C_R ∧ ∀W:ℝ, 1≤W → ∀ᶠL:ℝ in atTop,
      let J := primeSupplyCount W L
      let P := paperCenteredPrimeBands (L^(199/200:ℝ)) W J
      let Q := truncatedPaddingSupply L
      ∀x B₀ η:ℝ, Real.exp (L^(1000:ℝ))≤x → 0≤B₀ → 0<η → η<Real.log 2 →
      ∀f g:ℕ→ℂ, UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      literalSupplyPowers W L f → literalSupplyPowers W L g →
      ∀h ℓ:ℕ, ∀[NeZero ℓ], ∀b:ZMod ℓ,
        0<h → (h:ℝ)≤L^(1/100:ℝ) → (ℓ:ℝ)≤L^(1/100:ℝ) →
        (ShortIntervalCondition B₀ L x η f ∨ ShortIntervalCondition B₀ L x η g) →
      ‖∑j∈paddingBinIndices L η,
        phasedNonrawBin P (boundedPaddingDivisors Q ⌊100*Real.log L⌋₊)
          actualPaddingCoefficient (numericalBinEligible L η j) f g ℓ b h
          (x*Real.exp ((j:ℝ)*η))‖ ≤
        (101*((ℓ:ℝ)*C_R*(1+B₀)*(2*(h:ℝ)+1)))*η⁻¹*(2:ℝ)^J*L^(-1/20:ℝ)*
          paddingTiltNormalizer Q * ∏j,primeHarmonicMass (P j) := by
  obtain ⟨C_R,hCR,hcenter⟩ := si_phased_centering_bins
  refine ⟨C_R,hCR,?_⟩
  intro W hW
  filter_upwards [hcenter,eventuallyPaperTupleSliceSupport W hW,
    eventually_paperPrimePoolMasses W hW,eventually_ge_atTop (1:ℝ)]
      with L hcore hsupport hmass hL
  dsimp only
  let J := primeSupplyCount W L
  let A := L^(199/200:ℝ)
  let P := paperCenteredPrimeBands A W J
  let Q := truncatedPaddingSupply L
  let R := boundedPaddingDivisors Q ⌊100*Real.log L⌋₊
  intro x B₀ η hx hB hη hηlog f g hf hg hfl hgl h ℓ _ b hh hhs hℓs hSI
  have hℓ : 0<ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hp : ∀j,∀p∈P j,p.Prime := paperCenteredPrimeBands_prime A W J
  have hd : ∀j k,k≠j → Disjoint (P j) (P k) :=
    paperCenteredPrimeBands_disjoint A W J
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW)
  have hm : ∀j,1≤primeHarmonicMass (P j) := fun j => (hmass.2.1 j).1
  have hQ : ∀p∈Q,p.Prime := fun p hp => truncatedPaddingSupply_prime hp
  have hR : ∀q∈R,0<q := fun q hq =>
    retainedPrimeDivisor_pos Q hQ (mem_filter.mp hq).1
  have hc : ∀q∈R,∀j,∀p∈P j,q.Coprime p := fun q hq j p hp =>
    literalPaperPaddingCoprimeColumn A W L J _ hq j hp
  have hu : ∀q∈R,∀I:Finset (Fin J),I.Nonempty →
      ∀y:(i:{i // i∉I})→P i, IsUnit ((q*∏i,(y i).val:ℕ):ZMod ℓ) := by
    intro q hq I hI y
    exact (literalPaperTupleDilationData L W hL hW f hfl ℓ hℓ hℓs q _ hq
      (fun i:{i // i∉I} => i.val) y).2.2
  have hlocal (v:ℕ→ℂ) (hv:literalSupplyPowers W L v) :
      ∀q∈R,∀I:Finset (Fin J),I.Nonempty →
        ∀y:(i:{i // i∉I})→P i, LocalUnitPowers v (q*∏i,(y i).val) := by
    intro q hq I hI y
    exact (literalPaperTupleDilationData L W hL hW v hv ℓ hℓ hℓs q _ hq
      (fun i:{i // i∉I} => i.val) y).2.1
  have hb := hcore J P hp hd hm R actualPaddingCoefficient hR
    (fun q _ => actualPaddingCoefficient_nonneg q) hc
    (numericalBinEligible L η) x B₀ η hx hB hη hηlog
    (numericalBinEligible_bin L η) f g hf hg h ℓ b hh hhs hu
    (hlocal f hfl) (hlocal g hgl) hsupport.2 hSI
  apply hb.trans
  have hmR := si_bounded_padding_mass_le Q hQ ⌊100*Real.log L⌋₊
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmR (by positivity))
    (prod_nonneg fun j _ => zero_le_one.trans (hm j))

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.literalPaperCenteringBins
