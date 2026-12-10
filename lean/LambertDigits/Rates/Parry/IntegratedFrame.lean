import LambertDigits.Rates.CeilingPositions
import LambertDigits.Rates.GoodDilation

/-! # The finite quantitative frame for a measurable family of alphabets

The entropy capacity of the actual alphabet is
kept separate from the entropy rate. The parameter space is equipped with
its actual probability measure, and recovery is integrated over that space.
-/
noncomputable section
open Finset Real MeasureTheory LambertDigits.Foundations.Entropy
open scoped Classical
namespace LambertDigits.Rates.Parry

/-- Actual integrated entropy of the literal dyadic names. -/
def integratedWordEntropy {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (a : Θ → ℕ → ℕ) (ell : ℕ) (Y : ℝ) : ℝ :=
  ∫ θ, empiricalNamesEntropy (a θ) ell Y ∂μ

/-- The sharp position comparison with an arbitrary finite name alphabet. -/
theorem row_entropy_capacity {Θ : Type*} (S : FrameworkScale Θ)
    (a : ℕ → ℕ) (C : Finset (Fin S.ell → ℕ)) (K : ℕ)
    (hC : C.card ≤ K) (hnames : ∀ m, name a S.ell m ∈ C)
    {Y : ℝ} (hY : 2 ≤ Y)
    (hp : ∀ s ω, 0 ≤ S.p s ω) (hs : ∀ s, HasSum (S.p s) 1)
    (hN : 2*(frameworkModulus S.D : ℝ) ≤ S.N Y)
    (hsource : ∀ s n, imageMass (S.p s) (S.source s) n =
      uniformMass (residueClassesSample (S.N Y) (frameworkModulus S.D) s) n)
    (d : ↥(dilations S.D)) :
    discreteEntropyBit S.mixedMass (fun x=>name a S.ell (S.start x.1 x.2 d)) ≤
      empiricalNamesEntropy a S.ell (S.N Y/(d.val : ℝ))+
        (1+LambertDigits.Rates.positionsError S Y*logb 2 K) := by
  have hV : 1 ≤ S.N Y/(d.val : ℝ) :=
    (by linarith : 1≤Y).trans (split_framework_scale_ge S (by linarith) d)
  let T := LambertDigits.Averages.dyadicSample (S.N Y/(d.val : ℝ)) hV
  have he := discrete_entropy_bit_coarse_alphabet
    (uniform_mixed_mass_nonneg S.p hp) (samples_mass_nonneg T)
    (uniform_mixed_mass_has_sum (framework_modulus_pos S.D) S.p hp hs)
    (samples_mass_has_sum T)
    (fun x=>name a S.ell (S.start x.1 x.2 d)) (name a S.ell) C
    (fun _=>hnames _) hnames hC (ε := LambertDigits.Rates.positionsError S Y) ?_
  · rw [discrete_entropy_bit_sample,
      ←empirical_names_entropy_eq_dyadic_sample a S.ell (S.N Y/(d.val : ℝ)) hV] at he
    have hu := (abs_le.mp he).2
    change discreteEntropyBit (uniformMixedMass S.p) _ ≤ _
    linarith
  · intro F
    rw [image_mass_sample]
    exact LambertDigits.Rates.framework_positions_comparison S hp hs hN hY hsource d
      (fun n=>F (name a S.ell n)) true

/-- Subadditivity with the arbitrary capacity used in the Pisot frame. -/
theorem joint_entropy_capacity {Θ : Type*} (S : FrameworkScale Θ)
    (a : Θ → ℕ → ℕ) (θ : Θ) (C : Finset (Fin S.ell → ℕ)) (K : ℕ)
    (hC : C.card ≤ K) (hnames : ∀ m, name (a θ) S.ell m ∈ C)
    {Y : ℝ} (hY : 2 ≤ Y)
    (hp : ∀ s ω, 0 ≤ S.p s ω) (hs : ∀ s, HasSum (S.p s) 1)
    (hN : 2*(frameworkModulus S.D : ℝ) ≤ S.N Y)
    (hsource : ∀ s n, imageMass (S.p s) (S.source s) n =
      uniformMass (residueClassesSample (S.N Y) (frameworkModulus S.D) s) n) :
    discreteEntropyBit S.mixedMass (S.trueNames a θ) ≤
      (∑ d : ↥(dilations S.D), empiricalNamesEntropy (a θ) S.ell (S.N Y/(d.val : ℝ)))+
        (S.M : ℝ)*(1+LambertDigits.Rates.positionsError S Y*logb 2 K) := by
  have hsub := discrete_entropy_bit_pi_le_sum
    (uniform_mixed_mass_nonneg S.p hp)
    (uniform_mixed_mass_has_sum (framework_modulus_pos S.D) S.p hp hs)
    (S.trueNames a θ) (fun _=>C) (fun x d=>hnames _)
  have hrows := sum_le_sum (s := (univ : Finset ↥(dilations S.D)))
    (fun d _=>row_entropy_capacity S (a θ) C K hC hnames hY hp hs hN hsource d)
  have hmass : S.mixedMass=uniformMixedMass S.p := by funext x; rfl
  rw [←hmass] at hsub
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at hrows
  exact hsub.trans (by simpa only [FrameworkScale.M,FrameworkScale.trueNames,mul_add,mul_one] using hrows)

/-- The error in the integrated Pisot frame, with the literal alphabet capacity. -/
def integratedFrameError {Θ : Type*} (S : FrameworkScale Θ) (K : ℕ)
    (h Y δ εW εR εG : ℝ) : ℝ :=
  εG*h+(δ+LambertDigits.Rates.positionsError S Y)*(logb 2 K/S.ell)+εW+εR+
    2/S.ell+(logb 2 K/S.ell-h)

/-- The average integrated alphabet deficit is
bounded by the stated error, from exactly the finite Q1--Q5 inputs. -/
theorem integrated_frame_mean_deficit {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (S : FrameworkScale Θ)
    (a : Θ → ℕ → ℕ) (C : Θ → Finset (Fin S.ell → ℕ)) (K : ℕ)
    (hC : ∀ θ, (C θ).card ≤ K) (hnames : ∀ θ m, name (a θ) S.ell m ∈ C θ)
    (hmeas : ∀ m, Measurable (fun θ=>a θ m))
    (hD : 0 < S.D) (hell : 0 < S.ell) {Y : ℝ} (hY : 2 ≤ Y)
    (hp : ∀ s ω, 0 ≤ S.p s ω) (hs : ∀ s, HasSum (S.p s) 1)
    (hN : 2*(frameworkModulus S.D : ℝ) ≤ S.N Y)
    (hsource : ∀ s n, imageMass (S.p s) (S.source s) n =
      uniformMass (residueClassesSample (S.N Y) (frameworkModulus S.D) s) n)
    (hW : ∀ s ω, S.W s ω ∈ S.restAlphabet)
    (hA : ∀ θ s w z d, S.modelName θ s w z d ∈ C θ)
    (hg : ∀ s w e, 0 ≤ S.gain s w e)
    (hatom : ∀ θ s w c e,
      (∑' ω, if S.modelName θ s w (S.zStar s ω)=c ∧
        S.eta s w (S.zStar s ω)=e then S.p s ω else 0) ≤
      (∑' ω, if S.eta s w (S.zStar s ω)=e then S.p s ω else 0)*
        (2 : ℝ)^(-S.gain s w e))
    (hI : Integrable (fun θ=>discreteEntropyBit S.mixedMass (S.trueNames a θ)) μ)
    (hR : Integrable (fun θ=>conditionalEntropyBit S.mixedMass
      (S.reconstructedNames θ) (S.trueNames a θ)) μ)
    {h δ εW εR εG : ℝ}
    (hQ1 : ∀ s, (∑' ω, if S.Z s ω≠S.zStar s ω then S.p s ω else 0)≤δ)
    (hQ2 : S.meanRemainderEntropy≤εW*S.M*S.ell)
    (hQ3 : S.reconstructionCost μ a≤εR*S.M*S.ell)
    (hQ5 : (1-εG)*S.M*S.ell*h≤S.middleGain) :
    ((∑ d : ↥(dilations S.D),
      (logb 2 K/S.ell-integratedWordEntropy μ a S.ell (S.N Y/(d.val : ℝ))/S.ell)) /
        S.M) ≤ integratedFrameError S K h Y δ εW εR εG := by
  let η := LambertDigits.Rates.positionsError S Y
  have hgain := framework_integrated_gain μ S a C hp hs hA hnames
    (fun θ=>framework_mixture_entropy S θ (C θ) K (hC θ) hp hs hW (hA θ) hg (hatom θ) hQ1)
    hI hR
  have hEI (V : ℝ) := empirical_names_entropy_integrable μ a hmeas S.ell V C hnames K hC
  have hsumI := integrable_finsetSum (univ : Finset ↥(dilations S.D))
    (fun d _=>hEI (S.N Y/(d.val : ℝ)))
  have hrows := integral_mono hI
    (hsumI.add (integrable_const ((S.M : ℝ)*(1+η*logb 2 K))))
    (fun θ=>joint_entropy_capacity S a θ (C θ) K (hC θ) (hnames θ) hY hp hs hN hsource)
  simp only [Pi.add_apply] at hrows
  rw [integral_add hsumI (integrable_const _),
    integral_finsetSum univ (fun d _=>hEI (S.N Y/(d.val : ℝ))),integral_const] at hrows
  simp only [probReal_univ,smul_eq_mul,one_mul] at hrows
  have hbound :
      (1-εG)*(S.M : ℝ)*S.ell*h-εW*S.M*S.ell-(1+δ*S.M*logb 2 K) ≤
      (∑ d : ↥(dilations S.D),integratedWordEntropy μ a S.ell (S.N Y/(d.val : ℝ)))+
        S.M*(1+η*logb 2 K)+εR*S.M*S.ell := by
    dsimp only [integratedWordEntropy]
    linarith
  have hM : (1 : ℝ)≤S.M := by exact_mod_cast dilations_card_pos hD
  have hMp : (0 : ℝ)<S.M := by linarith
  have hellR : (0 : ℝ)<S.ell := by exact_mod_cast hell
  have hlow :
      (logb 2 K/S.ell-integratedFrameError S K h Y δ εW εR εG)*
        ((S.M : ℝ)*S.ell) ≤
      ∑ d : ↥(dilations S.D),integratedWordEntropy μ a S.ell (S.N Y/(d.val : ℝ)) := by
    have heq :
        (logb 2 K/S.ell-integratedFrameError S K h Y δ εW εR εG)*
          ((S.M : ℝ)*S.ell) =
        (1-εG)*(S.M : ℝ)*S.ell*h-εW*S.M*S.ell-δ*S.M*logb 2 K-
          η*S.M*logb 2 K-εR*S.M*S.ell-2*S.M := by
      unfold integratedFrameError
      dsimp [η]
      field_simp [hellR.ne']
      <;> ring
    rw [heq]
    linarith
  have hd := (le_div_iff₀ (mul_pos hMp hellR)).mpr hlow
  have heq :
      ((∑ d : ↥(dilations S.D),
        (logb 2 K/S.ell-integratedWordEntropy μ a S.ell (S.N Y/(d.val : ℝ))/S.ell))/S.M) =
      logb 2 K/S.ell-
        (∑ d : ↥(dilations S.D),integratedWordEntropy μ a S.ell (S.N Y/(d.val : ℝ)))/
          ((S.M : ℝ)*S.ell) := by
    rw [sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    rw [←sum_div]
    change ((S.M : ℝ)*(logb 2 K/S.ell)-_)/S.M=_
    field_simp [hMp.ne',hellR.ne']
    <;> ring
  rw [heq]
  linarith

#print axioms integrated_frame_mean_deficit
end LambertDigits.Rates.Parry
