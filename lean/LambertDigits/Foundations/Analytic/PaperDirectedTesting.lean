import LambertDigits.Foundations.Analytic.DirectedTwoPhases
import LambertDigits.Foundations.Analytic.PaperBilinearTesting
import LambertDigits.Foundations.Analytic.FiniteBilinearOperatorTest

noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:directed, the actual directed padding block;
conjugating the left test makes its arithmetic factor exactly f, not its conjugate.
-/
def paperDirectedPaddingBlock (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0<h) (hL : 1≤L) (hW : 1≤W) (hshift : (h:ℝ)≤L^(1/100:ℝ))
    (ξ : ℕ→ℕ→ℂ) (f g : ℤ→ℂ) (a : ℤ) : ℂ :=
  let site := fun i : Fin ⌈Real.exp (103*L)⌉₊ => (i.val:ℤ)+a
  inner ℂ (paddingTestVector (truncatedPaddingSupply L) L site (fun n => star (f n)))
    (paperGraphDirectedOperator h l b W L η j hh hL hW hshift ξ a a
      (paddingTestVector (truncatedPaddingSupply L) L site g))

/-- Paper: as:directed, the exact two phases cost the
arithmetic mean of their two Hermitian bilinear forms.
-/
theorem directedTwoPhaseBilinearNorm {V : Type*} [Fintype V]
    (A B : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
    (v w : EuclideanSpace ℂ V) :
    ‖inner ℂ v (((1/2:ℂ) • (A-Complex.I • B)) w)‖ ≤
      (‖inner ℂ v (A w)‖+‖inner ℂ v (B w)‖)/2 := by
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    inner_smul_right,inner_sub_right]
  rw [norm_mul]
  norm_num only [norm_div,norm_one,Complex.norm_ofNat]
  have hb := norm_sub_le (inner ℂ v (A w)) (Complex.I*inner ℂ v (B w))
  simp only [norm_mul,Complex.norm_I,one_mul] at hb
  linarith

variable (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0<h) (hL : 1≤L) (hW : 1≤W) (hshift : (h:ℝ)≤L^(1/100:ℝ))
    (ξ : ℕ→ℕ→ℂ) (f g : ℤ→ℂ) (a : ℤ) (N : ℕ)

/-- Paper: as:directed, finite testing of both actual
phase families. The next uniform theorem discharges the displayed means and tails.
-/
theorem paperDirectedBlockAverageBound (hN : 0<N)
    (hξ : ∀d q,‖ξ d q‖≤1) (hf : ∀n,‖f n‖≤1) (hg : ∀n,‖g n‖≤1)
    (hV : ∀ i : Fin (primeSupplyCount W L),
      primeHarmonicMass (paperCenteredPrimeBands (L^(199/200:ℝ)) W
        (primeSupplyCount W L) i) ≤ 2*W)
    (B δ Z : ℝ) (hB : 0≤B)
    (hfmean : uniformAverage (fun x : Fin N =>
      ‖paddingTestVector (truncatedPaddingSupply L) L
        (fun i : Fin ⌈Real.exp (103*L)⌉₊ => (i.val:ℤ)+(a+(x.val:ℤ)))
        (fun n => star (f n))‖^2) ≤ Z)
    (hgmean : uniformAverage (fun x : Fin N =>
      ‖paddingTestVector (truncatedPaddingSupply L) L
        (fun i : Fin ⌈Real.exp (103*L)⌉₊ => (i.val:ℤ)+(a+(x.val:ℤ))) g‖^2) ≤ Z)
    (htail : uniformAverage (fun x : Fin N =>
      if B < ‖paperGraphCompression h l b W L η j hh hL hW hshift ξ
        (a+(x.val:ℤ)) (a+(x.val:ℤ))‖ then (1:ℝ) else 0) ≤ δ)
    (htailI : uniformAverage (fun x : Fin N =>
      if B < ‖paperGraphCompression h l b W L η j hh hL hW hshift
        (fun d q => Complex.I*ξ d q) (a+(x.val:ℤ)) (a+(x.val:ℤ))‖
      then (1:ℝ) else 0) ≤ δ) :
    uniformAverage (fun x : Fin N =>
      ‖paperDirectedPaddingBlock h l b W L η j hh hL hW hshift ξ f g (a+(x.val:ℤ))‖) ≤
      B*Z + ((⌈Real.exp (103*L)⌉₊:ℝ) * (2*Real.exp (4*primeSupplyCount W L)*
        (8*W)^primeSupplyCount W L) * (5:ℝ)^(400*Real.log L))*δ := by
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let v := fun x : Fin N => paddingTestVector (truncatedPaddingSupply L) L
    (fun i : Fin ⌈Real.exp (103*L)⌉₊ => (i.val:ℤ)+(a+(x.val:ℤ))) (fun n => star (f n))
  let w := fun x : Fin N => paddingTestVector (truncatedPaddingSupply L) L
    (fun i : Fin ⌈Real.exp (103*L)⌉₊ => (i.val:ℤ)+(a+(x.val:ℤ))) g
  let T := fun (ζ : ℕ→ℕ→ℂ) (x : Fin N) =>
    paperGraphCompression h l b W L η j hh hL hW hshift ζ
      (a+(x.val:ℤ)) (a+(x.val:ℤ))
  let D := (⌈Real.exp (103*L)⌉₊:ℝ) * (2*Real.exp (4*primeSupplyCount W L)*
    (8*W)^primeSupplyCount W L) * (5:ℝ)^(400*Real.log L)
  have hD : 0≤D := by dsimp only [D]; positivity
  have htest (ζ : ℕ→ℕ→ℂ) (hζ : ∀d q,‖ζ d q‖≤1)
      (ht : uniformAverage (fun x : Fin N => if B<‖T ζ x‖ then (1:ℝ) else 0)≤δ) :
      uniformAverage (fun x : Fin N => ‖inner ℂ (v x) (T ζ x (w x))‖) ≤ B*Z+D*δ := by
    have hb := (FiniteLaw.uniform (Fin N)).average_operator_bilinear_test
      (T ζ) v w B D Z δ hB hD
      (by simpa only [FiniteLaw.uniform_average] using hfmean)
      (by simpa only [FiniteLaw.uniform_average] using hgmean)
      (by simpa only [FiniteLaw.probability,FiniteLaw.uniform_average] using ht)
      (fun x _ => paperCompressionBilinearBound h l b W L η j hh hL hW hshift ζ
        (a+(x.val:ℤ)) (a+(x.val:ℤ)) hζ hV (fun n => star (f n)) g
        (fun n => by simpa only [norm_star] using hf n) hg)
    simpa only [FiniteLaw.uniform_average] using hb
  have hξI : ∀d q,‖Complex.I*ξ d q‖≤1 := by
    intro d q
    simpa only [norm_mul,Complex.norm_I,one_mul] using hξ d q
  have hb0 := htest ξ hξ htail
  have hb1 := htest (fun d q => Complex.I*ξ d q) hξI htailI
  have hp (x : Fin N) :
      ‖paperDirectedPaddingBlock h l b W L η j hh hL hW hshift ξ f g (a+(x.val:ℤ))‖ ≤
      (‖inner ℂ (v x) (T ξ x (w x))‖+
        ‖inner ℂ (v x) (T (fun d q => Complex.I*ξ d q) x (w x))‖)/2 := by
    unfold paperDirectedPaddingBlock
    dsimp only
    rw [paperGraphDirectedTwoHermitian]
    exact directedTwoPhaseBilinearNorm _ _ _ _
  have hm := (FiniteLaw.uniform (Fin N)).average_mono hp
  simp only [FiniteLaw.uniform_average] at hm
  have he : uniformAverage (fun x : Fin N =>
      (‖inner ℂ (v x) (T ξ x (w x))‖+
        ‖inner ℂ (v x) (T (fun d q => Complex.I*ξ d q) x (w x))‖)/2) =
      (uniformAverage (fun x : Fin N => ‖inner ℂ (v x) (T ξ x (w x))‖)+
        uniformAverage (fun x : Fin N =>
          ‖inner ℂ (v x) (T (fun d q => Complex.I*ξ d q) x (w x))‖))/2 := by
    unfold uniformAverage
    simp only [add_div,sum_add_distrib,← sum_div]
    ring
  rw [he] at hm
  change _ ≤ B*Z+D*δ
  linarith

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.directedTwoPhaseBilinearNorm
#print axioms LambertDigits.Foundations.Analytic.paperDirectedBlockAverageBound
