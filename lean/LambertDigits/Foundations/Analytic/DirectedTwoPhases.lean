import LambertDigits.Foundations.Analytic.PaperGraphCompressionData

noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
variable {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]

/-- Paper: as:directed, numerical phase scaling commutes
with the actual increasing-edge matrix, before taking its adjoint.
-/
theorem forwardPhaseMatrixScale (site:V→ℤ) (Q:Finset ℕ) (tuple:D→ℕ)
    (h:ℕ) (gate:D→ℤ→ℤ→Prop) (weight:SignedStep→ℤ→ℝ)
    (ξ:D→ℕ→ℂ) (z:ℂ) (d:D) :
    forwardPhaseMatrix site Q tuple h gate weight (fun d q => z*ξ d q) d =
      z • forwardPhaseMatrix site Q tuple h gate weight ξ d := by
  ext i j
  simp only [Matrix.smul_apply,forwardPhaseMatrix,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro q hq
  split_ifs <;> ring

/-- Paper: as:directed, the two literal phase families ξ
and iξ recover precisely the increasing matrix U=(-iB1)/2.
-/
theorem forwardPhaseMatrixTwoHermitian (site:V→ℤ) (Q:Finset ℕ) (tuple:D→ℕ)
    (h:ℕ) (gate:D→ℤ→ℤ→Prop) (weight:SignedStep→ℤ→ℝ)
    (ξ:D→ℕ→ℂ) (d:D) :
    forwardPhaseMatrix site Q tuple h gate weight ξ d =
      (1/2:ℂ) • (hermitianPhaseMatrix site Q tuple h gate weight ξ d -
        Complex.I • hermitianPhaseMatrix site Q tuple h gate weight
          (fun d q => Complex.I*ξ d q) d) := by
  unfold hermitianPhaseMatrix
  rw [forwardPhaseMatrixScale]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.conjTranspose_apply,
    smul_eq_mul,star_mul,Complex.star_def,Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Paper: as:directed, matrix-to-operator conversion
preserves the exact complex linear combination used for directed testing.
-/
theorem directedMatrixOperatorLinear (A B:Matrix V V ℂ) (a b:ℂ) :
    matrixOperator (a • A+b • B) = a • matrixOperator A+b • matrixOperator B := by
  ext v i
  simp only [matrixOperator_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,PiLp.add_apply,PiLp.smul_apply,
    add_mul,sum_add_distrib,mul_assoc,mul_sum]

/-- Paper: as:directed, the actual projected increasing
operator; the degree cut is retained on both endpoints.
-/
def paperGraphDirectedOperator (h l b:ℕ) (W L η:ℝ) (j:ℤ)
    (hh:0<h) (hL:1≤L) (hW:1≤W) (hshift:(h:ℝ)≤L^(1/100:ℝ))
    (ξ:ℕ→ℕ→ℂ) (arithmeticOrigin progressionOrigin:ℤ) :
    EuclideanSpace ℂ (Fin ⌈Real.exp (103*L)⌉₊) →L[ℂ]
      EuclideanSpace ℂ (Fin ⌈Real.exp (103*L)⌉₊) :=
  let proj := coordinateProjection (paperGraphDegreeKeep W L arithmeticOrigin)
  proj * (∑d:graphTuples W L,
    matrixOperator (graphForwardMatrix h l b W L η j hh hL hW hshift ξ
      arithmeticOrigin progressionOrigin d)) * proj

/-- Paper: as:directed, the exact two-phase identity on
the actual projected paper operators, without an extra factor of two.
-/
theorem paperGraphDirectedTwoHermitian (h l b:ℕ) (W L η:ℝ) (j:ℤ)
    (hh:0<h) (hL:1≤L) (hW:1≤W) (hshift:(h:ℝ)≤L^(1/100:ℝ))
    (ξ:ℕ→ℕ→ℂ) (arithmeticOrigin progressionOrigin:ℤ) :
    paperGraphDirectedOperator h l b W L η j hh hL hW hshift ξ
      arithmeticOrigin progressionOrigin =
      (1/2:ℂ) • (paperGraphCompression h l b W L η j hh hL hW hshift ξ
        arithmeticOrigin progressionOrigin -
        Complex.I • paperGraphCompression h l b W L η j hh hL hW hshift
          (fun d q => Complex.I*ξ d q) arithmeticOrigin progressionOrigin) := by
  have hmatrix (d:graphTuples W L) := forwardPhaseMatrixTwoHermitian
    (fun i:Fin ⌈Real.exp (103*L)⌉₊ => (i.val:ℤ))
    (boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100*Real.log L⌋₊)
    (graphTupleProduct W L) h
    (fun d n m => progressionEdgeGate h l b (graphTupleProduct W L d)
      (n+progressionOrigin) (m+progressionOrigin))
    (fun t n => graphWeight h W L η j hh hL hW hshift t (n+arithmeticOrigin))
    (fun d q => ξ (graphTupleProduct W L d) q) d
  let U := graphForwardMatrix h l b W L η j hh hL hW hshift ξ
    arithmeticOrigin progressionOrigin
  let U1 := graphForwardMatrix h l b W L η j hh hL hW hshift
    (fun d q => Complex.I*ξ d q) arithmeticOrigin progressionOrigin
  have hop (d:graphTuples W L) : matrixOperator (U d) =
      (1/2:ℂ) • matrixOperator (U d+(U d).conjTranspose) +
      (-Complex.I/2:ℂ) • matrixOperator (U1 d+(U1 d).conjTranspose) := by
    have he : U d = (1/2:ℂ) • (U d+(U d).conjTranspose) +
        (-Complex.I/2:ℂ) • (U1 d+(U1 d).conjTranspose) := by
      have hm := hmatrix d
      change U d = (1/2:ℂ) • ((U d+(U d).conjTranspose) -
        Complex.I • (U1 d+(U1 d).conjTranspose)) at hm
      calc
        U d = (1/2:ℂ) • ((U d+(U d).conjTranspose) -
          Complex.I • (U1 d+(U1 d).conjTranspose)) := hm
        _ = _ := by
          ext i k
          simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
          ring
    calc
      _ = matrixOperator ((1/2:ℂ) • (U d+(U d).conjTranspose) +
          (-Complex.I/2:ℂ) • (U1 d+(U1 d).conjTranspose)) := congrArg matrixOperator he
      _ = _ := directedMatrixOperatorLinear _ _ _ _
  have hsum : (∑d,matrixOperator (U d)) =
      (1/2:ℂ) • (∑d,matrixOperator (U d+(U d).conjTranspose)) +
      (-Complex.I/2:ℂ) • (∑d,matrixOperator (U1 d+(U1 d).conjTranspose)) := by
    simp_rw [hop]
    rw [sum_add_distrib,←smul_sum,←smul_sum]
  let proj := coordinateProjection (paperGraphDegreeKeep W L arithmeticOrigin)
  change proj * (∑d,matrixOperator (U d)) * proj =
    (1/2:ℂ) • (proj * (∑d,matrixOperator (U d+(U d).conjTranspose)) * proj -
      Complex.I • (proj * (∑d,matrixOperator (U1 d+(U1 d).conjTranspose)) * proj))
  rw [hsum]
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,smul_sub,smul_smul]
  module

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.forwardPhaseMatrixScale
#print axioms LambertDigits.Foundations.Analytic.forwardPhaseMatrixTwoHermitian
#print axioms LambertDigits.Foundations.Analytic.directedMatrixOperatorLinear
#print axioms LambertDigits.Foundations.Analytic.paperGraphDirectedTwoHermitian
