import LambertDigits.Foundations.Analytic.RealZeroClass

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
set_option backward.isDefEq.respectTransparency false

/-- Paper: zero:nohit, the actual probability of Z=0 on the real residue-class source.
-/
def zeroNoHitProbability {a:ℕ} (f:ZeroWindow) (d:MStarDataDiv a) (c r t:ℕ)
    (N:ℝ) (s:Fin (supportModulus f.w)) : ℝ :=
  (((probe N (supportModulus f.w) s).filter (fun n=>f.Z d c r t n=0)).card:ℝ)/
    (probe N (supportModulus f.w) s).card

/-- Paper: zero:nohit, exact normalization of the finite Bonferroni mass.
-/
theorem zeroNoHitMassEqProbability {a:ℕ} (f:ZeroWindow) (d:MStarDataDiv a)
    (c r t:ℕ) (N:ℝ) (s:Fin (supportModulus f.w)) :
    classNoHitMass (probe N (supportModulus f.w) s) (Ioc 0 f.S)
      (fun _=>1/((probe N (supportModulus f.w) s).card:ℝ)) (f.H d c r t)=
      zeroNoHitProbability f d c r t N s := by
  unfold classNoHitMass zeroNoHitProbability
  simp only [mul_ite,mul_one,mul_zero,←sum_filter,classHitCount,ZeroWindow.Z,
    sum_const,nsmul_eq_mul]
  ring

/-- Paper: zero:nohit, each retained one-site probability is at most one.
-/
theorem zeroModelHitLeOne {a:ℕ} (f:ZeroWindow) (d:MStarDataDiv a) (c r t s j:ℕ) :
    f.modelHit d c r t s j≤1 := by
  let μ:=primeSubsetLaw (f.primeWindow d)
    (fun p=>(f.primeWindow_prime d p.val p.property).pos)
  calc
    _≤∑D:Finset ↥(f.primeWindow d),μ.mass D := by
      apply sum_le_sum
      intro D _
      exact mul_le_of_le_one_right (μ.nonneg D) (f.hitFactor_bounds d c r t s j D).2
    _=1 := by
      have hn : (∑' D : Finset ↥(f.primeWindow d), μ.mass D) = 1 := μ.sum.tsum_eq
      simpa only [tsum_fintype] using hn

/-- Paper: zero:nohit, the finite no-hit comparison with the exact two exponential factors.
-/
theorem zeroNoHitFinite {a c:ℕ} (f:ZeroWindow) (d:MStarDataDiv a) (hc:2≤c)
    (r t:ℕ) (N:ℝ) (k u:ℕ) (hsieve:f.SieveSetup N k u) (hk:1≤k)
    (hS:∀p∈d.S₀,p≤f.w) (s:Fin (supportModulus f.w))
    (hmean:(∑j∈Ioc 0 f.S,f.modelHit d c r t s.val j)≤(k:ℝ)/10)
    (ε₁:ℝ) (hε₁:0≤ε₁) :
    (∏j∈Ioc 0 f.S,(1-f.modelHit d c r t s.val j))-
      2*Real.exp (-2*(k:ℝ))-2*ε₁*Real.exp ((k:ℝ)/10)-
      f.tupleRemainder N k*(∑m∈range (2*k),((Ioc 0 f.S).card.choose m:ℝ))≤
      zeroNoHitProbability f d c r t N s := by
  let J:=Ioc 0 f.S
  let p:=f.modelHit d c r t s.val
  let E:=Real.exp (-100*(k:ℝ))
  let R:=f.tupleRemainder N k
  have hp0 : ∀j∈J,0≤p j := fun j _=>f.modelHit_nonneg d c r t s.val j
  have hp1 : ∀j∈J,p j≤1 := fun j _=>zeroModelHitLeOne f d c r t s.val j
  have hraw:=class_noHit_lower_of_tuples (probe N (supportModulus f.w) s) J
    (fun _=>1/((probe N (supportModulus f.w) s).card:ℝ)) (f.H d c r t) p k E R
    (fun _ _=>by positivity) hp0 hp1 (by
      intro m hm T hT
      have ht:=mem_powersetCard.mp hT
      exact f.hit_tuple_relative d c r t N k u hsieve hS s T ht.1
        (ht.2.trans_le (Nat.le_of_lt (mem_range.mp hm))))
  rw [zeroNoHitMassEqProbability] at hraw
  have htail : (∑j∈J,p j)^(2*k)/((2*k).factorial:ℝ)≤Real.exp (-2*(k:ℝ)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,neg_mul] using
      class_factorial_small_mean (sum_nonneg hp0) (by omega : 0<2*k)
        (by push_cast; linarith)
  have he:=class_total_moment_error_le J p (2*k) E R (Real.exp_pos _).le hp0
  have hexp : E*Real.exp (∑j∈J,p j)≤Real.exp (-2*(k:ℝ)) := by
    calc
      _≤E*Real.exp ((k:ℝ)/10) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmean) (Real.exp_pos _).le
      _≤Real.exp (-2*(k:ℝ)) := by
        dsimp only [E]
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hk0 : (0:ℝ)≤k := Nat.cast_nonneg k
        linarith
  have hpos : 0≤2*ε₁*Real.exp ((k:ℝ)/10) := by positivity
  dsimp only [J,p,E,R] at hraw htail he hexp ⊢
  nlinarith

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.zeroNoHitMassEqProbability
#print axioms LambertDigits.Foundations.Analytic.zeroModelHitLeOne
#print axioms LambertDigits.Foundations.Analytic.zeroNoHitFinite
