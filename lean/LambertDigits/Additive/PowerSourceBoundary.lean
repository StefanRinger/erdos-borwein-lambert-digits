import LambertDigits.Additive.PowerSourceExpansion
import LambertDigits.Additive.PowerPairParameters

/-! # The real nonlinear collision count and its exact source boundary -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Collision
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the literal finite full source sum before restoring its upper endpoint. -/
def powerPairFullCount (alpha : ℝ) (K : ℕ) (u : ℝ) : ℕ :=
  ∑kl∈powerExponentPairs alpha K,
    ((sample u).filter (fun n => omega n=kl.1 ∧
      omega (n+powerPairGap alpha kl)=kl.2)).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the complex Fourier source expression is the same real finite count. -/
theorem powerPairSourceCountEqReal (alpha : ℝ) (K : ℕ) (u : ℝ) :
    powerPairSourceCount alpha K u=
      (((2*powerPairFullCount alpha K u : ℕ) : ℝ)/u : ℂ) := by
  unfold powerPairSourceCount twoFrequencyCount powerPairFullCount
  push_cast
  rw [←sum_div]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the original ordered normalization is exactly twice the existing C_f. -/
theorem orderedSourceCountEqTwoCollision (f : ℕ → ℕ) (u : ℝ) :
    ((orderedSourcePairs f (sample u)).card : ℝ)/u=2*C_f f u := by
  rw [orderedSourcePairCardEqTwice]
  unfold C_f sample
  push_cast
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the finite full exponent sum lies between the retained original count
and that count plus the exact sum of endpoint gaps. -/
theorem powerPairFullCountBounds (alpha : ℝ) (K : ℕ) (u : ℝ) :
    (orderedSourcePairs (powerOmegaShift alpha)
      ((sample u).filter (fun n => omega n≤K))).card≤2*powerPairFullCount alpha K u ∧
    2*powerPairFullCount alpha K u≤
      (orderedSourcePairs (powerOmegaShift alpha)
        ((sample u).filter (fun n => omega n≤K))).card+
        2*∑kl∈powerExponentPairs alpha K,powerPairGap alpha kl := by
  rw [orderedPowerSourceExpansion]
  constructor
  · apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro kl hkl
    apply card_le_card
    intro n hn
    obtain ⟨hn,he1,he2,he3⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn,he1,he2⟩
  · have h := sum_le_sum (s:=powerExponentPairs alpha K)
      (fun kl _ => powerPairSourceEndpointBound alpha kl u)
    rw [sum_add_distrib] at h
    unfold powerPairFullCount
    nlinarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual full collision statistic differs from the Fourier source sum
only by the literal exponent tail and the actual endpoint gaps. -/
theorem powerCollisionSourceBoundary (alpha : ℝ) (K M : ℕ) {u : ℝ} (hu : 0<u)
    (hbound : ∀n∈sample u,powerOmegaShift alpha n≤M) :
    ‖((2*C_f (powerOmegaShift alpha) u : ℝ) : ℂ)-powerPairSourceCount alpha K u‖≤
      (2 : ℝ)*(M+1)*(((sample u).filter (fun n => K<omega n)).card : ℝ)/u+
        2*(∑kl∈powerExponentPairs alpha K,(powerPairGap alpha kl : ℝ))/u := by
  let A := (orderedSourcePairs (powerOmegaShift alpha) (sample u)).card
  let B := (orderedSourcePairs (powerOmegaShift alpha)
    ((sample u).filter (fun n => omega n≤K))).card
  let F := 2*powerPairFullCount alpha K u
  let T := 2*(M+1)*((sample u).filter (fun n => K<omega n)).card
  let E := 2*∑kl∈powerExponentPairs alpha K,powerPairGap alpha kl
  have hBA : B≤A := card_le_card
    (orderedSourcePairsMonotone _ (filter_subset _ _))
  have hAB : A≤B+T := by
    have h := orderedCollisionBadSourceLoss (powerOmegaShift alpha) (sample u)
      (fun n => K<omega n) M hbound
    convert h using 1
    simp only [B, T, not_lt]
    congr 3 <;> ext n <;> simp
  have hBF : B≤F := (powerPairFullCountBounds alpha K u).1
  have hFB : F≤B+E := (powerPairFullCountBounds alpha K u).2
  have hBA' : (B : ℝ)≤A := by exact_mod_cast hBA
  have hAB' : (A : ℝ)≤(B : ℝ)+(T : ℝ) := by exact_mod_cast hAB
  have hBF' : (B : ℝ)≤F := by exact_mod_cast hBF
  have hFB' : (F : ℝ)≤(B : ℝ)+(E : ℝ) := by exact_mod_cast hFB
  have hd : |(A : ℝ)-(F : ℝ)|≤(T : ℝ)+(E : ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith [Nat.cast_nonneg T (α := ℝ),Nat.cast_nonneg E (α := ℝ)]
  have he : ((2*C_f (powerOmegaShift alpha) u : ℝ) : ℂ)-powerPairSourceCount alpha K u=
      ((((A : ℝ)-(F : ℝ))/u : ℝ) : ℂ) := by
    rw [powerPairSourceCountEqReal,←orderedSourceCountEqTwoCollision]
    dsimp only [A,F]
    push_cast
    ring
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hu]
  refine (div_le_div_of_nonneg_right hd hu.le).trans_eq ?_
  dsimp only [T,E]
  push_cast
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the sum of actual endpoint gaps is negligible on every inner real scale. -/
theorem powerPairEndpointUniform {alpha : ℝ} (ha : 1/2<alpha) (ha3 : alpha<3)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (Real.sqrt X) X,
      2*(∑kl∈powerExponentPairs alpha (Nonlinear.exponentCap alpha X),
        (powerPairGap alpha kl : ℝ))/u≤ε := by
  have hr := (lambdaPowerOverSqrtTendsto 6).const_mul (2*(3*alpha+6)^2)
  simp only [mul_zero] at hr
  filter_upwards [powerPairGapPolynomialEventually ha ha3,
    lambda_tendsto.eventually_ge_atTop 1,eventually_gt_atTop (0 : ℝ),
    hr.eventually (ge_mem_nhds hε)] with X hgap hlam hX hrate
  intro u hu
  have hsqrt : 0<Real.sqrt X := Real.sqrt_pos.mpr hX
  have hu0 : 0<u := hsqrt.trans_le hu.1
  have hsum : (∑kl∈powerExponentPairs alpha (Nonlinear.exponentCap alpha X),
      (powerPairGap alpha kl : ℝ))≤(3*alpha+6)^2*(lambda X)^6 := by
    calc
      _ ≤ ∑_kl∈powerExponentPairs alpha (Nonlinear.exponentCap alpha X),(lambda X)^4 :=
        sum_le_sum (fun kl hkl => hgap kl hkl)
      _ = ((powerExponentPairs alpha (Nonlinear.exponentCap alpha X)).card : ℝ)*(lambda X)^4 := by simp
      _ ≤ ((3*alpha+6)^2*(lambda X)^2)*(lambda X)^4 :=
        mul_le_mul_of_nonneg_right (powerExponentPairCardBound ha hlam) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ 2*((3*alpha+6)^2*(lambda X)^6)/u :=
      div_le_div_of_nonneg_right (by linarith) hu0.le
    _ ≤ 2*((3*alpha+6)^2*(lambda X)^6)/Real.sqrt X :=
      div_le_div_of_nonneg_left (by positivity) hsqrt hu.1
    _ = 2*(3*alpha+6)^2*((lambda X)^6/Real.sqrt X) := by ring
    _ ≤ ε := hrate

end LambertDigits.Additive
