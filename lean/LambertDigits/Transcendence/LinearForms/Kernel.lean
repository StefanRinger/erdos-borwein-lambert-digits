import LambertDigits.Transcendence.LinearForms.Assumptions

/-!
# Combining the explicitly named CW components

The terminal contradiction is obtained from the actual established
dyadic polynomial conclusion. The auxiliary function, value gap,
analytic propagation, and parity selection remain visible parameters
until the corresponding propositions are independently established.
-/

noncomputable section

open scoped BigOperators

namespace LambertDigits.Transcendence.LinearForms

open LambertDigits.Resonance.Geometry.Converse

/-- The order-(0,0) jet at a natural-number point agrees exactly
with the algebraic exponential value in the concluding module. -/
theorem cwJet_zero_zero_nat (b : BakerPair) (P : CWParameters)
    (p : ℤ) (q J : ℕ) (c : CWCoefficients P) (s : ℕ) :
    cwJet b P p q J 0 0 c (s : ℝ) =
      dyadicExponentialValue P.R P.M P.L J
        (fun t i j => (c t i j : ℝ)) (b.u : ℝ) (b.v : ℝ) s := by
  unfold cwJet dyadicExponentialValue
  simp only [Nat.mul_zero, pow_zero, inv_one, one_mul, Function.iterate_zero,
    id_eq, mul_one]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hexp :
      Real.exp ((((i : ℕ) : ℝ) * Real.log (b.u : ℝ) +
        ((j : ℕ) : ℝ) * Real.log (b.v : ℝ)) * (s : ℝ)) =
      (b.u : ℝ) ^ ((i : ℕ) * s) * (b.v : ℝ) ^ ((j : ℕ) * s) := by
    rw [show ((((i : ℕ) : ℝ) * Real.log (b.u : ℝ) +
      ((j : ℕ) : ℝ) * Real.log (b.v : ℝ)) * (s : ℝ)) =
      (((i : ℕ) * s : ℕ) : ℝ) * Real.log (b.u : ℝ) +
      (((j : ℕ) * s : ℕ) : ℝ) * Real.log (b.v : ℝ) by push_cast; ring]
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by linarith [b.u_gt_one]),
      Real.exp_log (by linarith [b.v_gt_one])]
  rw [hexp]
  ring

/-- Full CW conclusion from the lattice invariant, without a new concluding assumption. -/
theorem cw_terminal_contradiction (b : BakerPair) (P : CWParameters)
    (p : ℤ) (q : ℕ) (c : CWCoefficients P)
    (hP : CWParameterFacts P) (hs : cwSupport P P.last c)
    (hc : cwNonzero P c) (hj : cwIntegerJets b P p q P.last c) : False := by
  apply dyadic_terminal_contradiction
    (fun t i j => (c t i j : ℝ)) (b.u : ℝ) (b.v : ℝ)
    (R := P.R) (M := P.M) (L := P.L) (J := P.last) (S := P.S)
  · intro t i j hij
    change (c t i j : ℝ) = 0
    rw [hs t i j hij, Int.cast_zero]
  · obtain ⟨t, i, j, h⟩ := hc
    refine ⟨t, i, j, ?_⟩
    exact_mod_cast h
  · exact hP.support_ends
  · exact hP.roots_exceed_degree
  · intro s hs hodd
    rw [← cwJet_zero_zero_nat b P p q P.last c s]
    exact hj 0 0 s (by simpa using hP.T_pos) hs hodd

/-- The arithmetic value gap and a strictly smaller analytic bound
give exact new zeros. This is purely an order argument. -/
theorem cw_halfJets_of_gap_and_upper
    (b : BakerPair) (P : CWParameters) (p : ℤ) (q J : ℕ)
    (c : CWCoefficients P) {lower upper : ℝ} (hsep : upper < lower)
    (hgap : ∀ r k s : ℕ, (r + k) * 2 ^ (J + 1) < P.T →
      s < 2 ^ (J + 1) * P.S → Odd s →
      cwJet b P p q J r k c ((s : ℝ) / 2) = 0 ∨
        lower ≤ |cwJet b P p q J r k c ((s : ℝ) / 2)|)
    (hupper : ∀ r k s : ℕ, (r + k) * 2 ^ (J + 1) < P.T →
      s < 2 ^ (J + 1) * P.S → Odd s →
      |cwJet b P p q J r k c ((s : ℝ) / 2)| ≤ upper) :
    cwHalfIntegerJets b P p q J c := by
  intro r k s hr hs ho
  rcases hgap r k s hr hs ho with hz | hl
  · exact hz
  · exact False.elim ((not_le_of_gt hsep) (hl.trans (hupper r k s hr hs ho)))

/-- Finite induction maintains the same coefficient bound at every
stage. The chosen parity slice may vary with the stage, but not with
individual jet indices. -/
theorem cw_descent_contradiction
    (hK : kummerParitySeparation)
    (b : BakerPair) (P : CWParameters) (p : ℤ) (q : ℕ) (hq : 1 ≤ q)
    (K : ℝ) (hP : CWParameterFacts P)
    (hinit : ∃ c : CWCoefficients P, cwSupport P 0 c ∧ cwNonzero P c ∧
      cwCoefficientBound P c K ∧ cwIntegerJets b P p q 0 c)
    (hhalf : ∀ J : ℕ, J < P.last → ∀ c : CWCoefficients P,
      cwSupport P J c → cwCoefficientBound P c K → cwIntegerJets b P p q J c →
        cwHalfIntegerJets b P p q J c) : False := by
  have hstage : ∀ J : ℕ, J ≤ P.last →
      ∃ c : CWCoefficients P, cwSupport P J c ∧ cwNonzero P c ∧
        cwCoefficientBound P c K ∧ cwIntegerJets b P p q J c := by
    intro J
    induction J with
    | zero =>
      intro _
      exact hinit
    | succ J ih =>
      intro hJ
      obtain ⟨c, hs, hc, hb, hj⟩ := ih (by omega)
      exact hK b P p q hq J c K hs hc hb (hhalf J (by omega) c hs hb hj)
  obtain ⟨c, hs, hc, _hb, hj⟩ := hstage P.last le_rfl
  exact cw_terminal_contradiction b P p q c hP hs hc hj

/-- Together, the algebraic and analytic contracts give the strict
exponential-in-log-B lower bound. No saturation is needed here. -/
theorem cw_lower_bound_at
    (hK : kummerParitySeparation)
    (b : BakerPair) (ν : ℕ) (B a_c g : ℝ)
    (p : ℤ) (q : ℕ) (hq : 1 ≤ q)
    (hP : CWParameterFacts (cwParameters b.degree ν B))
    (hsep : g * cwScale ν 7 B < cwScale ν 8 B / 1000)
    (hinit : let P := cwParameters b.degree ν B
      ∃ c : CWCoefficients P, cwSupport P 0 c ∧ cwNonzero P c ∧
        cwCoefficientBound P c (Real.exp (a_c * cwScale ν 7 B)) ∧
        cwIntegerJets b P p q 0 c)
    (hgap : let P := cwParameters b.degree ν B
      ∀ J : ℕ, J < P.last → ∀ c : CWCoefficients P,
        cwSupport P J c → cwCoefficientBound P c (Real.exp (a_c * cwScale ν 7 B)) →
        ∀ r k s : ℕ, (r + k) * 2 ^ (J + 1) < P.T →
          s < 2 ^ (J + 1) * P.S → Odd s →
          cwJet b P p q J r k c ((s : ℝ) / 2) = 0 ∨
            Real.exp (-g * cwScale ν 7 B) ≤
              |cwJet b P p q J r k c ((s : ℝ) / 2)|)
    (hupper : |cwLinearForm b p q| ≤ Real.exp (-cwScale ν 9 B) →
      let P := cwParameters b.degree ν B
      ∀ J : ℕ, J < P.last → ∀ c : CWCoefficients P,
        cwSupport P J c → cwCoefficientBound P c (Real.exp (a_c * cwScale ν 7 B)) →
        cwIntegerJets b P p q J c →
        ∀ r k s : ℕ, (r + k) * 2 ^ (J + 1) < P.T →
          s < 2 ^ (J + 1) * P.S → Odd s →
          |cwJet b P p q J r k c ((s : ℝ) / 2)| ≤
            Real.exp (-(cwScale ν 8 B / 1000))) :
    Real.exp (-cwScale ν 9 B) < |cwLinearForm b p q| := by
  by_contra h
  have hsmall : |cwLinearForm b p q| ≤ Real.exp (-cwScale ν 9 B) := le_of_not_gt h
  apply cw_descent_contradiction hK b (cwParameters b.degree ν B) p q hq
    (Real.exp (a_c * cwScale ν 7 B)) hP hinit
  intro J hJ c hs hb hj
  apply cw_halfJets_of_gap_and_upper b (cwParameters b.degree ν B) p q J c
    (lower := Real.exp (-g * cwScale ν 7 B))
    (upper := Real.exp (-(cwScale ν 8 B / 1000)))
  · apply Real.exp_lt_exp.mpr
    nlinarith
  · exact hgap J hJ c hs hb
  · exact hupper hsmall J hJ c hs hb hj

/-- Quantifiers are combined in the prescribed order: a_c, g,
minimum value, ν, height threshold, then p and q. -/
theorem cw_uniform_logarithmic_bound
    (hH : feldmanAuxiliaryFunction) (hG : algebraicValueGap)
    (hE : analyticHalfLatticeStep) (hK : kummerParitySeparation)
    (hP : cwParameterArithmetic) (b : BakerPair) :
    ∃ ν : ℕ, 2 ≤ ν ∧ ∃ B₀ : ℝ, 2 ≤ B₀ ∧
      ∀ B : ℝ, B₀ ≤ B → ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
        logarithmicHeight p q ≤ B →
        Real.exp (-cwScale ν 9 B) < |cwLinearForm b p q| := by
  obtain ⟨a_c, ha, NH, hNH, hH⟩ := hH b
  obtain ⟨g, hg, NG, hNG, hG⟩ := hG b a_c ha
  obtain ⟨NE, hNE, hE⟩ := hE b a_c ha
  let N := max NH (max NG NE)
  have hN2 : 2 ≤ N := hNH.trans (le_max_left _ _)
  obtain ⟨ν, hν, hP⟩ := hP b.degree (by have := b.degree_pos; omega) g hg N hN2
  have hHν : NH ≤ ν := (le_max_left _ _).trans hν
  have hGν : NG ≤ ν := (le_trans (le_max_left NG NE) (le_max_right NH _)).trans hν
  have hEν : NE ≤ ν := (le_trans (le_max_right NG NE) (le_max_right NH _)).trans hν
  obtain ⟨BH, hBH, hH⟩ := hH ν hHν
  obtain ⟨BG, hBG, hG⟩ := hG ν hGν
  obtain ⟨BE, hBE, hE⟩ := hE ν hEν
  let B₀ := max BH (max BG BE)
  refine ⟨ν, hN2.trans hν, B₀, hBH.trans (le_max_left _ _), ?_⟩
  intro B hB p q hq hheight
  have hHB : BH ≤ B := (le_max_left _ _).trans hB
  have hGB : BG ≤ B := (le_trans (le_max_left BG BE) (le_max_right BH _)).trans hB
  have hEB : BE ≤ B := (le_trans (le_max_right BG BE) (le_max_right BH _)).trans hB
  obtain ⟨hFacts, hsep⟩ := hP B (hBH.trans hHB)
  apply cw_lower_bound_at hK b ν B a_c g p q hq hFacts hsep
  · exact hH B hHB p q hq hheight
  · exact hG B hGB p q hq hheight
  · intro hsmall P J hJ c hs hb hj
    exact hE B hEB p q hq hheight J hJ c hs hb hj hsmall

/-- The exponential bound in log B is indeed polynomial in the
height. Its prefactor is fixed, positive, and independent of p,q. -/
theorem baker_pair_linear_form_bound
    (hH : feldmanAuxiliaryFunction) (hG : algebraicValueGap)
    (hE : analyticHalfLatticeStep) (hK : kummerParitySeparation)
    (hP : cwParameterArithmetic) (b : BakerPair) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
        c * logarithmicHeight p q ^ (-C) ≤ |cwLinearForm b p q| := by
  obtain ⟨ν, hν, B₀, hB₀, hbound⟩ :=
    cw_uniform_logarithmic_bound hH hG hE hK hP b
  let C : ℝ := (ν : ℝ) ^ 9
  let c : ℝ := Real.exp (-C * (1 + Real.log B₀))
  have hνR : (0 : ℝ) < ν := by exact_mod_cast (show 0 < ν by omega)
  have hC : 0 < C := pow_pos hνR 9
  have hB₀pos : 0 < B₀ := by linarith
  refine ⟨C, hC, c, Real.exp_pos _, ?_⟩
  intro p q hq
  let H := logarithmicHeight p q
  have hH2 : 2 ≤ H := le_max_right _ _
  have hHpos : 0 < H := by linarith
  have hB : B₀ ≤ B₀ * H := by nlinarith
  have hheight : logarithmicHeight p q ≤ B₀ * H := by
    change H ≤ B₀ * H
    nlinarith
  have hmain := hbound (B₀ * H) hB p q hq hheight
  have heq : Real.exp (-cwScale ν 9 (B₀ * H)) = c * H ^ (-C) := by
    rw [Real.rpow_def_of_pos hHpos]
    change Real.exp (-cwScale ν 9 (B₀ * H)) =
      Real.exp (-C * (1 + Real.log B₀)) * Real.exp (Real.log H * -C)
    rw [← Real.exp_add, cwScale, Real.log_mul hB₀pos.ne' hHpos.ne']
    congr 1
    dsimp [C]
    ring
  rw [heq] at hmain
  exact hmain.le

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cwJet_zero_zero_nat
#print axioms LambertDigits.Transcendence.LinearForms.cw_terminal_contradiction
#print axioms LambertDigits.Transcendence.LinearForms.cw_halfJets_of_gap_and_upper
#print axioms LambertDigits.Transcendence.LinearForms.cw_descent_contradiction
#print axioms LambertDigits.Transcendence.LinearForms.cw_lower_bound_at
#print axioms LambertDigits.Transcendence.LinearForms.cw_uniform_logarithmic_bound
#print axioms LambertDigits.Transcendence.LinearForms.baker_pair_linear_form_bound
