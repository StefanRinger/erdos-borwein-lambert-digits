import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.PolynomialComparison
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.BandExpectation

/-! # The finite bandwise CRT comparison

This is the analytic core of Lemma for an explicit finite band decomposition.
The degree, reciprocal-mass and monomial-modulus bounds remain explicit hypotheses
here. The concrete geometric band construction supplies them separately.
-/

open Finset

namespace LambertDigits.Averages

open Classical in
/-- The bandwise CRT estimate for a decomposition whose degree and modulus budgets
have been verified. This is an intermediate form of Lemma, not its final
geometric-band specialization.
-/
theorem norm_bandCRT_of_decomposition {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : κ → ℕ) [∀ p, NeZero (q p)]
    (hpair : Pairwise (fun p r => Nat.Coprime (q p) (q r)))
    (a b : ℤ) (hab : a < b) (L : ℕ) (s : ℤ) (hL : ∀ p, Nat.Coprime L (q p))
    (f : ∀ p, ZMod (q p) → ℂ) (G B₀ Q C δ : ℝ)
    (hG : 0 ≤ G) (hQ : 1 < Q) (hδ : δ ≤ 1)
    (hunit : ∀ p v, ‖1 + f p v‖ ≤ 1) (hbudget : ∀ p, ∑ v, ‖f p v‖ ≤ G)
    (I : ι → Finset κ) (m : ι → ℕ) (y : ι → ℝ)
    (hdisj : Pairwise fun i j => Disjoint (I i) (I j)) (hcover : univ.biUnion I = univ)
    (hmpos : ∀ i, 0 < m i) (hy : ∀ i, 1 ≤ y i)
    (hbound : ∀ i p, p ∈ I i → (q p : ℝ) ≤ y i)
    (hprod : (∏ i, y i ^ m i) ≤ Q)
    (hbandmass : ∀ i, (∑ p ∈ I i, (1 : ℝ) / q p) ≤ B₀)
    (hm : ∀ i, 4 * Real.exp 1 * (G * B₀) ≤ m i)
    (htail : (∑ i, (4 : ℝ)⁻¹ ^ m i) ≤ δ / 2)
    (hmass : (∑ p, (1 : ℝ) / q p) ≤ Real.log (Real.log Q) + C) :
    ‖(intervalSample a b hab).complexMean
        (fun k => ∏ p, (1 + f p (((L : ℤ) * k + s : ℤ) : ZMod (q p)))) -
      ∏ p, uniformMean (fun v => 1 + f p v)‖ ≤
      2 * δ + 2 * (Q * Real.exp (C * G) * (Real.log Q) ^ G) / ((b : ℝ) - a) := by
  let S := intervalSample a b hab
  let xk (k : ℤ) : ∀ p, ZMod (q p) := fun _ => ((L : ℤ) * k + s : ℤ)
  let Z (x : ∀ p, ZMod (q p)) := ∏ p, (1 + f p (x p))
  let P (x : ∀ p, ZMod (q p)) :=
    ∏ i, ∑ r ∈ range (m i), elementarySymmetric (I i) (fun p => f p (x p)) r
  let R (x : ∀ p, ZMod (q p)) : ℝ :=
    ∏ i, (1 + elementarySymmetric (I i) (fun p => ‖f p (x p)‖) (m i))
  have herr (x : ∀ p, ZMod (q p)) : ‖Z x - P x‖ ≤ R x - 1 :=
    norm_prod_sub_bandTruncation_le I hdisj hcover m _ (fun p => hunit p (x p))
  have hmeanR : uniformMean R ≤ 1 + δ :=
    uniformMean_remainderEnvelope_le q f I m hdisj hmpos G B₀ δ hG hδ
      hbudget hbandmass hm htail
  have hlow : ∀ i E, E ∈ lowerMonomials (I i) (m i) → E ⊆ I i ∧ E.card ≤ m i :=
    fun i E hE => ⟨mem_powerset.mp (lowerMonomials_subset_powerset _ _ hE),
      card_le_of_mem_lowerMonomials _ _ hE⟩
  have hP := norm_progression_bandPolynomials_sub_independent_le_log q hpair a b hab L s
    hL f G Q C hG hQ hbudget I (fun i => lowerMonomials (I i) (m i)) hdisj m y hy
    hlow hbound hprod hmass
  simp only [sum_lowerMonomials_eq] at hP
  have hrem : ∀ i E, E ∈ remainderMonomials (I i) (m i) → E ⊆ I i ∧ E.card ≤ m i :=
    fun i E hE => ⟨mem_powerset.mp (remainderMonomials_subset_powerset _ _ hE),
      card_le_of_mem_remainderMonomials _ _ hE⟩
  have habsbudget : ∀ p, ∑ v, |‖f p v‖| ≤ G := by
    simpa only [abs_norm] using hbudget
  have hR := abs_progression_bandPolynomials_sub_independent_le_log q hpair a b hab L s
    hL (fun p v => ‖f p v‖) G Q C hG hQ habsbudget I
    (fun i => remainderMonomials (I i) (m i)) hdisj m y hy hrem hbound hprod hmass
  simp only [sum_remainderMonomials_eq _ _ (hmpos _)] at hR
  have htri := S.norm_complexMean_sub_uniformMean_le_of_envelope xk Z P R δ herr hmeanR
  have hZ : uniformMean Z = ∏ p, uniformMean (fun v => 1 + f p v) :=
    uniformMean_pi_prod (fun p v => 1 + f p v)
  rw [hZ] at htri
  refine htri.trans ?_
  change 2 * δ + ‖S.complexMean (fun k => P (xk k)) - uniformMean P‖ +
      |S.mean (fun k => R (xk k)) - uniformMean R| ≤ _
  calc
    _ ≤ 2 * δ + (Q * Real.exp (C * G) * (Real.log Q) ^ G) / ((b : ℝ) - a) +
        (Q * Real.exp (C * G) * (Real.log Q) ^ G) / ((b : ℝ) - a) :=
      add_le_add (add_le_add (le_refl _) hP) hR
    _ = _ := by ring

end LambertDigits.Averages
