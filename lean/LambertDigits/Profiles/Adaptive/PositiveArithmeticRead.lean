import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.CeilingBlocks
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.ProgressionMixture

/-! # Point masses and support of the actual arithmetic ceiling read

Selective copy of the profile-independent mixture-source block. The source
is the equally weighted mixture of actual residue-class samples; neither
its integer coordinate nor its ceiling read is assumed uniform.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Profiles.Adaptive.PositiveSource
open LambertDigits.Averages

/-- Paper: prop:positive (Proposition F.32), the actual arithmetic ceiling read.
-/
theorem progressionPointMass {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (s n : ℤ) :
    (progressionSample N Q s hQ hN).law (fun k : ℤ => k) n =
      if n ∈ progressionSet N Q s then
        1 / ((progressionSet N Q s).card : ℝ) else 0 := by
  rw [progressionSample, Sample.uniformOn_law_eq_sum]
  by_cases hn : n ∈ progressionSet N Q s <;> simp [hn]

/-- Paper: prop:positive (Proposition F.32), the actual arithmetic ceiling read.
-/
theorem mixturePointMassExact {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (n : ℤ) :
    (progressionMixture N Q hQ hN).law (fun p => p.2) n =
      (1 / (Q : ℝ)) *
        (progressionSample N Q (intResidue hQ n).val hQ hN).law
          (fun k : ℤ => k) n := by
  rw [progressionMixture_law hQ hN (fun k : ℤ => k) n]
  apply sum_eq_single (intResidue hQ n)
  · intro s _hs hne
    have hn : n ∉ progressionSet N Q s.val := by
      intro hm
      have hmod := ((mem_progressionSet_iff hQ s.val n).mp hm).2.2
      exact hne ((modEq_fin_iff hQ n s).mp hmod).symm
    rw [progressionPointMass hQ hN, if_neg hn, mul_zero]
  · intro hnot
    exact (hnot (mem_univ _)).elim

/-- Paper: prop:positive (Proposition F.32), the actual arithmetic ceiling read.
-/
theorem mixturePointMassBound {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (n : ℤ) :
    (progressionMixture N Q hQ hN).law (fun p => p.2) n ≤ 2 / N := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNp : 0 < N := by linarith
  have hcard := (card_progressionSet_bounds hQ hN (intResidue hQ n).val).1
  have hratio : 0 < N / (2 * (Q : ℝ)) := by positivity
  rw [mixturePointMassExact hQ hN n,
    progressionPointMass hQ hN]
  split_ifs with hn
  · calc
      _ ≤ (1 / (Q : ℝ)) * (1 / (N / (2 * (Q : ℝ)))) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hratio hcard)
          (by positivity)
      _ = 2 / N := by field_simp [hQr.ne', hNp.ne'] <;> ring
  · simp only [mul_zero]
    positivity

/-- Paper: prop:positive (Proposition F.32), the actual arithmetic ceiling read.
-/
def readCeilingPosition (d j : ℕ) (n : ℤ) : ℤ :=
  ⌈(n : ℝ) / (d : ℝ)⌉ + (j : ℤ)

/-- Paper: prop:positive (Proposition F.32), the actual arithmetic ceiling read.
-/
theorem ceilingFiberCardBound {d : ℕ} (hd : 0 < d)
    (F : Finset ℤ) (j : ℕ) (m : ℤ) :
    (F.filter (fun n => readCeilingPosition d j n = m)).card ≤ d := by
  have hcard :
      (F.filter (fun n => readCeilingPosition d j n = m)).card ≤
        (univ : Finset (Fin d)).card := by
    apply card_le_card_of_injOn (ceilRemainder hd)
    · intro n _hn
      exact mem_univ _
    · intro n hn n' hn' hrem
      have hnq := (mem_filter.mp hn).2
      have hnq' := (mem_filter.mp hn').2
      have hquot : ⌈(n : ℝ) / (d : ℝ)⌉ = ⌈(n' : ℝ) / (d : ℝ)⌉ := by
        dsimp only [readCeilingPosition] at hnq hnq'
        omega
      calc
        n = ceilBlockMap d (⌈(n : ℝ) / (d : ℝ)⌉, ceilRemainder hd n) :=
          (ceilBlockMap_ceilRemainder hd n).symm
        _ = ceilBlockMap d (⌈(n' : ℝ) / (d : ℝ)⌉, ceilRemainder hd n') := by
          rw [hquot, hrem]
        _ = n' := ceilBlockMap_ceilRemainder hd n'
  simpa only [card_univ, Fintype.card_fin] using hcard

/-- Paper: prop:positive (Proposition F.32), the actual arithmetic ceiling read.
-/
theorem ceilingPointMassBound {ι : Type*} (S : Sample ι) (X : ι → ℤ)
    {d : ℕ} (hd : 0 < d) (j : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hX : ∀ n : ℤ, S.law X n ≤ c) (m : ℤ) :
    S.law (fun i => readCeilingPosition d j (X i)) m ≤ (d : ℝ) * c := by
  let F := (S.s.image X).filter (fun n => readCeilingPosition d j n = m)
  have hrepr : S.law (fun i => readCeilingPosition d j (X i)) m =
      ∑ n ∈ F, S.law X n := by
    calc
      _ = ∑ i ∈ S.s, S.w i *
          (if readCeilingPosition d j (X i) = m then 1 else 0) := by
        simp only [Sample.law, sum_filter, mul_ite, mul_one, mul_zero]
      _ = ∑ n ∈ S.s.image X, S.law X n *
          (if readCeilingPosition d j n = m then 1 else 0) :=
        (S.sum_law_mul X (fun n =>
          if readCeilingPosition d j n = m then 1 else 0)).symm
      _ = ∑ n ∈ F, S.law X n := by
        simp only [F, sum_filter, mul_ite, mul_one, mul_zero]
  rw [hrepr]
  calc
    _ ≤ ∑ _n ∈ F, c := sum_le_sum (fun n _ => hX n)
    _ = (F.card : ℝ) * c := by simp
    _ ≤ (d : ℝ) * c := mul_le_mul_of_nonneg_right
      (by exact_mod_cast ceilingFiberCardBound hd (S.s.image X) j m) hc

/-- Paper: prop:positive (Proposition F.32), the actual arithmetic ceiling read.
-/
theorem mixtureReadPointMassBound {N : ℝ} {Q d : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hd : 0 < d) (j : ℕ) (m : ℤ) :
    (progressionMixture N Q hQ hN).law
      (fun p => readCeilingPosition d j p.2) m ≤ 2 * (d : ℝ) / N := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNp : 0 < N := by linarith
  have h := ceilingPointMassBound (progressionMixture N Q hQ hN)
    (fun p => p.2) hd j (by positivity : (0 : ℝ) ≤ 2 / N)
    (mixturePointMassBound hQ hN) m
  calc
    _ ≤ (d : ℝ) * (2 / N) := h
    _ = 2 * (d : ℝ) / N := by ring

/-- Paper: prop:positive (Proposition F.32), the actual arithmetic ceiling read.
-/
theorem mixtureReadPointMassScaleBound
    {N Y : ℝ} {Q D d : ℕ} (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    (hd : 0 < d) (hdD : d ≤ D) (hY : 0 < Y)
    (hscale : N = (D : ℝ) * Y) (j : ℕ) (m : ℤ) :
    (progressionMixture N Q hQ hN).law
      (fun p => readCeilingPosition d j p.2) m ≤ 2 / Y := by
  have hD : (0 : ℝ) < D := by exact_mod_cast hd.trans_le hdD
  have hNp : 0 < N := by rw [hscale]; positivity
  calc
    _ ≤ 2 * (d : ℝ) / N := mixtureReadPointMassBound hQ hN hd j m
    _ ≤ 2 * (D : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 2 hdD) hNp.le
    _ = 2 / Y := by rw [hscale]; field_simp [hD.ne', hY.ne']

/-- Paper: prop:positive (Proposition F.32), the actual arithmetic ceiling read.
-/
theorem mixtureSupportBounds {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    {p : Σ _s : Fin Q, ℤ} (hp : p ∈ (progressionMixture N Q hQ hN).s) :
    N < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * N := by
  change p ∈ (univ : Finset (Fin Q)).sigma
    (fun s => progressionSet N Q s.val) at hp
  have hn := (mem_sigma.mp hp).2
  have hb := (mem_progressionSet_iff hQ p.1.val p.2).mp hn
  exact ⟨hb.1, hb.2.1⟩

/-- Paper: prop:positive (Proposition F.32), the actual arithmetic ceiling read.
-/
theorem mixtureReadSupportRaw
    {N Y : ℝ} {Q D d : ℕ} (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    (hY : 0 < Y) (hscale : N = (D : ℝ) * Y)
    (hhalf : (D : ℝ) / 2 < (d : ℝ)) (j : ℕ)
    {p : Σ _s : Fin Q, ℤ} (hp : p ∈ (progressionMixture N Q hQ hN).s) :
    0 < readCeilingPosition d j p.2 ∧
      (readCeilingPosition d j p.2 : ℝ) < 4 * Y + (j : ℝ) + 1 := by
  have hd : (0 : ℝ) < d := by
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    linarith
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNp : 0 < N := by linarith
  have hn := mixtureSupportBounds hQ hN hp
  have hn0 : (0 : ℝ) < p.2 := hNp.trans hn.1
  have hceil0 : (0 : ℤ) < ⌈(p.2 : ℝ) / (d : ℝ)⌉ :=
    Int.ceil_pos.mpr (div_pos hn0 hd)
  have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  have hquot : (p.2 : ℝ) / (d : ℝ) < 4 * Y := by
    apply (div_lt_iff₀ hd).mpr
    have hhalfY := mul_lt_mul_of_pos_right hhalf hY
    rw [hscale] at hn
    nlinarith [hn.2]
  have hceil := Int.ceil_lt_add_one ((p.2 : ℝ) / (d : ℝ))
  constructor
  · dsimp only [readCeilingPosition]
    omega
  · simp only [readCeilingPosition, Int.cast_add, Int.cast_natCast]
    linarith

/-- Paper: prop:positive (Proposition F.32), the actual arithmetic ceiling read.
-/
theorem mixtureReadSupportBounds
    {N Y : ℝ} {Q D d : ℕ} (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    (hY : 0 < Y) (hscale : N = (D : ℝ) * Y)
    (hhalf : (D : ℝ) / 2 < (d : ℝ)) (j : ℕ) (hj : (j : ℝ) + 1 ≤ Y)
    {p : Σ _s : Fin Q, ℤ} (hp : p ∈ (progressionMixture N Q hQ hN).s) :
    0 < readCeilingPosition d j p.2 ∧
      (readCeilingPosition d j p.2 : ℝ) ≤ 5 * Y := by
  have h := mixtureReadSupportRaw hQ hN hY hscale hhalf j hp
  exact ⟨h.1, by linarith [h.2]⟩

#print axioms mixturePointMassExact
#print axioms mixturePointMassBound
#print axioms ceilingFiberCardBound
#print axioms mixtureReadPointMassBound
#print axioms mixtureReadSupportBounds

end LambertDigits.Profiles.Adaptive.PositiveSource
