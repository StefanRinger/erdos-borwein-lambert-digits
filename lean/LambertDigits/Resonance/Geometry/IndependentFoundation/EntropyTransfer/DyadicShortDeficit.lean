import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.DyadicWordNormality
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CeilingDyadicCount

/-!
# Quantitative short-word deficit from actual long words

The proof fixes `r` before choosing a finite-alphabet entropy modulus.
It applies residue-class subadditivity to the actual long-word sample and
compares only its fixed `r`-word marginals. The resulting finite inequality
is `delta_r ≤ delta_L + r/L + epsilon`.
-/

open Finset Real Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

namespace Sample

variable {ι : Type*} (S : Sample ι)

theorem H_orbitWord_eq_wordVector {B : ℕ} (hB : 0 < B) (r : ℕ)
    (x : ℝ) (T : ι → ℕ) :
    S.H (fun i => orbitWord hB r x (T i)) =
      S.H (fun i => wordAt (canonicalDigits hB x) (T i) r) := by
  have hiff (i j : ι) :
      wordAt (canonicalDigits hB x) (T j) r = wordAt (canonicalDigits hB x) (T i) r ↔
        orbitWord hB r x (T j) = orbitWord hB r x (T i) := by
    rw [wordAt_canonical_shift hB r (T j), wordAt_canonical_shift hB r (T i),
      wordAt_canonical_eq_iff hB, Fin.ext_iff]
    rfl
  apply le_antisymm
  · exact S.H_le_of_determined _ _ (fun i _ j _ h => (hiff i j).mp h)
  · exact S.H_le_of_determined _ _ (fun i _ j _ h => (hiff i j).mpr h)

/-- Subadditivity on any genuine finite sample of starting indices. -/
theorem mul_orbitWordEntropy_le_sum {B L r : ℕ} (hB : 0 < B) (hr : 0 < r)
    (x : ℝ) (T : ι → ℕ) :
    (r : ℝ) * S.H (fun i => orbitWord hB L x (T i)) ≤
      ∑ j ∈ range L, S.H (fun i => orbitWord hB r x (T i+j)) + (r : ℝ)^2 * log B := by
  let z : ι → ℕ → Fin B := fun i k => canonicalDigits hB x (T i+k)
  have h := S.mul_wordEntropy_le_sum (ℓ := L) hB hr z
  have hlong : (fun i => wordAt (z i) 0 L) =
      (fun i => wordAt (canonicalDigits hB x) (T i) L) := by
    funext i k
    simp only [z, wordAt, zero_add]
  have hshort (j : ℕ) : (fun i => wordAt (z i) j r) =
      (fun i => wordAt (canonicalDigits hB x) (T i+j) r) := by
    funext i k
    simp only [z, wordAt, Nat.add_assoc]
  rw [hlong, ← S.H_orbitWord_eq_wordVector hB L x T] at h
  simp_rw [hshort, ← S.H_orbitWord_eq_wordVector hB r x] at h
  exact h

end Sample

/-- The normalized finite algebra, separated from the empirical argument. -/
theorem short_deficit_algebra {r L c Hs Hl ε : ℝ}
    (hr : 0 < r) (hL : 0 < L) (hc : 0 < c)
    (h : r*Hl ≤ L*(Hs+ε*r*c)+r^2*c) :
    1-Hs/(r*c) ≤ 1-Hl/(L*c)+r/L+ε := by
  have hprod : 0 < r*L*c := mul_pos (mul_pos hr hL) hc
  have heq : (1-Hs/(r*c) - (1-Hl/(L*c)+r/L+ε))*(r*L*c) =
      r*Hl-L*(Hs+ε*r*c)-r^2*c := by
    field_simp
    ring
  have hmul : (1-Hs/(r*c) - (1-Hl/(L*c)+r/L+ε))*(r*L*c) ≤ 0 := by
    rw [heq]
    linarith
  have hdiff : 1-Hs/(r*c) - (1-Hl/(L*c)+r/L+ε) ≤ 0 := by
    by_contra hh
    have hpos := mul_pos (lt_of_not_ge hh) hprod
    linarith
  linarith

/-- The actual normalized dyadic word-entropy deficit. -/
def dyadicWordDeficit {B : ℕ} (hB : 0 < B) (x : ℝ) (r N : ℕ) : ℝ :=
  1 - dyadicEntropy (orbitWord hB r x) N / ((r : ℝ)*log B)

/-- The actual normalized entropy deficit of the true ceiling-dilated long word. -/
def ceilingWordDeficit {B : ℕ} (hB : 0 < B) (x : ℝ) (r d N : ℕ) : ℝ :=
  1 - ceilingDyadicEntropy (orbitWord hB r x) d N / ((r : ℝ)*log B)

theorem dyadicEntropy_le_capacity {B : ℕ} (hB : 0 < B) (x : ℝ) (r N : ℕ) :
    dyadicEntropy (orbitWord hB r x) N ≤ (r : ℝ)*log B := by
  by_cases hN : N = 0
  · subst N
    have hlog : 0 ≤ log (B : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
    simp only [dyadicEntropy, finiteEntropy, dyadicLaw, Nat.cast_zero, div_zero,
      Real.negMulLog_zero, sum_const_zero]
    positivity
  · rw [← dyadicSample_H _ (Nat.pos_of_ne_zero hN)]
    have h := (dyadicSample N (Nat.pos_of_ne_zero hN)).H_le_log_card
      (orbitWord hB r x) univ (fun _ _ => mem_univ _)
    simpa only [card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow] using h

theorem dyadicWordDeficit_nonneg {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    {r : ℕ} (hr : 0 < r) (N : ℕ) :
    0 ≤ dyadicWordDeficit (by omega : 0 < B) x r N := by
  have hlog : 0 < log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hcap : 0 < (r : ℝ)*log B := mul_pos (by exact_mod_cast hr) hlog
  have hh := (div_le_one hcap).mpr (dyadicEntropy_le_capacity (by omega) x r N)
  unfold dyadicWordDeficit
  linarith

/-- A fixed-r modulus produces the finite deficit inequality for ordinary dyads. -/
theorem exists_delta_dyadic_short_deficit {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    {r : ℕ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ L N : ℕ, r ≤ L → 0 < N → 2*(L : ℝ)/N ≤ δ →
      dyadicWordDeficit (by omega : 0 < B) x r N ≤
        dyadicWordDeficit (by omega : 0 < B) x L N + (r : ℝ)/L + ε := by
  have hB0 : 0 < B := by omega
  have hlog : 0 < log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨δ,hδ,hcont⟩ := Sample.exists_delta_H_of_law_close
    (ι := ℕ) (κ := ℕ) (α := Fin (B^r)) (ε := ε*((r : ℝ)*log B)) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro L N hrL hN hscale
  let S := dyadicSample N hN
  have hcap : 0 < (r : ℝ)*log B := mul_pos hrR hlog
  have hshift (j : ℕ) (hj : j ∈ range L) :
      S.H (fun n => orbitWord hB0 r x (n+j)) ≤ S.H (orbitWord hB0 r x) + ε*((r : ℝ)*log B) := by
    have hc := hcont S S (fun n => orbitWord hB0 r x (n+j)) (orbitWord hB0 r x) (fun a => ?_)
    · linarith [(abs_le.mp hc).2]
    · simp only [S, dyadicSample_law]
      have hbound := abs_dyadicLaw_shift_sub_le (orbitWord hB0 r x) a N j
      have hjR : (j : ℝ) ≤ L := by exact_mod_cast (mem_range.mp hj).le
      exact hbound.trans ((div_le_div_of_nonneg_right
        (by nlinarith : (2:ℝ)*j ≤ 2*L) (Nat.cast_nonneg N)).trans hscale)
  have hsub := S.mul_orbitWordEntropy_le_sum (L := L) hB0 hr x (fun n => n)
  have hs := sum_le_sum hshift
  simp only [sum_const, card_range, nsmul_eq_mul] at hs
  have hfinite : (r : ℝ)*S.H (orbitWord hB0 L x) ≤
      (L : ℝ)*(S.H (orbitWord hB0 r x)+ε*(r : ℝ)*log B)+(r : ℝ)^2*log B := by
    simpa only [mul_assoc] using hsub.trans (add_le_add hs le_rfl)
  have hnorm := short_deficit_algebra hrR (by exact_mod_cast hr.trans_le hrL) hlog hfinite
  simpa only [S, dyadicSample_H, dyadicWordDeficit] using hnorm

/-- The same finite proof starts from a genuine ceiling-dilated long word.
Only the fixed short-word laws are compared across samples. -/
theorem exists_delta_ceiling_short_deficit {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    {r : ℕ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ L d N : ℕ, r ≤ L → 0 < d → d ≤ N →
      3*(d : ℝ)/N + 2*(L : ℝ)/(N/d : ℕ) ≤ δ →
      dyadicWordDeficit (by omega : 0 < B) x r (N/d) ≤
        ceilingWordDeficit (by omega : 0 < B) x L d N + (r : ℝ)/L + ε := by
  have hB0 : 0 < B := by omega
  have hlog : 0 < log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨δ,hδ,hcont⟩ := Sample.exists_delta_H_of_law_close
    (ι := ℕ) (κ := ℕ) (α := Fin (B^r)) (ε := ε*((r : ℝ)*log B)) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro L d N hrL hd hdN hscale
  have hN : 0 < N := hd.trans_le hdN
  have hq : 0 < N/d := Nat.div_pos hdN hd
  let S := dyadicSample N hN
  let Q := dyadicSample (N/d) hq
  have hshift (j : ℕ) (hj : j ∈ range L) :
      S.H (fun n => orbitWord hB0 r x (ceilIndex d n+j)) ≤
        Q.H (orbitWord hB0 r x) + ε*((r : ℝ)*log B) := by
    have hc := hcont S Q (fun n => orbitWord hB0 r x (ceilIndex d n+j))
      (orbitWord hB0 r x) (fun a => ?_)
    · linarith [(abs_le.mp hc).2]
    · simp only [S, Q, dyadicSample_law]
      have hceil := abs_ceilingDyadicLaw_sub_le (fun n => orbitWord hB0 r x (n+j)) a hd hdN
      have hshift := abs_dyadicLaw_shift_sub_le (orbitWord hB0 r x) a (N/d) j
      have hjR : (j : ℝ) ≤ L := by exact_mod_cast (mem_range.mp hj).le
      calc _ ≤ |ceilingDyadicLaw (fun n => orbitWord hB0 r x (n+j)) d N a -
              dyadicLaw (fun n => orbitWord hB0 r x (n+j)) (N/d) a| +
            |dyadicLaw (fun n => orbitWord hB0 r x (n+j)) (N/d) a -
              dyadicLaw (orbitWord hB0 r x) (N/d) a| := abs_sub_le _ _ _
        _ ≤ 3*(d : ℝ)/N + 2*(j : ℝ)/(N/d : ℕ) := add_le_add hceil hshift
        _ ≤ 3*(d : ℝ)/N + 2*(L : ℝ)/(N/d : ℕ) :=
          add_le_add le_rfl (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hjR (by norm_num : (0 : ℝ) ≤ 2))
            (Nat.cast_nonneg (N/d)))
        _ ≤ δ := hscale
  have hsub := S.mul_orbitWordEntropy_le_sum (L := L) hB0 hr x (ceilIndex d)
  have hs := sum_le_sum hshift
  simp only [sum_const, card_range, nsmul_eq_mul] at hs
  have hfinite : (r : ℝ)*S.H (fun n => orbitWord hB0 L x (ceilIndex d n)) ≤
      (L : ℝ)*(Q.H (orbitWord hB0 r x)+ε*(r : ℝ)*log B)+(r : ℝ)^2*log B := by
    simpa only [mul_assoc] using hsub.trans (add_le_add hs le_rfl)
  have hnorm := short_deficit_algebra hrR (by exact_mod_cast hr.trans_le hrL) hlog hfinite
  have heq : S.H (fun n => orbitWord hB0 L x (ceilIndex d n)) =
      ceilingDyadicEntropy (orbitWord hB0 L x) d N := by
    exact dyadicSample_H (fun n => orbitWord hB0 L x (ceilIndex d n)) hN
  simpa only [heq, Q, dyadicSample_H, dyadicWordDeficit, ceilingWordDeficit] using hnorm

end
end LambertDigits.Digits.Foundation.EntropyTransfer
