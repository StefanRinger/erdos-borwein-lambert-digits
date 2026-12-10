import LambertDigits.Additive.PrimePreservingTransfer
import LambertDigits.Additive.Model.SourcesPairs
import LambertDigits.Additive.Model.TFirstMoment
import LambertDigits.Additive.Model.TameSourceWidth
import LambertDigits.Additive.Model.PrefixScales

/-! # Source retention for arbitrary bounded prime values

Only the elementary source budget from `SourceLoss` is reused.  Its
prime-value-one hypothesis is replaced by the already proved genuine
prime-preserving truncation and its actual logarithmic growth bound.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact
finite source budget with independent wild and logarithmic boundary loss. -/
theorem boundedPrimeSourceBudget {w : ℕ → ℕ} (hw : additive w) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (P k N : ℕ) :
    N ≤ (∑ m ∈ Icc 1 N, H w m) + ((Icc 1 N).filter (Wild P k)).card +
      primePreservingBound w C P k * Nat.log 2 N := by
  rw [sum_H_eq_card_sources]
  let R := primePreservingBound w C P k * Nat.log 2 N
  let good := (Icc 1 N).filter (fun n => shift w n ≤ N)
  let bad := (Icc 1 N).filter (Wild P k)
  have hsub : Icc 1 N ⊆ good ∪ (bad ∪ Ioc (N-R) N) := by
    intro n hn
    by_cases hheight : shift w n ≤ N
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hn,hheight⟩))
    · apply mem_union.mpr
      right
      by_cases hbad : Wild P k n
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hn,hbad⟩))
      · have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
        have hwbound : w n ≤ R := by
          rw [primePreservingTruncationAgrees hw P k hn0 hbad]
          exact additive.le_mul_natLog_of_le (primePreservingTruncationAdditive w P k)
            (primePreservingTruncationLinearBound w C P k hC) hn0 (mem_Icc.mp hn).2
        have hnupper := (mem_Icc.mp hn).2
        change ¬n+w n≤N at hheight
        exact mem_union.mpr (Or.inr (mem_Ioc.mpr ⟨by omega,hnupper⟩))
  change N ≤ good.card+bad.card+R
  calc
    N = (Icc 1 N).card := by simp
    _ ≤ (good ∪ (bad ∪ Ioc (N-R) N)).card := card_le_card hsub
    _ ≤ good.card+(bad ∪ Ioc (N-R) N).card := card_union_le _ _
    _ ≤ good.card+(bad.card+(Ioc (N-R) N).card) :=
      Nat.add_le_add_left (card_union_le _ _) _
    _ ≤ good.card+bad.card+R := by simp only [Nat.card_Ioc]; omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the real
finite source budget uses exactly the original wild-source error. -/
theorem boundedPrimeSourceBudgetReal {w : ℕ → ℕ} (hw : additive w) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (P k N : ℕ) :
    (N : ℝ)-((primePreservingBound w C P k : ℝ)*(Nat.log 2 N : ℝ))-
      (N : ℝ)*Delta P k ≤ ∑ m ∈ Icc 1 N, (H w m : ℝ) := by
  have hnat := boundedPrimeSourceBudget hw C hC P k N
  have hreal : (N : ℝ) ≤ (∑ m ∈ Icc 1 N,(H w m : ℝ))+
      (((Icc 1 N).filter (Wild P k)).card : ℝ)+
      (primePreservingBound w C P k : ℝ)*(Nat.log 2 N : ℝ) := by exact_mod_cast hnat
  have hbad := wild_prefix_count_le P k (x := (N : ℝ)) (Nat.cast_nonneg N)
  simp only [prefixCount,Nat.floor_natCast] at hbad
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every
bounded-prime-value additive function retains asymptotically all sources
in its literal positive target prefix. -/
theorem boundedPrimeSourceMassLower {w : ℕ → ℕ} (hw : additive w) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (1-ε)*(N : ℝ) ≤ ∑ m ∈ Icc 1 N,(H w m : ℝ) := by
  obtain ⟨P,hP,k,hk,hDelta⟩ :=
    LambertDigits.Binary.exists_badTypeError_lt (ε := ε/2) (by positivity) 2 1
  let B := primePreservingBound w C P k
  have hr : Tendsto (fun N : ℕ => (B : ℝ)*(Nat.log 2 N : ℝ)/(N : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.add_zero,mul_zero,mul_div_assoc] using
      (natLog_add_div_tendsto_zero 0).const_mul (B : ℝ)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (hr.eventually_lt_const (by positivity : 0 < ε/2))
  refine ⟨max 1 N₀,le_max_left _ _,fun N hN => ?_⟩
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hR : (B : ℝ)*(Nat.log 2 N : ℝ) ≤ (ε/2)*(N : ℝ) :=
    ((div_lt_iff₀ hNp).mp (hN₀ N ((le_max_right _ _).trans hN))).le
  have hD : (N : ℝ)*Delta P k ≤ (ε/2)*(N : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hDelta.le hNp.le
    nlinarith
  have hb := boundedPrimeSourceBudgetReal hw C hC P k N
  change (primePreservingBound w C P k : ℝ)*(Nat.log 2 N : ℝ) ≤ (ε/2)*(N : ℝ) at hR
  nlinarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
elementary source balance transfers any literal nonvalue lower density
to the count of sources sharing their image with a smaller source. -/
theorem repeatedSourcesLowerFromVoids {w : ℕ → ℕ} (hw : additive w) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (d : ℝ)
    (hvoid : globalLowerBound w d) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (d-ε)*X ≤ (repeatedSources w X : ℝ) := by
  apply prefix_lower_real_of_nat
  intro ε hε
  obtain ⟨NS,hNS,hsource⟩ := boundedPrimeSourceMassLower hw C hC (ε := ε/2) (by positivity)
  obtain ⟨xV,hxV,hV⟩ := hvoid (ε/2) (by positivity)
  refine ⟨max NS ⌈xV⌉₊,hNS.trans (le_max_left _ _),fun N hN => ?_⟩
  have hSN : NS≤N := (le_max_left _ _).trans hN
  have hVN : xV≤(N : ℝ) := (Nat.le_ceil xV).trans (by
    exact_mod_cast (le_max_right NS ⌈xV⌉₊).trans hN)
  have hs := hsource N hSN
  have hv := hV (N : ℝ) hVN
  have hfinite := sum_H_le_nonvalues_add_repeats w N
  change (d-ε)*(N : ℝ) ≤ (repeatedSources w (N : ℝ) : ℝ)
  nlinarith

end LambertDigits.Additive
#print axioms LambertDigits.Additive.boundedPrimeSourceMassLower
#print axioms LambertDigits.Additive.repeatedSourcesLowerFromVoids
