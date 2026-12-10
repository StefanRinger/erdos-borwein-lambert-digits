import LambertDigits.Foundations.Canonical.Resonance_Geometry.ModelTests
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Global

/-!
# The actual residue averages and the good residue classes

The uncut laws below are the full Bernoulli laws.  Support is retained on
the leading interval length, exactly as in Step 5 of the paper.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Resonance.Geometry
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.Resonant
namespace Window

def hitProbability {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s j : ℕ) : ℝ :=
  supportedFiniteHitKernel (range ((f.primeWindow d).card + 1))
    (bernoulliAtom (f.primeWindow d)) t r (f.width t) f.Δ
    (fun b => d.residueUnit f.w b ≠ 0) (fun b => r * d.residueGamma f.w b)
    (d.residueHeight c f.w) j (s + j)

def tailExpectation {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s j : ℕ) : ℝ :=
  supportedFiniteTailKernel (range ((f.primeWindow d).card + 1))
    (bernoulliAtom (f.primeWindow d)) (c : ℝ) t r (f.width t) f.Δ
    (fun b => d.residueUnit f.w b ≠ 0) (fun b => r * d.residueGamma f.w b)
    (d.residueHeight c f.w) j (s + j)

def Upsilon {a : ℕ} (f : Window) (d : MStarData a) (c r t s : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 f.S, f.hitProbability d c r t s j

def Phi {a : ℕ} (f : Window) (d : MStarData a) (c r t s : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 f.S, f.tailExpectation d c r t s j

def meanBound {a : ℕ} (f : Window) (d : MStarData a) (c r t : ℕ) : ℝ :=
  truncatedSupportDensity d f.w * ((f.L + f.L₀ : ℕ) + (r : ℝ) / t * f.Δ) +
    d.residueHeightMeanBound c / t + 1

def goodResidues {a : ℕ} (f : Window) (d : MStarData a)
    (c r t k : ℕ) (δ heightCut : ℝ) : Finset ℕ :=
  (range (supportModulus f.w)).filter (fun s =>
    f.Upsilon d c r t s ≤ (k : ℝ) / 10 ∧
    f.Phi d c r t s ≤ 5 / δ ∧
    ∀ j ∈ Ioc 0 f.S, (d.residueHeight c f.w (s + j) : ℝ) ≤ heightCut)

lemma hitProbability_nonneg {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s j : ℕ) : 0 ≤ f.hitProbability d c r t s j := by
  unfold hitProbability supportedFiniteHitKernel
  split_ifs
  · apply finiteHitKernel_nonneg
    intro k hk
    exact bernoulliAtom_nonneg _ (fun p hp => (f.primeWindow_prime d p hp).one_lt.le) k
  · rfl

lemma tailExpectation_nonneg {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s j : ℕ) : 0 ≤ f.tailExpectation d c r t s j := by
  unfold tailExpectation supportedFiniteTailKernel finiteTailKernel
  split_ifs
  · apply sum_nonneg
    intro k hk
    exact mul_nonneg (positiveTailWeight_nonneg _ _ _ _ (Nat.cast_nonneg c))
      (bernoulliAtom_nonneg _ (fun p hp => (f.primeWindow_prime d p hp).one_lt.le) k)
  · rfl

lemma Upsilon_nonneg {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s : ℕ) : 0 ≤ f.Upsilon d c r t s :=
  sum_nonneg (fun j _ => f.hitProbability_nonneg d c r t s j)

lemma Phi_nonneg {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s : ℕ) : 0 ≤ f.Phi d c r t s :=
  sum_nonneg (fun j _ => f.tailExpectation_nonneg d c r t s j)

lemma modelHit_le_hitProbability {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s j : ℕ) : f.modelHit d c r t s j ≤ f.hitProbability d c r t s j :=
  f.modelHit_le_finiteHitKernel d c r t s j

lemma modelTail_le_tailExpectation {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s j : ℕ) : f.modelTail d c r t s j ≤ f.tailExpectation d c r t s j :=
  f.modelTail_le_finiteTailKernel d c r t s j

theorem mean_Upsilon_le {a c : ℕ} (f : Window) (d : MStarData a)
    (hc : 2 ≤ c) (r t : ℕ) (ht : 0 < t) (hS : ∀ p ∈ d.S₀, p ≤ f.w) :
    (1 / (supportModulus f.w : ℝ)) *
      (∑ s ∈ range (supportModulus f.w), f.Upsilon d c r t s) ≤
        f.meanBound d c r t := by
  exact d.mean_residueHitKernel_le hc hS
    (range ((f.primeWindow d).card + 1)) (Ioc 0 f.S) (bernoulliAtom (f.primeWindow d))
    t r (f.L + f.L₀) f.Δ
    (fun k _ => bernoulliAtom_nonneg _ (fun p hp => (f.primeWindow_prime d p hp).one_lt.le) k)
    (bernoulliAtom_sum_range _).le ht

theorem mean_Phi_le_one {a c : ℕ} (f : Window) (d : MStarData a)
    (hc : 2 ≤ c) (r t : ℕ) (ht : 0 < t) (hS : ∀ p ∈ d.S₀, p ≤ f.w) :
    (1 / (supportModulus f.w : ℝ)) *
      (∑ s ∈ range (supportModulus f.w), f.Phi d c r t s) ≤ 1 := by
  exact d.mean_residueTailKernel_le_one hc hS
    (range ((f.primeWindow d).card + 1)) (Ioc 0 f.S) (bernoulliAtom (f.primeWindow d))
    t r (f.L + f.L₀) f.Δ
    (fun k _ => bernoulliAtom_nonneg _ (fun p hp => (f.primeWindow_prime d p hp).one_lt.le) k)
    (bernoulliAtom_sum_range _).le ht

theorem hitProbability_le_atom {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s j : ℕ) (hr : 0 < r) (atom : ℝ) (hatom : 0 ≤ atom)
    (hlaw : ∀ κ ∈ range ((f.primeWindow d).card + 1),
      bernoulliAtom (f.primeWindow d) κ ≤ atom) :
    f.hitProbability d c r t s j ≤
      ((f.width t + d.residueHeight c f.w (s + j) + r * f.Δ : ℕ) : ℝ) * atom :=
  supportedFiniteHitKernel_range_le_atom (f.primeWindow d).card t r (f.width t) f.Δ
    (bernoulliAtom (f.primeWindow d)) (fun b => d.residueUnit f.w b ≠ 0)
    (fun b => r * d.residueGamma f.w b) (d.residueHeight c f.w) j (s + j) hr atom hatom hlaw

theorem modelHit_le_on_goodResidues {a : ℕ} (f : Window) (d : MStarData a)
    (c r t k s j : ℕ) (δ heightCut atom : ℝ) (hr : 0 < r) (hatom : 0 ≤ atom)
    (hlaw : ∀ κ ∈ range ((f.primeWindow d).card + 1),
      bernoulliAtom (f.primeWindow d) κ ≤ atom)
    (hs : s ∈ f.goodResidues d c r t k δ heightCut) (hj : j ∈ Ioc 0 f.S) :
    f.modelHit d c r t s j ≤
      ((f.width t : ℝ) + heightCut + r * f.Δ) * atom := by
  have hs' := hs
  simp only [goodResidues, mem_filter] at hs'
  have hh := hs'.2.2.2 j hj
  apply (f.modelHit_le_hitProbability d c r t s j).trans
  apply (f.hitProbability_le_atom d c r t s j hr atom hatom hlaw).trans
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith) hatom

end Window

/-- Three ordinary Markov exclusions on the same finite residue space. -/
theorem three_exclusions_good_mass {Q : ℕ} (hQ : 0 < Q)
    (U V : ℕ → ℝ) (GoodHeight : ℕ → Prop)
    (uCut vCut uMean vMean : ℝ) (huCut : 0 < uCut) (hvCut : 0 < vCut)
    (hU : ∀ s ∈ range Q, 0 ≤ U s) (hV : ∀ s ∈ range Q, 0 ≤ V s)
    (hmU : (1 / (Q : ℝ)) * (∑ s ∈ range Q, U s) ≤ uMean)
    (hmV : (1 / (Q : ℝ)) * (∑ s ∈ range Q, V s) ≤ vMean) :
    1 - uMean / uCut - vMean / vCut -
      (1 / (Q : ℝ)) * (((range Q).filter (fun s => ¬GoodHeight s)).card : ℝ) ≤
      (((range Q).filter (fun s => U s ≤ uCut ∧ V s ≤ vCut ∧ GoodHeight s)).card : ℝ) / Q := by
  let G := (range Q).filter (fun s => U s ≤ uCut ∧ V s ≤ vCut ∧ GoodHeight s)
  let Ubad := (range Q).filter (fun s => uCut < U s)
  let Vbad := (range Q).filter (fun s => vCut < V s)
  let Hbad := (range Q).filter (fun s => ¬GoodHeight s)
  have hcover : range Q ⊆ G ∪ Ubad ∪ Vbad ∪ Hbad := by
    intro s hs
    by_cases hu : U s ≤ uCut
    · by_cases hv : V s ≤ vCut
      · by_cases hh : GoodHeight s
        · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
            (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hs, hu, hv, hh⟩))))))
        · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hs, hh⟩))
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
          (mem_filter.mpr ⟨hs, lt_of_not_ge hv⟩))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr
        (Or.inr (mem_filter.mpr ⟨hs, lt_of_not_ge hu⟩))))))
  have hcard : Q ≤ G.card + Ubad.card + Vbad.card + Hbad.card := by
    have hc := card_le_card hcover
    have h1 := card_union_le G Ubad
    have h2 := card_union_le (G ∪ Ubad) Vbad
    have h3 := card_union_le (G ∪ Ubad ∪ Vbad) Hbad
    simpa only [card_range] using hc.trans (by omega)
  have hcardR : (Q : ℝ) ≤ G.card + Ubad.card + Vbad.card + Hbad.card := by
    exact_mod_cast hcard
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hm := mul_le_mul_of_nonneg_left hcardR (show 0 ≤ 1 / (Q : ℝ) by positivity)
  rw [one_div_mul_cancel hQr.ne'] at hm
  have hmarkU := residue_bad_mass_le_mean hQ U hU huCut hmU
  have hmarkV := residue_bad_mass_le_mean hQ V hV hvCut hmV
  change (1 / (Q : ℝ)) * (Ubad.card : ℝ) ≤ uMean / uCut at hmarkU
  change (1 / (Q : ℝ)) * (Vbad.card : ℝ) ≤ vMean / vCut at hmarkV
  change 1 - uMean / uCut - vMean / vCut - (1 / (Q : ℝ)) * (Hbad.card : ℝ) ≤
    (G.card : ℝ) / Q
  simp only [mul_add] at hm
  calc
    _ ≤ (1 / (Q : ℝ)) * (G.card : ℝ) := by linarith
    _ = _ := by ring

#print axioms Window.mean_Upsilon_le
#print axioms Window.mean_Phi_le_one
#print axioms Window.modelHit_le_on_goodResidues
#print axioms three_exclusions_good_mass

end LambertDigits.Resonance.Geometry
