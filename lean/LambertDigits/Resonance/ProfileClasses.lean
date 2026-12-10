import LambertDigits.Resonance.ProfileCards
import LambertDigits.Digits.Laws.NormalReflection

/-! # Uniform values on one or two labelled active classes -/

noncomputable section
open Filter
open scoped Classical Topology

namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.Normality.Divergence
open LambertDigits.Profiles.Adaptive
open LambertDigits.Digits.Foundation.BinaryObstruction
open LambertDigits.Resonance.ZeroBlocks

variable {k rank B : ℕ} {a : Fin rank → ℕ}

theorem single_active (d : MStarDataDiv k) :
    (MultiValueData.ofSingle d).P₀ = d.P₀ :=
  Set.ext (fun _ => ⟨fun ⟨_,h⟩ => h, fun h => ⟨0,h⟩⟩)

def twoClasses (P Q : Set ℕ) (i : Fin 2) : Set ℕ := if i = 0 then Q else P \ Q

theorem twoClasses_active {P Q : Set ℕ} (hQ : Q ⊆ P) : activePrimes (twoClasses P Q) = P := by
  ext p
  constructor
  · rintro ⟨i,hi⟩
    unfold twoClasses at hi
    split at hi
    · exact hQ hi
    · exact hi.1
  · intro hp
    by_cases h : p ∈ Q
    · exact ⟨0,h⟩
    · exact ⟨1,show p ∈ P \ Q from ⟨hp,h⟩⟩

/-- Split the labels, keeping the original local factors and the original signed product. -/
def twoLabelData (d : MStarDataDiv k) {Q : Set ℕ} (hQ : Q ⊆ d.P₀) :
    MultiValueData (fun _ : Fin 2 => k) where
  rank_pos := by decide
  two_le_value := fun _ => d.two_le_a
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  P := twoClasses d.P₀ Q
  P_prime := fun i p h => d.P₀_prime p ((twoClasses_active hQ) ▸
    (show p ∈ activePrimes (twoClasses d.P₀ Q) from ⟨i,h⟩))
  P_disjoint := fun i p h => d.P₀_disjoint p ((twoClasses_active hQ) ▸
    (show p ∈ activePrimes (twoClasses d.P₀ Q) from ⟨i,h⟩))
  P_pairwise := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr (fun _ hp h => h.2 hp)
    · exact Set.disjoint_left.mpr (fun _ hp h => hp.2 h)
    · exact (hij rfl).elim
  G := d.G
  H := d.H
  G_zero := d.G_zero
  G_one_active := fun i p h => d.G_one_active p ((twoClasses_active hQ) ▸
    (show p ∈ activePrimes (twoClasses d.P₀ Q) from ⟨i,h⟩))
  G_one_inactive := by rw [twoClasses_active hQ]; exact d.G_one_inactive
  H_zero := d.H_zero
  K := (MultiValueData.ofSingle d).K
  two_le_K := (MultiValueData.ofSingle d).two_le_K
  value_le_K := fun _ => (MultiValueData.ofSingle d).value_le_K 0
  C := d.C
  one_le_C := d.one_le_C
  G_growth := (MultiValueData.ofSingle d).G_growth
  H_growth := (MultiValueData.ofSingle d).H_growth
  active_divergence := by rw [twoClasses_active hQ]; exact d.active_divergence

/-- Agreement on all positive indices, or the all-prime invariant extension. -/
def Compatible (P Q : Set ℕ) (v u : ℕ → ℤ) : Prop :=
  (∀ n, 0 < n → u n = v n) ∨
    (P = {p : ℕ | p.Prime} ∧ Extension Q v u)

theorem Compatible.neg {P Q : Set ℕ} {v u : ℕ → ℤ} (h : Compatible P Q v u) :
    Compatible P Q (fun n => -v n) (fun n => -u n) := by
  rcases h with he | ⟨hp,⟨C,K,hC,hK,hg⟩,hi,he⟩
  · exact Or.inl (fun n hn => congrArg Neg.neg (he n hn))
  · refine Or.inr ⟨hp,⟨C,K,hC,hK,?_⟩,?_,fun n hn hs => congrArg Neg.neg (he n hn hs)⟩
    · simpa only [Int.cast_neg, abs_neg] using hg
    · exact fun m n hm hn hQ hU => congrArg Neg.neg (hi m n hm hn hQ hU)

theorem Compatible.envelope {d : MStarDataDiv k} {Q : Set ℕ} {v u : ℕ → ℤ}
    (h : Compatible d.P₀ Q v u) (hd : DominatedBy d v) :
    HasEnvelope d.P₀ u := by
  rcases h with he | ⟨hp,hx⟩
  · obtain ⟨C,hC,hg⟩ := hd
    have hu : DominatedBy d u := by
      refine ⟨C,hC,fun n hn => ?_⟩
      rw [he n hn]
      exact hg n hn
    exact hu.hasEnvelope
  · rw [hp]
    exact hx.1.hasEnvelope

theorem compatible_normal (d : MStarDataDiv k) (e : MultiValueData a)
    (b : Fin rank) (hp : e.P₀ = d.P₀) (he : e.coeff = d.coeff)
    (ho : d.P₀ = {p : ℕ | p.Prime} → OtherClass e b)
    (hB : 2 ≤ B) {g : ℕ → ℤ} (hg : ∀ n, 0 < n → g n = d.coeff n)
    {f : ℕ → ℕ} (hf : IsCountOn (e.P b) f)
    {ψ u : ℕ → ℤ} {N : ℕ} {w Γ : ℝ} {s : ℕ → ℝ} (hψ : ProfileClass ψ N w Γ s)
    (hu : Compatible d.P₀ (e.P b) (fun n => ψ (f n) * g n) u)
    (hc : ∀ e' : MultiValueData a, e'.P = e.P → CardInputs e' hB b ψ) :
    IsNormal B (seriesValue B u) := by
  have hsub : e.P b ⊆ d.P₀ := hp ▸ (show e.P b ⊆ e.P₀ from fun _ h => ⟨b,h⟩)
  have henv := Compatible.envelope (d := doubled d) hu (dominated_of_count d hg hsub hf hψ)
  have had : Admissible e b ψ u := by
    refine ⟨f,hf,?_⟩
    rcases hu with hu | ⟨hp',hgr,hi,heq⟩
    · left
      intro n hn
      rw [he, ← hg n hn]
      exact hu n hn
    · refine Or.inr ⟨ho hp', hgr, hi, ?_⟩
      intro n hn hs
      simp only [he, ← hg n hn]
      exact heq n hn hs
  apply normal_of_cards hB had _ hc
  rw [hp]
  exact henv

theorem normal_after_neg (hB : 2 ≤ B) {u : ℕ → ℤ}
    (h : IsNormal B (seriesValue B (fun n => -u n))) :
    IsNormal B (seriesValue B u) := by
  apply (LambertDigits.Digits.Laws.isNormal_neg_iff hB _).mp
  simpa only [seriesValue, Int.cast_neg, neg_div, tsum_neg] using h

end LambertDigits.Resonance.Lattice
