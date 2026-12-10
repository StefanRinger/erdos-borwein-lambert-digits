import LambertDigits.Resonance.ProfileClasses
import LambertDigits.Resonance.ProfileBounds

/-! # From the two card selections to both families on the resonant lattice -/

noncomputable section
open Filter
open scoped Classical Topology

namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.Normality.Divergence
open LambertDigits.Profiles.Adaptive
open LambertDigits.Digits.Foundation.BinaryObstruction
open LambertDigits.Resonance.ZeroBlocks

variable {c r t : ℕ} {δ : ℝ}

theorem ProfileCards.monotone (h : ProfileCards)
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (hB : 2 ≤ c ^ r)
    (d : MultiValueData (fun _ : Fin 1 => c ^ t))
    (hδ : 0 < δ) {ψ : ℕ → ℤ} {N : ℕ} {w Γ : ℝ} {s : ℕ → ℝ}
    (hψ : ProfileClass ψ N w Γ s) (hm : MonotoneOn ψ (Set.Ici N))
    (hs : ∀ᶠ v : ℕ in atTop, (v : ℝ) ^ (δ - 1/2) ≤ s v) :
    CardInputs d hB 0 ψ := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hs
  let K := max (max M N) 1
  have hN : N ≤ K := (le_max_right M N).trans (le_max_left _ _)
  have hM' : M ≤ K := (le_max_left M N).trans (le_max_left _ _)
  have hm' := hm.mono (Set.Ici_subset_Ici.mpr hN)
  have hψ' : ProfileClass ψ K w Γ s :=
    ⟨hψ.widthPos,hψ.gammaGeOne,Or.inl hm',
      fun v hv => hψ.slopeNonneg v (hN.trans hv),
      fun v hv => hψ.window v (hN.trans hv)⟩
  apply h hc hr ht hB d (δ := min δ (1/4)) (lt_min hδ (by norm_num)) (min_le_right _ _)
    (le_max_right _ _) hψ' hm'
  intro v hv
  apply le_trans _ (hM v (hM'.trans hv))
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (show 1 ≤ v from (le_max_right _ 1).trans hv)
  · exact sub_le_sub_right (min_le_left _ _) _

theorem SplitMass.smaller {P Q : Set ℕ} {ε : ℝ} (h : SplitMass P Q δ) (he : ε ≤ δ) :
    SplitMass P Q ε := by
  filter_upwards [h] with x hx
  have hh := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ activeMass P x from le_trans (by norm_num) (activeMass_ge_two _ _)) he
  exact ⟨hh.trans hx.1, hh.trans hx.2⟩

theorem profileAndSplit_of_cards (hp : ProfileCards) (hs : SplitCards)
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (hδ : 0 < δ)
    (d : MStarDataDiv (c ^ t)) {g : ℕ → ℤ} (hg : ∀ n, 0 < n → g n = d.coeff n) :
    ProfileAndSplit d.P₀ g δ (fun Q v => ∀ u : ℕ → ℤ, Compatible d.P₀ Q v u →
      IsNormal (c ^ r) (seriesValue (c ^ r) u)) := by
  have hB : 2 ≤ c ^ r := hc.trans (Nat.le_self_pow (by omega : r ≠ 0) c)
  constructor
  · intro f hf ψ N w Γ s hψ hslope u hu
    have ho : d.P₀ = {p : ℕ | p.Prime} → OtherClass (MultiValueData.ofSingle d) 0 := by
      intro he
      exact Or.inl (fun p h => (show p ∈ d.P₀ from he.symm ▸ h))
    rcases hψ.monotoneTail with hm | hm
    · exact compatible_normal d (MultiValueData.ofSingle d) 0 (single_active d) rfl ho hB
        hg hf hψ hu (fun e _ => hp.monotone hc hr ht hB e hδ hψ hm hslope)
    · have hu' : Compatible d.P₀ d.P₀ (fun n => -ψ (f n) * g n) (fun n => -u n) := by
        simpa only [neg_mul] using hu.neg
      have hm' : MonotoneOn (fun n => -ψ n) (Set.Ici N) :=
        fun _ hx _ hy hxy => neg_le_neg (hm hx hy hxy)
      exact normal_after_neg hB (compatible_normal d (MultiValueData.ofSingle d) 0
        (single_active d) rfl ho hB hg hf hψ.neg hu'
        (fun e _ => hp.monotone hc hr ht hB e hδ hψ.neg hm' hslope))
  · intro Q hQ hm f hf u hu
    have ho : d.P₀ = {p : ℕ | p.Prime} → OtherClass (twoLabelData d hQ) 0 := by
      intro he
      refine Or.inr ⟨1, fun p h => ?_⟩
      change p ∉ Q ↔ p ∈ d.P₀ \ Q
      exact ⟨fun h' => ⟨he.symm ▸ h,h'⟩,fun h' => h'.2⟩
    apply compatible_normal d (twoLabelData d hQ) 0 (twoClasses_active hQ) rfl ho hB
      hg hf identityProfile hu
    intro e he
    apply hs hc hr ht hB e (δ := min δ (1/4)) (lt_min hδ (by norm_num)) (min_le_right _ _)
    have hP : e.P₀ = d.P₀ := (congrArg activePrimes he).trans (twoClasses_active hQ)
    rw [hP,he]
    exact hm.smaller (min_le_left _ _)

/-- All analytic and arithmetic steps apart from the two finite card selections. -/
theorem profiles_of_cards (hp : ProfileCards) (hs : SplitCards) : ProfilesOnLattice := by
  intro c r t hc hr ht δ hδ
  constructor
  · intro d g hg
    obtain ⟨hp',hs'⟩ := profileAndSplit_of_cards hp hs hc hr ht hδ d hg
    constructor
    · intro f hf ψ N w Γ s hψ hsl
      exact hp' hf hψ hsl _ (Or.inl (fun _ _ => rfl))
    · intro Q hQ hm f hf
      exact hs' hQ hm hf _ (Or.inl (fun _ _ => rfl))
  · rintro g ⟨d,hg⟩
    have he : ∀ n, 0 < n → g n = (MStarDataDiv.ofMertens d.toStar).coeff n := by
      intro n hn
      rw [MStarDataDiv.coeff_ofMertens, MData.toStar_coeff, hg n hn]
    obtain ⟨hp',hs'⟩ := profileAndSplit_of_cards hp hs hc hr ht hδ _ he
    constructor
    · intro f hf ψ N w Γ s hψ hsl u hu
      exact hp' hf hψ hsl u (Or.inr ⟨rfl,hu⟩)
    · intro Q hQ hm f hf u hu
      exact hs' hQ hm hf u (Or.inr ⟨rfl,hu⟩)

end LambertDigits.Resonance.Lattice
