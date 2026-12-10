import LambertDigits.MultiValue.Model.Mass
import LambertDigits.Resonance.Geometry.Converse.Diophantine

/-! # The eligible classes in the adaptive normality hypothesis

One hypothesis uses a single independent class of positive relative mass;
the adaptive hypothesis allows their union to carry the mass. These
definitions keep the distinction explicit.
-/

noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators

namespace LambertDigits.MultiValue.Model.MultiValueData

variable {r : ℕ} {a : Fin r → ℕ} (d : MultiValueData a)

/-- exactly the labels whose value is independent
of the expansion base. No positive mass is built into this finite set.
-/
def independentClasses (_d : MultiValueData a) (B : ℕ) : Finset (Fin r) :=
  Finset.univ.filter (fun b => LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (a b) B)

@[simp] theorem mem_independentClasses (B : ℕ) (b : Fin r) :
    b ∈ d.independentClasses B ↔
      LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (a b) B := by
  simp [independentClasses]

/-- positive combined relative mass of all
independent classes. This condition permits the largest class to vary.
-/
def HasIndependentMassShare (B : ℕ) : Prop :=
  d.HasPositiveCombinedMassShare (d.independentClasses B)

/-- one eligible positive share implies the combined share.
-/
theorem positiveCombinedMassShare_of_member {I : Finset (Fin r)} {b : Fin r}
    (hb : b ∈ I) (hshare : d.HasPositiveMassShare b) :
    d.HasPositiveCombinedMassShare I := by
  obtain ⟨c, hc, hmass⟩ := hshare
  refine ⟨c, hc, hmass.mono (fun x hx => hx.trans ?_)⟩
  exact Finset.single_le_sum (fun k _ => d.classMass_nonneg k x) hb

/-- The mass hypothesis follows from the stated assumptions.
-/
theorem independentMassShare_of_positive_share {B : ℕ} {b : Fin r}
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (a b) B)
    (hshare : d.HasPositiveMassShare b) : d.HasIndependentMassShare B :=
  d.positiveCombinedMassShare_of_member ((d.mem_independentClasses B b).mpr hind) hshare

/-- a positive combined share has an eligible
independent value; this does not assert that a fixed class has positive liminf.
-/
theorem exists_independent_of_massShare {B : ℕ} (h : d.HasIndependentMassShare B) :
    ∃ b, LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (a b) B := by
  obtain ⟨b, hb⟩ := d.nonempty_of_positiveCombinedMassShare h
  exact ⟨b, (d.mem_independentClasses B b).mp hb⟩

/-- when every class has positive relative mass,
the adaptive mass hypothesis is exactly existence of an independent value.
-/
theorem independentMassShare_iff_exists (B : ℕ)
    (hshare : ∀ b, d.HasPositiveMassShare b) :
    d.HasIndependentMassShare B ↔
      ∃ b, LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (a b) B := by
  constructor
  · exact d.exists_independent_of_massShare
  · rintro ⟨b, hb⟩
    exact d.independentMassShare_of_positive_share hb (hshare b)

/-- the actual selected class is independent
at every scale, and eventually carries a uniform positive share divided by r.
-/
theorem exists_independent_adaptive_pivot {B : ℕ} (h : d.HasIndependentMassShare B) :
    ∃ c : ℝ, 0 < c ∧ ∃ pivot : ℝ → Fin r,
      (∀ x, LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (a (pivot x)) B) ∧
      (∀ᶠ x : ℝ in atTop, (c / r) * d.activeMass x ≤ d.classMass (pivot x) x) := by
  obtain ⟨c, hc, pivot, hpivot, hmass⟩ := d.exists_adaptive_pivot h
  exact ⟨c, hc, pivot, fun x => (d.mem_independentClasses B _).mp (hpivot x), hmass⟩

/-- omitting mass negligible relative to A(x) preserves
a positive combined share, with an explicit factor one half.
-/
theorem combined_share_after_small_loss (I : Finset (Fin r))
    (windowMass : ℝ → Fin r → ℝ) (loss : ℝ → ℝ)
    (hshare : d.HasPositiveCombinedMassShare I)
    (hloss : Tendsto (fun x => loss x / d.activeMass x) atTop (𝓝 0))
    (hwindow : ∀ᶠ x : ℝ in atTop,
      (∑ b ∈ I, d.classMass b x) ≤ (∑ b ∈ I, windowMass x b) + loss x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      c * d.activeMass x ≤ ∑ b ∈ I, windowMass x b := by
  obtain ⟨c, hc, hmass⟩ := hshare
  refine ⟨c / 2, by positivity, ?_⟩
  have hl := hloss.eventually (gt_mem_nhds (show (0 : ℝ) < c / 2 by positivity))
  filter_upwards [hmass, hwindow, hl] with x hm hw hlx
  have hpos : 0 < d.activeMass x :=
    lt_of_lt_of_le (by norm_num) (d.activeMass_ge_two x)
  have hlbound : loss x ≤ (c / 2) * d.activeMass x :=
    (div_le_iff₀ hpos).mp hlx.le
  linarith

/-- At the actual prime window: after a relatively
negligible omission there is a uniform, scale-dependent eligible pivot.
-/
theorem exists_adaptive_window_pivot (I : Finset (Fin r))
    (windowMass : ℝ → Fin r → ℝ) (loss : ℝ → ℝ)
    (hshare : d.HasPositiveCombinedMassShare I)
    (hnonneg : ∀ᶠ x : ℝ in atTop, ∀ b ∈ I, 0 ≤ windowMass x b)
    (hloss : Tendsto (fun x => loss x / d.activeMass x) atTop (𝓝 0))
    (hwindow : ∀ᶠ x : ℝ in atTop,
      (∑ b ∈ I, d.classMass b x) ≤ (∑ b ∈ I, windowMass x b) + loss x) :
    ∃ c : ℝ, 0 < c ∧ ∃ pivot : ℝ → Fin r,
      (∀ x, pivot x ∈ I) ∧
      (∀ᶠ x : ℝ in atTop, (c / r) * d.activeMass x ≤ windowMass x (pivot x)) := by
  have hne := d.nonempty_of_positiveCombinedMassShare hshare
  obtain ⟨c, hc, hbound⟩ := d.combined_share_after_small_loss I windowMass loss
    hshare hloss hwindow
  exact ⟨c, hc, LambertDigits.MultiValue.Model.exists_eventually_large_mass_pivot I hne
    windowMass d.activeMass c atTop hnonneg hbound⟩

end LambertDigits.MultiValue.Model.MultiValueData
