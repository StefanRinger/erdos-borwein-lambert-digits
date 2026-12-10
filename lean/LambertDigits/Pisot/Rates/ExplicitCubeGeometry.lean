import LambertDigits.Pisot.Transfer.ExchangeTorus

/-! Explicit cube target width and strict separation for the effective Pisot rate.
-/
noncomputable section
open Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical Matrix
namespace LambertDigits.Pisot.Rates
variable {q : ℕ}

/-- `thm:rate-pisot`, `lem:targets`: the actual target-width constant.
-/
def explicitCubeWidth (β : ℝ) (e : Fin q → ℝ) (J : ℕ) : ℝ :=
  2*β/((J:ℝ)*‖e‖)

/-- `thm:rate-pisot`, `lem:targets`: the actual strict separation constant.
-/
def explicitCubeGap (e : Fin q → ℝ) (J : ℕ) : ℝ :=
  (1-3/(J:ℝ))/‖e‖

/-- `lem:targets`: the true target cover with the displayed geometric constants.
-/
theorem cube_line_targets_explicit
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 1 < β)
    (e : Fin q → ℝ) (he0 : e ≠ 0) (he : realMatrixMap A e = β • e)
    (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1 / 4) :
    0 < explicitCubeWidth β e J ∧ 0 < explicitCubeGap e J ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ θ offset : Fin q → ℝ,
      ∀ w : Fin ℓ → (Fin q → Fin J),
      ∃ I : Set (Fin q → ℤ), I.Countable ∧
      ∃ a b : I → ℝ,
        torusItineraryLineTarget A J hJ θ offset e w ⊆ ⋃ i, Set.Icc (a i) (b i) ∧
        (∀ i, a i ≤ b i ∧ b i - a i ≤ explicitCubeWidth β e J / β ^ ℓ) ∧
        (∀ i j, i ≠ j → b i + explicitCubeGap e J ≤ a j ∨ b j + explicitCubeGap e J ≤ a i) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hen : 0 < ‖e‖ := norm_pos_iff.mpr he0
  have honeJ : (1 : ℝ) / J < 1 / 4 := by
    calc
      _ ≤ (1 + integerMatrixMaxRowMass A) / (J : ℝ) := by
        apply div_le_div_of_nonneg_right _ hJr.le
        have hn : 0 ≤ integerMatrixMaxRowMass A := norm_nonneg _
        linarith
      _ < _ := hgrid
  let C_T := 2 * β / ((J : ℝ) * ‖e‖)
  let gap := (1 - 3 / (J : ℝ)) / ‖e‖
  have hgap : 0 < gap := by
    apply div_pos _ hen
    have hid : (3 : ℝ) / J = 3 * (1 / (J : ℝ)) := by ring
    rw [hid]
    linarith
  refine ⟨by change 0 < C_T; dsimp [C_T]; positivity, hgap, ?_⟩
  intro ℓ hℓ θ offset w
  let target := torusItineraryLineTarget A J hJ θ offset e w
  let I : Set (Fin q → ℤ) :=
    {z | ∃ T : ℝ, T ∈ target ∧ cubeLiftIndex θ (offset + T • e) = z}
  let center : I → ℝ := fun i => Classical.choose i.property
  have hcenter (i : I) : center i ∈ target ∧
      cubeLiftIndex θ (offset + center i • e) = i.val := Classical.choose_spec i.property
  let radius := (1 / (J : ℝ)) / (β ^ (ℓ - 1) * ‖e‖)
  let radius0 := (1 / (J : ℝ)) / ‖e‖
  have hrpos : 0 < radius := div_pos (one_div_pos.mpr hJr)
    (mul_pos (pow_pos hβ0 _) hen)
  have hrbound : radius ≤ radius0 := by
    apply div_le_div_of_nonneg_left (by positivity) hen
    have hp : 1 ≤ β ^ (ℓ - 1) := one_le_pow₀ hβ.le
    nlinarith
  have hpower : β ^ ℓ = β ^ (ℓ - 1) * β := by
    calc
      β ^ ℓ = β ^ ((ℓ - 1) + 1) := by congr 1; omega
      _ = _ := pow_succ β _
  have hrlen : 2 * radius = C_T / β ^ ℓ := by
    dsimp [radius, C_T]
    rw [hpower]
    field_simp [hJr.ne', hen.ne', hβ0.ne', pow_ne_zero _ hβ0.ne']
  refine ⟨I, Set.to_countable _, (fun i => center i - radius),
    (fun i => center i + radius), ?_, ?_, ?_⟩
  · intro T hT
    let i : I := ⟨cubeLiftIndex θ (offset + T • e), ⟨T, hT, rfl⟩⟩
    have hword : cubeItinerary A J hJ θ (torusQuotient (offset + T • e)) ℓ 0 =
        cubeItinerary A J hJ θ (torusQuotient (offset + center i • e)) ℓ 0 :=
      hT.trans (hcenter i).1.symm
    have hsmall := cubeItinerary_line_same_lift_diameter hℓ A β hβ e he0 he J hJ
      (by linarith : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1)
      θ offset T (center i) hword (hcenter i).2.symm
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change center i - radius ≤ T ∧ T ≤ center i + radius
    change |T - center i| < radius at hsmall
    exact ⟨by linarith [(abs_lt.mp hsmall).1], by linarith [(abs_lt.mp hsmall).2]⟩
  · intro i
    constructor
    · linarith
    · change center i + radius - (center i - radius) ≤ C_T / β^ℓ
      linarith [hrlen]
  · intro i j hij
    have hlift : cubeLiftIndex θ (offset + center i • e) ≠
        cubeLiftIndex θ (offset + center j • e) := by
      intro hh
      apply hij
      apply Subtype.ext
      exact (hcenter i).2.symm.trans (hh.trans (hcenter j).2)
    have hword : cubeItinerary A J hJ θ (torusQuotient (offset + center i • e)) ℓ 0 =
        cubeItinerary A J hJ θ (torusQuotient (offset + center j • e)) ℓ 0 :=
      (hcenter i).1.trans (hcenter j).1.symm
    have hd := cubeItinerary_line_distinct_lift_gap hℓ A e he0 J hJ θ offset
      (center i) (center j) hword hlift
    have hidentity : (1 - 1 / (J : ℝ)) / ‖e‖ = gap + 2 * radius0 := by
      dsimp [gap, radius0]
      ring
    rw [hidentity] at hd
    change center i + radius + gap ≤ center j - radius ∨
      center j + radius + gap ≤ center i - radius
    rcases le_total (center i) (center j) with hc | hc
    · left
      rw [abs_of_nonpos (sub_nonpos.mpr hc)] at hd
      linarith
    · right
      rw [abs_of_nonneg (sub_nonneg.mpr hc)] at hd
      linarith

/-- `thm:rate-pisot`: exact pivot isolation with the displayed constants.
-/
theorem cube_pivot_isolation_explicit {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 1 < β)
    (v : Fin q → ℝ) (hv0 : v ≠ 0) (hv : realMatrixMap A v = β • v)
    (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1 / 4) :
    ∀ (ell : ℕ), 1 ≤ ell → ∀ θ outer : Fin q → ℝ,
      ∀ word : Fin ell → Fin q → Fin J,
      ∀ (Ω : Type), ∀ P : Ω → Prop, ∀ pivot rest : Ω → ℝ,
      ∀ γ base H τ : ℝ, γ ≠ 0 → H + τ < explicitCubeGap v J / |γ| →
      (∀ ω, P ω → 0 ≤ pivot ω ∧ pivot ω ≤ H) →
      (∀ ω, P ω → 0 ≤ rest ω ∧ rest ω ≤ τ) →
      (∀ ω, P ω → cubeItinerary A J hJ θ
        (torusQuotient (outer + (γ * (base + pivot ω + rest ω)) • v)) ell 0 = word) →
      ∃ u : ℝ, ∀ ω, P ω →
        u ≤ pivot ω ∧ pivot ω ≤ u + ((explicitCubeWidth β v J / β ^ ell) / |γ| + τ) := by
  have htargets := (cube_line_targets_explicit A β hβ v hv0 hv J hJ hgrid).2.2
  let CT := explicitCubeWidth β v J
  let gap := explicitCubeGap v J
  intro ell hell θ outer word Ω P pivot rest γ base H τ hγ hsmall hpivot hrest hword
  obtain ⟨I, _hI, a, b, hcover, hab, hsep⟩ := htargets ell hell θ outer word
  obtain ⟨a', b', hdivide, hab', hsep'⟩ := separated_intervals_divide a b
    (CT / β ^ ell) gap γ hγ (fun i => (hab i).1) (fun i => (hab i).2) hsep
  apply pivot_in_separated_interval_of_total_lt P pivot rest a' b'
    base ((CT / β ^ ell) / |γ|) (gap / |γ|) H τ
    (fun i => (hab' i).2) hsep' hsmall hpivot hrest
  intro ω hω
  apply (hdivide _).mp
  apply hcover
  exact hword ω hω

/-- `thm:rate-pisot`: actual exchange geometry with definitionally explicit constants.
-/
def explicitCubeGeometry (A : Matrix (Fin q) (Fin q) ℤ)
    (β : ℝ) (hβ : 1 < β) (v : Fin q → ℝ) (hv0 : v ≠ 0)
    (hv : realMatrixMap A v = β • v) (J : ℕ) (hJ : 0 < J)
    (hgrid : (1+integerMatrixMaxRowMass A)/(J:ℝ) < 1/4) :
    CubeExchangeGeometry A β v J hJ where
  width := explicitCubeWidth β v J
  gap := explicitCubeGap v J
  width_pos := (cube_line_targets_explicit A β hβ v hv0 hv J hJ hgrid).1
  gap_pos := (cube_line_targets_explicit A β hβ v hv0 hv J hJ hgrid).2.1
  isolate := cube_pivot_isolation_explicit A β hβ v hv0 hv J hJ hgrid

/-- The selected width is the displayed number, without existential choice. -/
theorem explicitCubeGeometry_width (A : Matrix (Fin q) (Fin q) ℤ)
    (β : ℝ) (hβ : 1 < β) (v : Fin q → ℝ) (hv0 : v ≠ 0)
    (hv : realMatrixMap A v = β • v) (J : ℕ) (hJ : 0 < J)
    (hgrid : (1+integerMatrixMaxRowMass A)/(J:ℝ) < 1/4) :
    (explicitCubeGeometry A β hβ v hv0 hv J hJ hgrid).width = 2*β/((J:ℝ)*‖v‖) := rfl

/-- The selected strict gap is the displayed number, without existential choice. -/
theorem explicitCubeGeometry_gap (A : Matrix (Fin q) (Fin q) ℤ)
    (β : ℝ) (hβ : 1 < β) (v : Fin q → ℝ) (hv0 : v ≠ 0)
    (hv : realMatrixMap A v = β • v) (J : ℕ) (hJ : 0 < J)
    (hgrid : (1+integerMatrixMaxRowMass A)/(J:ℝ) < 1/4) :
    (explicitCubeGeometry A β hβ v hv0 hv J hJ hgrid).gap = (1-3/(J:ℝ))/‖v‖ := rfl

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.cube_line_targets_explicit

#print axioms LambertDigits.Pisot.Rates.cube_pivot_isolation_explicit

#print axioms LambertDigits.Pisot.Rates.explicitCubeGeometry

#print axioms LambertDigits.Pisot.Rates.explicitCubeGeometry_width

#print axioms LambertDigits.Pisot.Rates.explicitCubeGeometry_gap
