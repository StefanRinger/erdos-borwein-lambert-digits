import LambertDigits.Binary.ProxyMarkField
import LambertDigits.Binary.ProxyLabelMasses
import LambertDigits.Binary.ProxyWindowSources
import LambertDigits.Binary.FiniteSources
import LambertDigits.Poisson.Hits.MomentsTauWeights

/-!
# Actual finite source labels and phase-dependent target intensities

For the height n-q*omega(n), the source residue is the target-height
residue. Consequently the correct intensity at a height cell is q*delta
on its matching source phase and zero on the other phases. The phase is
fixed before reading the prime-count model. This file keeps the original
initial-class averaging and the original finite local densities.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyMarkTargets
open FiniteEncoding LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
set_option backward.isDefEq.respectTransparency false

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)

/-- Positive periodic continuation, including the otherwise exceptional input zero. -/
def periodicLabel (hq : 0 < q) (n : ℕ) : FiniteProxyLabel d sites k₀ q :=
  finiteProxySourceLabel d sites k₀ hq
    (n % finiteLabelPeriod sites k₀ q + finiteLabelPeriod sites k₀ q)

theorem periodicLabel_periodic (hq : 0 < q) :
    Function.Periodic (periodicLabel d sites k₀ hq) (finiteLabelPeriod sites k₀ q) := by
  intro n
  simp only [periodicLabel, Nat.add_mod_right]

theorem periodicLabel_eq_iff (hq : 0 < q) (n : ℕ)
    (γ : FiniteProxyLabel d sites k₀ q) :
    periodicLabel d sites k₀ hq n = γ ↔
      periodicFiniteLabel sites d.S₀ k₀ q n = (γ.1, γ.2.val) := by
  rcases γ with ⟨cfg, ξ⟩
  simp only [periodicLabel, finiteProxySourceLabel, periodicFiniteLabel,
    finiteValuationLabel, Prod.mk.injEq, Fin.ext_iff]

theorem periodicLabel_source (hq : 0 < q)
    (hprime : ∀ p ∈ sites, Nat.Prime p) {n : ℕ} (hn : 0 < n) :
    periodicLabel d sites k₀ hq n = finiteProxySourceLabel d sites k₀ hq n := by
  rw [periodicLabel_eq_iff, periodicFiniteLabel_eq_source hq hprime hn]
  rfl

theorem periodicLabel_phase (hq : 0 < q) (n : ℕ) :
    (periodicLabel d sites k₀ hq n).2.val = n % q := by
  change (n % (q * valuationPeriod sites k₀) + q * valuationPeriod sites k₀) % q = n % q
  rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  exact Nat.mod_mod_of_dvd n (dvd_mul_right q (valuationPeriod sites k₀))

abbrev size : ℕ := Fintype.card (FiniteProxyLabel d sites k₀ q)

def cellLabel {J : ℕ} (v : Fin (J * size (q := q) d sites k₀)) :
    FiniteProxyLabel d sites k₀ q :=
  (Fintype.equivFin (FiniteProxyLabel d sites k₀ q)).symm (finProdFinEquiv.symm v).2

def heightCell (Y η : ℝ) (v : Fin (J Y η)) : ℕ × ℕ :=
  ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm v).val

/-- The mark of the unique source incidence at the given word and offset. -/
def sourceLabel (hq : 0 < q) (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k Y))
    (v : Fin (J Y η)) : Fin (size (q := q) d sites k₀) :=
  (Fintype.equivFin (FiniteProxyLabel d sites k₀ q))
    (periodicLabel d sites k₀ hq
      (coverIndex (heightCell Y η v).1 s.val + positionsIndex (heightCell Y η v).1 s.val i.val))

/-- The source phase of the target cell, before the read is sampled. -/
def cellPhase (hq : 0 < q) (Y η : ℝ) (s : Fin (Q Y)) (v : Fin (J Y η)) : Fin q :=
  ⟨(coverIndex (heightCell Y η v).1 s.val + (heightCell Y η v).2) % q,
    Nat.mod_lt _ hq⟩

def target (hq : 0 < q) (Y η : ℝ) (s : Fin (Q Y))
    (v : Fin (J Y η * size (q := q) d sites k₀)) : ℝ :=
  if (cellLabel d sites k₀ v).2 = cellPhase hq Y η s (marksCellProjection v)
  then (q : ℝ) * finiteProxyDensity d sites k₀ q (cellLabel d sites k₀ v) else 0

theorem target_bounds (hq : 0 < q) (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (s : Fin (Q Y)) (v : Fin (J Y η * size (q := q) d sites k₀)) :
    0 ≤ target d sites k₀ hq Y η s v ∧ target d sites k₀ hq Y η s v ≤ 1 := by
  unfold target
  split_ifs
  · exact finiteProxyDensity_scaled_bounds d k₀ hq hprime _
  · norm_num

def sourceWeight (hq : 0 < q) (Y : ℝ) (s : Fin (Q Y)) (dj : ℕ × ℕ) : ℝ :=
  (q : ℝ) * finiteProxyDensity d sites k₀ q
    (periodicLabel d sites k₀ hq (coverIndex dj.1 s.val + dj.2))

def sourceWeightSum (hq : 0 < q) (Y η : ℝ) (s : Fin (Q Y)) : ℝ :=
  ∑ dj ∈ incidences (words Y η) (LPrime Y), sourceWeight d sites k₀ hq Y s dj

theorem sourceWeight_bounds (hq : 0 < q) (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y : ℝ) (s : Fin (Q Y)) (dj : ℕ × ℕ) :
    0 ≤ sourceWeight d sites k₀ hq Y s dj ∧ sourceWeight d sites k₀ hq Y s dj ≤ 1 :=
  finiteProxyDensity_scaled_bounds d k₀ hq hprime _

/-- The target weight of a genuine hypothetical landing is the source
weight. In particular it does not depend on the sampled read value. -/
theorem target_landing (hq : 0 < q) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) (v : Fin (J Y η))
    (hv : v ∈ ProxyModel.sourceList q Y η good s i y) :
    target d sites k₀ hq Y η s
      (marksCellLift (sourceLabel d sites k₀ hq Y η s i) v) =
    sourceWeight d sites k₀ hq Y s
      ((heightCell Y η v).1, (heightCell Y η v).2 + q * (y + kappa Y s (heightCell Y η v).1 i.val)) := by
  let c := heightCell Y η v
  have hraw : c ∈ ProxyLists.rawList q (words Y η) (x0 Y) (ell Y)
      (LPrime Y) s.val (kappa Y s) (retained Y good s) i.val y :=
    (mem_encode_list_iff _ v).mp hv
  obtain ⟨_, hd, _, _, j, _, _, hj, hland⟩ := ProxyLists.mem_rawList_iff.mp hraw
  have hidx : positionsIndex c.1 s.val i.val = j := positions_index_eq (dilations_pos hd) hj
  have hphase : (periodicLabel d sites k₀ hq (coverIndex c.1 s.val + j)).2 =
      cellPhase hq Y η s v := by
    apply Fin.ext
    rw [periodicLabel_phase]
    change (coverIndex c.1 s.val + j) % q = (coverIndex c.1 s.val + c.2) % q
    rw [← hland]
    simp only [← Nat.add_assoc, Nat.add_mul_mod_self_left]
    rfl
  simp only [target, cellLabel, marksCellLift, Equiv.symm_apply_apply,
    marksCellProjection, sourceLabel]
  change (if (periodicLabel d sites k₀ hq (coverIndex c.1 s.val + positionsIndex c.1 s.val i.val)).2 =
    cellPhase hq Y η s v then _ else _) = _
  rw [hidx, if_pos hphase]
  change (q : ℝ) * finiteProxyDensity d sites k₀ q
      (periodicLabel d sites k₀ hq (coverIndex c.1 s.val + j)) = _
  change _ = (q : ℝ) * finiteProxyDensity d sites k₀ q
    (periodicLabel d sites k₀ hq
      (coverIndex c.1 s.val + (c.2 + q * (y + kappa Y s c.1 i.val))))
  rw [show c.2 + q * (y + kappa Y s c.1 i.val) = j from hland]

/-- Exact finite-label source means, with all original initial residues. -/
theorem initial_label_mean_eventually (hq : 0 < q)
    (hprime : ∀ p ∈ sites, Nat.Prime p) :
    ∀ᶠ Y : ℝ in atTop, ∀ γ : FiniteProxyLabel d sites k₀ q,
      ∀ v : ℕ, 0 < v → v ≤ D Y → ∀ j : ℕ,
        (∑ s : Fin (Q Y), initialWeight Y s *
          (if periodicLabel d sites k₀ hq (coverIndex v s.val + j) = γ then 1 else 0)) =
        finiteProxyDensity d sites k₀ q γ := by
  apply Filter.eventually_all.mpr
  intro γ
  have hh := finiteLabel_initialMean_eventually_exact hq hprime
    (fun z => z = (γ.1, γ.2.val))
  filter_upwards [hh] with Y hY
  intro v hv hvD j
  have he (n : ℕ) := periodicLabel_eq_iff d sites k₀ hq n γ
  simpa only [initialLabelMean, finiteProxyDensity, finiteLabelPeriod,
    ← he] using hY v hv hvD j

/-- The full source-weight mean has the required square-density constant. -/
theorem sourceWeight_mean_eventually (hq : 0 < q)
    (hprime : ∀ p ∈ sites, Nat.Prime p) :
    ∀ᶠ Y : ℝ in atTop, ∀ v : ℕ, 0 < v → v ≤ D Y → ∀ j : ℕ,
      (∑ s : Fin (Q Y), initialWeight Y s * sourceWeight d sites k₀ hq Y s (v,j)) =
        (q : ℝ) * ∑ γ : FiniteProxyLabel d sites k₀ q, (finiteProxyDensity d sites k₀ q γ)^2 := by
  filter_upwards [initial_label_mean_eventually d sites k₀ hq hprime] with Y hY
  intro v hv hvD j
  have hpoint (s : Fin (Q Y)) : sourceWeight d sites k₀ hq Y s (v,j) =
      ∑ γ : FiniteProxyLabel d sites k₀ q,
        (if periodicLabel d sites k₀ hq (coverIndex v s.val + j) = γ then 1 else 0) *
          ((q : ℝ) * finiteProxyDensity d sites k₀ q γ) := by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, sourceWeight]
  simp_rw [hpoint, mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc, ← sum_mul]
  simp_rw [hY _ v hv hvD j]
  apply sum_congr rfl
  intro γ _
  ring

theorem sourceWeightSum_mean_eventually (hq : 0 < q)
    (hprime : ∀ p ∈ sites, Nat.Prime p) :
    ∀ᶠ Y : ℝ in atTop, ∀ η : ℝ,
      (∑ s : Fin (Q Y), initialWeight Y s * sourceWeightSum d sites k₀ hq Y η s) =
        (I Y η : ℝ) * ((q : ℝ) * ∑ γ : FiniteProxyLabel d sites k₀ q,
          (finiteProxyDensity d sites k₀ q γ)^2) := by
  filter_upwards [sourceWeight_mean_eventually d sites k₀ hq hprime] with Y hY
  intro η
  unfold sourceWeightSum
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _dj ∈ incidences (words Y η) (LPrime Y),
        ((q : ℝ) * ∑ γ : FiniteProxyLabel d sites k₀ q,
          (finiteProxyDensity d sites k₀ q γ)^2) := by
      apply sum_congr rfl
      intro dj hdj
      have hd := (mem_product.mp hdj).1
      exact hY dj.1 (dilations_pos hd) (dilations_le hd) dj.2
    _ = _ := by simp only [sum_const, nsmul_eq_mul, card_incidences, I, M, mul_sum]

include d k₀ in
/-- The phase of each target cell is uniform under the original classes. -/
theorem initial_phase_mean_eventually (hq : 0 < q)
    (hprime : ∀ p ∈ sites, Nat.Prime p) :
    ∀ᶠ Y : ℝ in atTop, ∀ ξ : Fin q, ∀ v : ℕ, 0 < v → v ≤ D Y → ∀ j : ℕ,
      (∑ s : Fin (Q Y), initialWeight Y s *
        (if ξ.val = (coverIndex v s.val + j) % q then 1 else 0)) = 1 / (q : ℝ) := by
  filter_upwards [initial_label_mean_eventually d sites k₀ hq hprime] with Y hY
  intro ξ v hv hvD j
  have hpoint (s : Fin (Q Y)) :
      (if ξ.val = (coverIndex v s.val + j) % q then (1 : ℝ) else 0) =
      ∑ cfg : FiniteValuationConfig sites d.S₀ k₀,
        if periodicLabel d sites k₀ hq (coverIndex v s.val + j) = (cfg, ξ) then 1 else 0 := by
    rw [← periodicLabel_phase d sites k₀ hq]
    simp only [Prod.ext_iff, Fin.ext_iff]
    by_cases hξ : ξ.val = (periodicLabel d sites k₀ hq (coverIndex v s.val + j)).2.val
    · simp [hξ.symm]
    · have hξ' : (periodicLabel d sites k₀ hq (coverIndex v s.val + j)).2.val ≠ ξ.val := Ne.symm hξ
      simp [hξ, hξ']
  simp_rw [hpoint, mul_sum]
  rw [sum_comm]
  simp_rw [hY _ v hv hvD j]
  exact finiteProxyDensity_config_sum d k₀ hq hprime ξ

theorem sum_target_pow (hq : 0 < q) (Y η : ℝ) (s : Fin (Q Y)) (p : ℕ) :
    (∑ v : Fin (J Y η * size (q := q) d sites k₀), (target d sites k₀ hq Y η s v)^p) =
      ∑ v : Fin (J Y η), ∑ γ : FiniteProxyLabel d sites k₀ q,
        (if γ.2 = cellPhase hq Y η s v then
          (q : ℝ) * finiteProxyDensity d sites k₀ q γ else 0)^p := by
  calc
    _ = ∑ z : Fin (J Y η) × Fin (size (q := q) d sites k₀),
        (target d sites k₀ hq Y η s (finProdFinEquiv z))^p :=
      (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro v _
      exact Fintype.sum_equiv (Fintype.equivFin (FiniteProxyLabel d sites k₀ q)).symm
        _ _ (fun _ => by simp only [target, cellLabel, marksCellProjection,
          Equiv.symm_apply_apply])

/-- The prescribed intensity has exactly the square-density main term after
averaging the original initial residues. -/
theorem target_square_mean_eventually (hq : 0 < q)
    (hprime : ∀ p ∈ sites, Nat.Prime p) :
    ∀ᶠ Y : ℝ in atTop, ∀ η : ℝ,
      (∑ s : Fin (Q Y), initialWeight Y s *
        ∑ v : Fin (J Y η * size (q := q) d sites k₀), (target d sites k₀ hq Y η s v)^2) =
      (J Y η : ℝ) * ((q : ℝ) * ∑ γ : FiniteProxyLabel d sites k₀ q,
        (finiteProxyDensity d sites k₀ q γ)^2) := by
  filter_upwards [initial_phase_mean_eventually d sites k₀ hq hprime] with Y hY
  intro η
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hcell (v : Fin (J Y η)) (γ : FiniteProxyLabel d sites k₀ q) :
      (∑ s : Fin (Q Y), initialWeight Y s *
        (if γ.2 = cellPhase hq Y η s v then
          (q : ℝ) * finiteProxyDensity d sites k₀ q γ else 0)^2) =
      (q : ℝ) * (finiteProxyDensity d sites k₀ q γ)^2 := by
    have hd : (heightCell Y η v).1 ∈ words Y η :=
      (mem_product.mp ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm v).property).1
    have he := hY γ.2 (heightCell Y η v).1 (dilations_pos hd)
      (dilations_le hd) (heightCell Y η v).2
    have hp (s : Fin (Q Y)) :
        (if γ.2 = cellPhase hq Y η s v then
          (q : ℝ) * finiteProxyDensity d sites k₀ q γ else 0)^2 =
        (if γ.2.val = (coverIndex (heightCell Y η v).1 s.val + (heightCell Y η v).2) % q
          then (1 : ℝ) else 0) * ((q : ℝ) * finiteProxyDensity d sites k₀ q γ)^2 := by
      simp only [Fin.ext_iff, cellPhase]
      split_ifs <;> simp
    simp_rw [hp, ← mul_assoc]
    rw [← sum_mul, he]
    field_simp <;> ring
  calc
    _ = ∑ v : Fin (J Y η), ∑ γ : FiniteProxyLabel d sites k₀ q,
        ∑ s : Fin (Q Y), initialWeight Y s *
          (if γ.2 = cellPhase hq Y η s v then
            (q : ℝ) * finiteProxyDensity d sites k₀ q γ else 0)^2 := by
      simp_rw [sum_target_pow, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [sum_comm]
    _ = ∑ _v : Fin (J Y η), ∑ γ : FiniteProxyLabel d sites k₀ q,
        (q : ℝ) * (finiteProxyDensity d sites k₀ q γ)^2 := by
      apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro γ _
      exact hcell v γ
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_sum]

#print axioms target_landing
#print axioms initial_label_mean_eventually
#print axioms sourceWeightSum_mean_eventually
#print axioms target_square_mean_eventually

end LambertDigits.Binary.ProxyMarkTargets
