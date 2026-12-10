import LambertDigits.Binary.ProxyPhases
import LambertDigits.Collision.FourierPairs

/-!
# Exact congruence division of proxy collisions

After fixing the two subcells and the required height difference, a
collision is impossible unless its integer right side is divisible by t.
In the divisible case its Fourier defect is an ordinary omega difference
minus that quotient. Thus the existing one-frequency omega tests suffice;
there is no need to introduce t major arcs. The source distance and the
prescribed omega difference remain separate parameters throughout.
-/

noncomputable section
open Finset MeasureTheory
open scoped BigOperators Classical

namespace LambertDigits.Binary.ProxyCollision

def omegaDifference (n m : ℕ) : ℤ :=
  (LambertDigits.Digits.Laws.omega m : ℤ) - (LambertDigits.Digits.Laws.omega n : ℤ)

def pairRightSide (r b ρ₁ ρ₂ : ℕ) (offset : ℤ) : ℤ :=
  (r : ℤ) * b + (ρ₂ : ℤ) - ρ₁ - (r : ℤ) * offset

theorem proxy_height_difference_iff {r t n b ρ₁ ρ₂ : ℕ} (hr : 0 < r)
    (hρ₁ : proxySubcell r t n = ρ₁)
    (hρ₂ : proxySubcell r t (n + b) = ρ₂) (offset : ℤ) :
    proxyHeight r t (n + b) - proxyHeight r t n = offset ↔
      (t : ℤ) * omegaDifference n (n + b) = pairRightSide r b ρ₁ ρ₂ offset := by
  have h₁ := proxy_lattice_identity r t n
  have h₂ := proxy_lattice_identity r t (n + b)
  rw [hρ₁] at h₁
  rw [hρ₂, Nat.cast_add] at h₂
  have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : (t : ℤ) * omegaDifference n (n + b) - pairRightSide r b ρ₁ ρ₂ offset =
      (r : ℤ) * (offset - (proxyHeight r t (n + b) - proxyHeight r t n)) := by
    unfold omegaDifference pairRightSide
    nlinarith
  constructor
  · intro hh
    have hz : (t : ℤ) * omegaDifference n (n + b) - pairRightSide r b ρ₁ ρ₂ offset = 0 := by
      rw [he, hh, sub_self, mul_zero]
    exact sub_eq_zero.mp hz
  · intro hh
    have hz : (r : ℤ) * (offset - (proxyHeight r t (n + b) - proxyHeight r t n)) = 0 := by
      rw [← he, hh, sub_self]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hr0)).symm

theorem proxy_collision_requires_divisibility {r t n b ρ₁ ρ₂ : ℕ} (hr : 0 < r)
    (hρ₁ : proxySubcell r t n = ρ₁)
    (hρ₂ : proxySubcell r t (n + b) = ρ₂) {offset : ℤ}
    (hh : proxyHeight r t (n + b) - proxyHeight r t n = offset) :
    (t : ℤ) ∣ pairRightSide r b ρ₁ ρ₂ offset := by
  exact ⟨omegaDifference n (n + b),
    ((proxy_height_difference_iff hr hρ₁ hρ₂ offset).mp hh).symm⟩

theorem proxy_height_difference_iff_quotient {r t n b ρ₁ ρ₂ : ℕ}
    (hr : 0 < r) (ht : 0 < t)
    (hρ₁ : proxySubcell r t n = ρ₁)
    (hρ₂ : proxySubcell r t (n + b) = ρ₂) (offset : ℤ)
    (hdiv : (t : ℤ) ∣ pairRightSide r b ρ₁ ρ₂ offset) :
    proxyHeight r t (n + b) - proxyHeight r t n = offset ↔
      omegaDifference n (n + b) = pairRightSide r b ρ₁ ρ₂ offset / t := by
  rw [proxy_height_difference_iff hr hρ₁ hρ₂ offset]
  have ht0 : (t : ℤ) ≠ 0 := by exact_mod_cast ht.ne'
  simpa only [eq_comm] using
    (Int.ediv_eq_iff_eq_mul_right ht0 hdiv).symm

def subcellSources (S : Finset ℕ) (r t b ρ₁ ρ₂ : ℕ) : Finset ℕ :=
  S.filter (fun n => proxySubcell r t n = ρ₁ ∧ proxySubcell r t (n + b) = ρ₂)

def collisionSources (S : Finset ℕ) (r t b ρ₁ ρ₂ : ℕ) (offset : ℤ) : Finset ℕ :=
  (subcellSources S r t b ρ₁ ρ₂).filter
    (fun n => proxyHeight r t (n + b) - proxyHeight r t n = offset)

theorem collisionSources_empty_of_not_dvd (S : Finset ℕ) {r t b ρ₁ ρ₂ : ℕ}
    (hr : 0 < r) (offset : ℤ)
    (hdiv : ¬ (t : ℤ) ∣ pairRightSide r b ρ₁ ρ₂ offset) :
    collisionSources S r t b ρ₁ ρ₂ offset = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hnS, hh⟩ := mem_filter.mp hn
  obtain ⟨_, hρ₁, hρ₂⟩ := mem_filter.mp hnS
  exact hdiv (proxy_collision_requires_divisibility hr hρ₁ hρ₂ hh)

theorem collisionSources_eq_quotient (S : Finset ℕ) {r t b ρ₁ ρ₂ : ℕ}
    (hr : 0 < r) (ht : 0 < t) (offset : ℤ)
    (hdiv : (t : ℤ) ∣ pairRightSide r b ρ₁ ρ₂ offset) :
    collisionSources S r t b ρ₁ ρ₂ offset =
      (subcellSources S r t b ρ₁ ρ₂).filter (fun n =>
        omegaDifference n (n + b) - pairRightSide r b ρ₁ ρ₂ offset / t = 0) := by
  apply filter_congr
  intro n hn
  obtain ⟨_, hρ₁, hρ₂⟩ := mem_filter.mp hn
  rw [sub_eq_zero, proxy_height_difference_iff_quotient hr ht hρ₁ hρ₂ offset hdiv]

/-- Exact reduction before Fourier analysis, valid with any additional
finite source filters, including artificial code classes. -/
theorem collisionSources_count_fourier (S : Finset ℕ) {r t b ρ₁ ρ₂ : ℕ}
    (hr : 0 < r) (ht : 0 < t) (offset : ℤ) :
    ((collisionSources S r t b ρ₁ ρ₂ offset).card : ℂ) =
      if (t : ℤ) ∣ pairRightSide r b ρ₁ ρ₂ offset then
        ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ∑ n ∈ subcellSources S r t b ρ₁ ρ₂,
            LambertDigits.Collision.ePhase (θ * ((omegaDifference n (n + b) -
              pairRightSide r b ρ₁ ρ₂ offset / t : ℤ) : ℝ))
      else 0 := by
  split_ifs with hdiv
  · rw [collisionSources_eq_quotient S hr ht offset hdiv]
    exact LambertDigits.Collision.finite_count_fourier _ _
  · simp [collisionSources_empty_of_not_dvd S hr offset hdiv]

theorem binary_collision_iff_quotient {t n b : ℕ} (ht : 0 < t) :
    proxyHeight 1 t (n + b) = proxyHeight 1 t n ↔
      (t : ℤ) ∣ (b : ℤ) ∧ omegaDifference n (n + b) = (b : ℤ) / t := by
  have hρ₁ : proxySubcell 1 t n = 0 := proxySubcell_one t n
  have hρ₂ : proxySubcell 1 t (n + b) = 0 := proxySubcell_one t (n + b)
  have hR : pairRightSide 1 b 0 0 0 = (b : ℤ) := by simp [pairRightSide]
  constructor
  · intro hh
    have hh0 : proxyHeight 1 t (n + b) - proxyHeight 1 t n = 0 := sub_eq_zero.mpr hh
    have hd := proxy_collision_requires_divisibility (by decide : 0 < 1) hρ₁ hρ₂ hh0
    have he := (proxy_height_difference_iff_quotient (by decide : 0 < 1) ht
      hρ₁ hρ₂ 0 hd).mp hh0
    exact ⟨by simpa only [hR] using hd, by simpa only [hR] using he⟩
  · rintro ⟨hd, he⟩
    apply sub_eq_zero.mp
    exact (proxy_height_difference_iff_quotient (by decide : 0 < 1) ht
      hρ₁ hρ₂ 0 (by simpa only [hR] using hd)).mpr (by simpa only [hR] using he)

theorem binary_collision_mul_gap_iff {t : ℕ} (ht : 0 < t) (n q : ℕ) :
    proxyHeight 1 t (n + t * q) = proxyHeight 1 t n ↔
      omegaDifference n (n + t * q) = (q : ℤ) := by
  have ht0 : (t : ℤ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [binary_collision_iff_quotient ht]
  simp only [Nat.cast_mul, dvd_mul_right, true_and, Int.mul_ediv_cancel_left _ ht0]

theorem binary_collision_sources_fourier (S : Finset ℕ) {t : ℕ}
    (ht : 0 < t) (q : ℕ) :
    ((S.filter (fun n => proxyHeight 1 t (n + t * q) = proxyHeight 1 t n)).card : ℂ) =
      ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ∑ n ∈ S, LambertDigits.Collision.ePhase
          (θ * ((omegaDifference n (n + t * q) - q : ℤ) : ℝ)) := by
  have he : S.filter (fun n => proxyHeight 1 t (n + t * q) = proxyHeight 1 t n) =
      S.filter (fun n => omegaDifference n (n + t * q) - q = 0) := by
    apply filter_congr
    intro n _
    rw [binary_collision_mul_gap_iff ht n q, sub_eq_zero]
  rw [he]
  exact LambertDigits.Collision.finite_count_fourier S _

/-- The quotient enters only in a scalar phase of norm one. The two
multiplicative omega tests have the ordinary frequencies `-θ` and `θ`. -/
theorem quotient_phase_factorization (n b : ℕ) (target : ℤ) (θ : ℝ) :
    LambertDigits.Collision.ePhase (θ * ((omegaDifference n (n + b) - target : ℤ) : ℝ)) =
      LambertDigits.Collision.ePhase (-θ * (target : ℝ)) *
        LambertDigits.Collision.omegaTest (-θ) n * LambertDigits.Collision.omegaTest θ (n + b) := by
  unfold omegaDifference LambertDigits.Collision.omegaTest
  rw [← LambertDigits.Collision.ePhase_add, ← LambertDigits.Collision.ePhase_add]
  congr 1
  simp only [Int.cast_sub, Int.cast_natCast]
  change θ * ((LambertDigits.Arithmetic.Model.omega (n + b) : ℝ) - (LambertDigits.Arithmetic.Model.omega n : ℝ) - target) = _
  ring

#print axioms proxy_height_difference_iff_quotient
#print axioms collisionSources_empty_of_not_dvd
#print axioms collisionSources_count_fourier
#print axioms binary_collision_sources_fourier
#print axioms quotient_phase_factorization

end LambertDigits.Binary.ProxyCollision
