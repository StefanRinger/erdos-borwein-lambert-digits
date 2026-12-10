import LambertDigits.NumberFields.Galois.ResonanceWindowCenteredPositions
import LambertDigits.Binary.FiniteSources
import LambertDigits.Foundations.Canonical.Binary.ProxyPhaseCharacteristic

/-! # Original fixed phases and centered source averages -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Galois.WindowJensen
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
open LambertDigits.Binary.FiniteEncoding PartiallyActiveWindowTransfer

def phase {q : ℕ} (hq : 0 < q) (Y : ℝ) (s : Fin (Q Y)) (a x H : ℕ) : Fin q :=
  ⟨(coverIndex a s.val + x + H) % q, Nat.mod_lt _ hq⟩

def phaseTest (q ψ : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n % q = ψ then f n else 0

theorem phaseTest_norm_le (q ψ : ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∀ n, ‖phaseTest q ψ f n‖ ≤ 1 := by
  intro n
  unfold phaseTest
  split_ifs <;> simp [hf n]

def classChar (Y : ℝ) (s : Fin (Q Y)) (a x H : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) * f (coverIndex a n + x + H)

theorem class_sum_eq_probe (Y : ℝ) (s : Fin (Q Y)) (f : ℕ → ℂ) :
    (∑ n ∈ classSample Y s, (sampleWeight Y s n : ℂ) * f n) =
      ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ) * f n := by
  apply sum_subset (filter_subset _ _)
  intro n hn hns
  change n ∉ classSample Y s at hns
  simp only [sampleWeight, if_neg hns, Complex.ofReal_zero, zero_mul]

theorem initial_phase_mean_eventually {q : ℕ} (hq : 0 < q) :
    ∀ᶠ Y : ℝ in atTop, ∀ ψ : Fin q, ∀ a : ℕ, 0 < a → a ≤ D Y → ∀ j : ℕ,
      (∑ s : Fin (Q Y), initialWeight Y s *
        (if (coverIndex a s.val + j) % q = ψ.val then 1 else 0)) = 1 / (q : ℝ) := by
  apply Filter.eventually_all.mpr
  intro ψ
  have hh := initialLabelMean_eventually_exact hq (fun n : ℕ => n % q)
    (by intro n; simp) (fun n => n = ψ.val)
  filter_upwards [hh] with Y hY
  intro a ha haD j
  have hs : (∑ n ∈ range q, if n % q = ψ.val then (1 : ℝ) else 0) = 1 := by
    calc
      _ = ∑ n ∈ range q, if n = ψ.val then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro n hn
        rw [Nat.mod_eq_of_lt (mem_range.mp hn)]
      _ = 1 := by simp [ψ.isLt]
  calc
    _ = initialLabelMean Y a j (fun n : ℕ => n % q) (fun n => n = ψ.val) := by
      unfold initialLabelMean
      apply sum_congr rfl
      intro s hs
      congr 1
      split_ifs <;> rfl
    _ = _ := hY a ha haD j
    _ = 1 / (q : ℝ) := by
      unfold residueAverage
      congr 1
      convert hs using 1
      apply sum_congr rfl
      intro n hn
      dsimp only
      split_ifs <;> rfl

theorem classChar_phase {q : ℕ} (hq : 0 < q) (Y : ℝ) (s : Fin (Q Y))
    (a x H : ℕ) (ha : 0 < a) (haQ : a ∣ Q Y) (hqQ : q ∣ Q Y / a)
    (f : ℕ → ℂ) (ψ : Fin q) :
    (if phase hq Y s a x H = ψ then classChar Y s a x H f else 0) =
      classChar Y s a x H (phaseTest q ψ.val f) := by
  have hp (n : ℕ) : (sampleWeight Y s n : ℂ) *
      phaseTest q ψ.val f (coverIndex a n + x + H) =
      if phase hq Y s a x H = ψ then
        (sampleWeight Y s n : ℂ) * f (coverIndex a n + x + H) else 0 := by
    by_cases hz : sampleWeight Y s n = 0
    · simp [hz]
    · have hn : n % Q Y = s.val := by
        by_contra hnot
        exact hz (by simp [sampleWeight, classSample, hnot])
      have hnmod : Nat.ModEq (Q Y) n s.val := by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt s.isLt] using hn
      have he := (ceiling_source_modEq ha haQ hnmod (x + H)).of_dvd hqQ
      change (coverIndex a n + (x + H)) % q = (coverIndex a s.val + (x + H)) % q at he
      have he' : (coverIndex a n + x + H) % q = (coverIndex a s.val + x + H) % q := by
        simpa only [Nat.add_assoc] using he
      simp only [phaseTest, he', phase, Fin.ext_iff, mul_ite, mul_zero]
  unfold classChar
  simp_rw [hp]
  split_ifs <;> simp

theorem phaseMean_eq {q : ℕ} (hq : 0 < q) (C : ℕ) (Y : ℝ) (H : ℕ)
    (a : {a // a ∈ words Y (1 / 2)}) (haQ : a.val ∣ Q Y) (hqQ : q ∣ Q Y / a.val)
    (f : ℕ → ℂ) (ψ : Fin q) :
    (∑ s : Fin (Q Y), (initialWeight Y s : ℂ) *
      ((∑ x : {x // x ∈ Ioc (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y - 2 * H)},
        if phase hq Y s a.val x.val H = ψ then classChar Y s a.val x.val H f else 0) /
        ((ell Y - 2 * H - LambertDigits.Additive.Model.TameParameters.x0 C Y : ℕ) : ℂ))) =
      centeredSourceMean C Y H (phaseTest q ψ.val f) a.val := by
  unfold centeredSourceMean
  simp_rw [← mul_div_assoc, ← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  simp_rw [classChar_phase hq Y _ a.val x.val H (dilations_pos a.property) haQ hqQ]
  exact class_mean_c_eq_assembly Y
    (fun n => phaseTest q ψ.val f (coverIndex a.val n + x.val + H))

def error {q : ℕ} (hq : 0 < q) (C : ℕ) (Y : ℝ) (H : ℕ)
    (f : ℕ → ℂ) (z : Fin q → ℂ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    ((∑ a : {a // a ∈ words Y (1 / 2)},
      ∑ x : {x // x ∈ Ioc (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y - 2 * H)},
        ‖classChar Y s a.val x.val H f - z (phase hq Y s a.val x.val H)‖) /
      ((M Y (1 / 2) : ℝ) * ((ell Y - 2 * H - LambertDigits.Additive.Model.TameParameters.x0 C Y : ℕ) : ℝ)))

theorem centeredSourceError_le {q : ℕ} (hq : 0 < q) (C : ℕ) (Y : ℝ) (H : ℕ)
    (hX : LambertDigits.Additive.Model.TameParameters.x0 C Y < ell Y - 2 * H)
    (hphase : ∀ ψ : Fin q, ∀ a : ℕ, 0 < a → a ≤ D Y → ∀ j : ℕ,
      (∑ s : Fin (Q Y), initialWeight Y s *
        (if (coverIndex a s.val + j) % q = ψ.val then 1 else 0)) = 1 / (q : ℝ))
    (haQ : ∀ a ∈ words Y (1 / 2), a ∣ Q Y)
    (hqQ : ∀ a ∈ words Y (1 / 2), q ∣ Q Y / a)
    (f : ℕ → ℂ) (z : Fin q → ℂ) (ψ : Fin q) :
    centeredSourceError C Y H (phaseTest q ψ.val f) (z ψ / (q : ℂ)) ≤ error hq C Y H f z := by
  let X := {x : ℕ // x ∈ (Ioc (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y - 2 * H) : Finset ℕ)}
  letI : Fintype X := inferInstanceAs
    (Fintype {x // x ∈ Ioc (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y - 2 * H)})
  let A := {a : ℕ // a ∈ words Y (1 / 2)}
  letI : Fintype A := inferInstanceAs (Fintype {a // a ∈ words Y (1 / 2)})
  have hXc : 0 < Fintype.card X := by
    simpa only [X, Fintype.card_coe, Nat.card_Ioc] using Nat.sub_pos_of_lt hX
  have hj := LambertDigits.Binary.ProxyPhaseCharacteristic.phase_jensen hq hXc
    (initialWeight Y) (initial_weight_nonneg Y) (initial_weight_sum Y)
    (fun (s : Fin (Q Y)) (a : A)
      (x : X) =>
        phase hq Y s a.val x.val H)
    (fun s a x => classChar Y s a.val x.val H f) z ψ
    (fun a x => by
      simpa only [phase, Fin.ext_iff, Nat.add_assoc] using
        hphase ψ a.val (dilations_pos a.property) (dilations_le a.property) (x.val + H))
  simp only [X, A, Fintype.card_coe, Nat.card_Ioc] at hj
  simp_rw [phaseMean_eq hq C Y H _ (haQ _ (Subtype.property _))
    (hqQ _ (Subtype.property _)) f ψ] at hj
  simpa only [centeredSourceError, error, M] using hj

theorem phase_scale_tendsto {q : ℕ} (hq : 0 < q) (C H : ℕ)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (z : Fin q → ℂ) (Ys : Set ℝ)
    (herror : Tendsto (fun Y => error hq C Y H f z) (atTop ⊓ 𝓟 Ys) (𝓝 0))
    (ψ : Fin q) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (phaseTest q ψ.val f)) (atTop ⊓ 𝓟 Ys)
      (𝓝 (z ψ / (q : ℂ))) := by
  apply centered_source_scale_tendsto C H _ (phaseTest_norm_le q ψ.val f hf) _ Ys
  apply squeeze_zero' (Eventually.of_forall fun Y => centeredSourceError_nonneg _ _ _ _ _)
    _ herror
  obtain ⟨Y₀, hY₀⟩ := dvd_q_threshold
  filter_upwards [(initial_phase_mean_eventually hq).filter_mono inf_le_left,
    (fixedPeriod_dvd_quotient_eventually q hq).filter_mono inf_le_left,
    (eventually_ge_atTop Y₀).filter_mono (inf_le_left : atTop ⊓ 𝓟 Ys ≤ atTop),
    (LambertDigits.Additive.Model.TameModel.poisson_window_width_eventually C (2 * H + 1)).filter_mono inf_le_left]
    with Y hphase hperiod hY hwide
  apply centeredSourceError_le hq C Y H (by omega) hphase _ _ f z ψ
  · intro a ha
    apply hY₀ Y hY a (dilations_pos ha)
    have h := dilations_le ha
    have hD := D_pos Y
    nlinarith
  · intro a ha
    exact hperiod a (dilations_pos ha) (dilations_le ha)

#print axioms initial_phase_mean_eventually
#print axioms centeredSourceError_le
#print axioms phase_scale_tendsto
end LambertDigits.NumberFields.Galois.WindowJensen
