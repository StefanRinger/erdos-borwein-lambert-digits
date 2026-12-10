import LambertDigits.Primes.Shifted.MixedFilterMeans

/-! # The common finite residue class for two divisor kernels -/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Divisors
open scoped Classical BigOperators Topology
namespace LambertDigits.Primes.Shifted
set_option backward.isDefEq.respectTransparency false

/-- The common period of both finite divisor kernels. -/
def mixedPeriod (d R : ℕ) : ℕ := d*(R+1).factorial

theorem mixedPeriod_pos {d : ℕ} (hd : 0<d) (R : ℕ) : 0<mixedPeriod d R :=
  Nat.mul_pos hd (Nat.factorial_pos _)

theorem mixedPeriod_dvd {d R T : ℕ} (hRT : R≤T) : mixedPeriod d R ∣ mixedPeriod d T :=
  Nat.mul_dvd_mul_left d (Nat.factorial_dvd_factorial (Nat.add_le_add_right hRT 1))

theorem dvd_mixedPeriod {d R a : ℕ} (ha : 0<a) (haR : a≤R+1) : a∣mixedPeriod d R :=
  (Nat.dvd_factorial ha haR).trans (dvd_mul_left _ d)

/-- A fixed low cutoff is literally constant on its common residue
class, for the same compatible pattern and observation shift. -/
theorem cutoffKernelFilter_on_mixed_class {β : ℝ} (hβ : IsPisot β)
    (c : ℕ → ℤ) (χ : ℤ → ℤ) {d : ℕ} (hd : 0<d)
    (hχp : Function.Periodic χ (d : ℤ)) (hχ : ∀ n, |(χ n : ℝ)|≤1)
    (r : PositiveResidues) (hr : CompatiblePositiveResidues r)
    {R T : ℕ} (hRT : R≤T) (j : ℤ)
    [NeZero (mixedPeriod d R)] [NeZero (mixedPeriod d T)]
    (z : ZMod (mixedPeriod d T))
    (hz : ZMod.castHom (mixedPeriod_dvd hRT) (ZMod (mixedPeriod d R)) z = r (mixedPeriod d R)) :
    cutoffKernelFilter (fun h=>traceKernel hβ (h+j)) c χ (R+1) z.val =
      patternTruncatedTraceFilter hβ c r χ d (R+1) j := by
  calc
    _ = periodicTraceFilter hβ (fun n=>χ n*periodicDivisorCutoff c (R+1) n)
        ((z.val : ℤ)-j) := cutoffKernelFilter_trace_eq hβ c χ (by norm_num) hχ _ _ _
    _ = periodicTraceFilter hβ (fun n=>χ n*periodicDivisorCutoff c (R+1) n)
        (((r (mixedPeriod d R)).val : ℤ)-j) := by
      simpa only [sub_eq_add_neg] using
        periodic_value_on_residueClass (mixedPeriod_dvd hRT) (r (mixedPeriod d R))
          (periodicTraceFilter hβ (fun n=>χ n*periodicDivisorCutoff c (R+1) n))
          (periodicTraceFilter_periodic hβ _ (twistedDivisorCutoff_periodic c χ hχp R))
          z hz (-j)
    _ = _ := (patternTruncatedTraceFilter_eq_periodic hβ c r hr χ hd hχp
      (R+1) (mixedPeriod d R) (dvd_mul_right d _) (fun a ha haR=>dvd_mixedPeriod ha haR) j).symm

/-- One component's conditional low-to-high cutoff error uses its
own original moment control and the same divisor-dominating pattern. -/
theorem mixed_class_component_error {β α : ℝ} (hβ : IsPisot β)
    (c : ℕ → ℤ) (χ : ℤ → ℤ) {d : ℕ} (hd : 0<d)
    (hχp : Function.Periodic χ (d : ℤ)) (hχ : ∀ n, |(χ n : ℝ)|≤1)
    (r : PositiveResidues) (hr : CompatiblePositiveResidues r)
    (D : ℤ → ℕ) (hD : ∀ h, 0<D h)
    (hdiv : ∀ h a, patternDivides r a h → a∣D h)
    (hα : 0<α) (hα1 : α≤1) (t : ℕ → ℝ)
    (ht : ∀ R N, (∑ n ∈ Icc 1 N, positiveDivisorTail c R n^α) ≤ t R*N)
    (j : ℤ) (hKD : Summable (fun h : ℤ=>|traceKernel hβ (h+j)|^α*(D h : ℝ)))
    (q : ℕ) {R T : ℕ} (hRT : R≤T)
    [NeZero (mixedPeriod d R)] [NeZero (mixedPeriod d T)] :
    let s := univ.filter (fun z : ZMod (mixedPeriod d T) =>
      ZMod.castHom (mixedPeriod_dvd hRT) (ZMod (mixedPeriod d R)) z = r (mixedPeriod d R))
    LambertDigits.Thin.finiteMean s (fun z=>
      |(q : ℝ)*patternTruncatedTraceFilter hβ c r χ d (R+1) j-
        (q : ℝ)*cutoffKernelFilter (fun h=>traceKernel hβ (h+j)) c χ (T+1) z.val|^α) ≤
      ((q : ℝ)^α*(∑' h : ℤ, |traceKernel hβ (h+j)|^α*(D h : ℝ)))*t (R+1) := by
  dsimp only
  let K : ℤ → ℝ := fun h=>traceKernel hβ (h+j)
  have hK : Summable (fun h=>|K h|^α) :=
    summable_kernel_of_summable_positive_weight K D hD α hKD
  have he (z : ZMod (mixedPeriod d T))
      (hz : z ∈ univ.filter (fun z : ZMod (mixedPeriod d T) =>
        ZMod.castHom (mixedPeriod_dvd hRT) (ZMod (mixedPeriod d R)) z = r (mixedPeriod d R))) :
      |(q : ℝ)*patternTruncatedTraceFilter hβ c r χ d (R+1) j-
        (q : ℝ)*cutoffKernelFilter K c χ (T+1) z.val|^α =
      |(q : ℝ)*(cutoffKernelFilter K c χ (T+1) z.val-cutoffKernelFilter K c χ (R+1) z.val)|^α := by
    rw [← cutoffKernelFilter_on_mixed_class hβ c χ hd hχp hχ r hr hRT j z
      (mem_filter.mp hz).2]
    rw [← mul_sub, abs_mul, abs_mul, abs_sub_comm]
  rw [LambertDigits.Thin.finiteMean_congr _ he]
  have hh := conditional_cutoffKernelFilter_error (mixedPeriod_dvd hRT) (r (mixedPeriod d R))
    (Nat.add_le_add_right hRT 1) c χ (by norm_num : (0 : ℝ)≤1) hχ K D hD
    (fun h=>gcd_val_dvd_of_pattern_divisors r hr h (D h) (hdiv h) (mixedPeriod d R))
    hα hα1 (moment_control_nonneg ht (R+1)) hK hKD
    (fun a ha haT=>dvd_mixedPeriod ha haT) (ht (R+1)) (q : ℝ)
  simpa only [K, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q), Real.one_rpow, mul_one] using hh

end LambertDigits.Primes.Shifted
#print axioms LambertDigits.Primes.Shifted.mixedPeriod_pos
#print axioms LambertDigits.Primes.Shifted.mixedPeriod_dvd
#print axioms LambertDigits.Primes.Shifted.dvd_mixedPeriod
#print axioms LambertDigits.Primes.Shifted.cutoffKernelFilter_on_mixed_class
#print axioms LambertDigits.Primes.Shifted.mixed_class_component_error
