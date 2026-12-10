import LambertDigits.Primes.Shifted.MixedPatternClass

/-! # The common trace relation for two actual pattern kernels

The upper divisor cutoff is removed at a fixed common modulus. Only
then does the lower cutoff tend to infinity. The original field
assumption concerns the sum, throughout.
-/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Divisors
open scoped Classical BigOperators Topology
namespace LambertDigits.Primes.Shifted
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Fibonacci subsums: one denominator makes the sum of two
literal pattern filters integral at every polynomially dominated
compatible residue pattern.
-/
theorem two_pattern_integrality_of_field {β α : ℝ} (hβ : IsPisot β)
    {c e : ℕ → ℤ} (hα : 0<α) (hα1 : α≤1)
    (hc : HasLargeDivisorMoment c α) (he : HasLargeDivisorMoment e α)
    (χ ψ : ℤ → ℤ) (d : ℕ) (hd : 0<d)
    (hχp : Function.Periodic χ (d : ℤ)) (hψp : Function.Periodic ψ (d : ℤ))
    (hχ : ∀ n, |(χ n : ℝ)|≤1) (hψ : ∀ n, |(ψ n : ℝ)|≤1)
    (hx : betaSeries β (fun n : ℕ=>χ (n : ℤ)*fullDivisorSum c n+ψ (n : ℤ)*fullDivisorSum e n) ∈
      IntermediateField.adjoin ℚ ({β} : Set ℝ)) :
    ∃ q : ℕ, 0<q ∧
      ∀ (r : PositiveResidues), CompatiblePositiveResidues r →
      ∀ (D : ℤ → ℕ), (∀ h, 0<D h) →
        (∀ h a, patternDivides r a h → a∣D h) →
      ∀ (A : ℝ), 0≤A → ∀ k : ℕ,
        (∀ h : ℤ, (D h : ℝ)≤A*(1+(h.natAbs : ℝ))^k) →
      ∀ j : ℤ, ∃ z : ℤ,
        (q : ℝ)*(patternTraceFilter hβ c r D χ d j+
          patternTraceFilter hβ e r D ψ d j)=z := by
  obtain ⟨t,ht,htail⟩ := hc
  obtain ⟨u,hu,utail⟩ := he
  have hc' : HasLargeDivisorMoment c α := ⟨t,ht,htail⟩
  have he' : HasLargeDivisorMoment e α := ⟨u,hu,utail⟩
  obtain ⟨q,hq,C,hC,hmeans⟩ := two_twisted_field_filter_means hβ hα hα1 hc' he'
    t u htail utail χ ψ d hd hχp hψp hχ hψ hx
  refine ⟨q,hq,?_⟩
  intro r hr D hD hdiv A hA k hgrowth j
  let K : ℤ → ℝ := fun h=>traceKernel hβ (h+j)
  have hKD : Summable (fun h=>|K h|^α*(D h : ℝ)) :=
    traceKernel_pattern_weight_summable hβ hα D hA k hgrowth j
  let B : ℝ := (q : ℝ)^α*(∑' h : ℤ, |K h|^α*(D h : ℝ))
  have hflim : Tendsto (fun R : ℕ => (q : ℝ)*
      (patternTruncatedTraceFilter hβ c r χ d (R+1) j+
        patternTruncatedTraceFilter hβ e r ψ d (R+1) j)) atTop
      (𝓝 ((q : ℝ)*(patternTraceFilter hβ c r D χ d j+
        patternTraceFilter hβ e r D ψ d j))) := by
    have hlc := patternTruncatedTraceFilter_tendsto hβ hα hα1 c r D hD hdiv
      χ (by norm_num : (0 : ℝ)≤1) hχ d j
      (moment_control_nonneg htail 0) (htail 0) hKD
    have hle := patternTruncatedTraceFilter_tendsto hβ hα hα1 e r D hD hdiv
      ψ (by norm_num : (0 : ℝ)≤1) hψ d j
      (moment_control_nonneg utail 0) (utail 0) hKD
    exact ((hlc.add hle).comp (tendsto_add_atTop_nat 1)).const_mul (q : ℝ)
  apply integer_of_two_cutoff_limits (B := B)
    (t := fun R=>t (R+1)+u (R+1))
    (by
      have hh := (ht.comp (tendsto_add_atTop_nat 1)).add (hu.comp (tendsto_add_atTop_nat 1))
      simpa only [add_zero, Function.comp_def] using hh) hflim
    (fun R=>(mixedPeriod d R : ℝ)*C)
  intro R
  filter_upwards [eventually_ge_atTop R] with T hRT
  letI : NeZero (mixedPeriod d R) := ⟨(mixedPeriod_pos hd R).ne'⟩
  letI : NeZero (mixedPeriod d T) := ⟨(mixedPeriod_pos hd T).ne'⟩
  let hMQ : mixedPeriod d R ∣ mixedPeriod d T := mixedPeriod_dvd hRT
  let s : Finset (ZMod (mixedPeriod d T)) :=
    univ.filter (fun z=>ZMod.castHom hMQ (ZMod (mixedPeriod d R)) z=r (mixedPeriod d R))
  let Fc : ZMod (mixedPeriod d T) → ℝ := fun z=>(q : ℝ)*cutoffKernelFilter K c χ (T+1) z.val
  let Fe : ZMod (mixedPeriod d T) → ℝ := fun z=>(q : ℝ)*cutoffKernelFilter K e ψ (T+1) z.val
  let π : ℤ → ℤ := fun n=>χ n*periodicDivisorCutoff c (T+1) n+
    ψ n*periodicDivisorCutoff e (T+1) n
  have hπ : Function.Periodic π (mixedPeriod d T : ℤ) :=
    (twistedDivisorCutoff_periodic c χ hχp T).add
      (twistedDivisorCutoff_periodic e ψ hψp T)
  have hs : s.Nonempty := residueClass_nonempty hMQ (r (mixedPeriod d R))
  have hsum (z : ZMod (mixedPeriod d T)) :
      Fc z+Fe z = (q : ℝ)*periodicTraceFilter hβ π ((z.val : ℤ)-j) := by
    dsimp only [Fc, Fe, K, π]
    rw [cutoffKernelFilter_trace_eq hβ c χ (by norm_num) hχ,
      cutoffKernelFilter_trace_eq hβ e ψ (by norm_num) hψ,
      periodicTraceFilter_add_periodic hβ _ _ (mixedPeriod_pos hd T)
        (twistedDivisorCutoff_periodic c χ hχp T)
        (twistedDivisorCutoff_periodic e ψ hψp T)]
    ring
  have hglobal : LambertDigits.Thin.finiteMean univ (fun z : ZMod (mixedPeriod d T) =>
      ‖((Fc z+Fe z : ℝ) : UnitAddCircle)‖) ≤ C*(t (T+1)+u (T+1)) := by
    simp_rw [hsum]
    rw [periodicTraceFilter_norm_shift_mean hβ π hπ]
    exact hmeans T
  have hclass : LambertDigits.Thin.finiteMean s (fun z=>‖((Fc z+Fe z : ℝ) : UnitAddCircle)‖) ≤
      (mixedPeriod d R : ℝ)*(C*(t (T+1)+u (T+1))) :=
    (residueClass_mean_le_index_mul hMQ (r (mixedPeriod d R))
      (fun z=>‖((Fc z+Fe z : ℝ) : UnitAddCircle)‖) (fun z=>norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hglobal (Nat.cast_nonneg _))
  have herrc := mixed_class_component_error hβ c χ hd hχp hχ r hr D hD hdiv
    hα hα1 t htail j hKD q hRT
  have herre := mixed_class_component_error hβ e ψ hd hψp hψ r hr D hD hdiv
    hα hα1 u utail j hKD q hRT
  have herr : LambertDigits.Thin.finiteMean s (fun z=>
      |(q : ℝ)*(patternTruncatedTraceFilter hβ c r χ d (R+1) j+
        patternTruncatedTraceFilter hβ e r ψ d (R+1) j)-(Fc z+Fe z)|^α) ≤
      B*(t (R+1)+u (R+1)) := by
    calc
      _ ≤ LambertDigits.Thin.finiteMean s (fun z=>
          |(q : ℝ)*patternTruncatedTraceFilter hβ c r χ d (R+1) j-Fc z|^α+
          |(q : ℝ)*patternTruncatedTraceFilter hβ e r ψ d (R+1) j-Fe z|^α) := by
        apply LambertDigits.Thin.finiteMean_mono
        intro z hz
        have heq : (q : ℝ)*(patternTruncatedTraceFilter hβ c r χ d (R+1) j+
            patternTruncatedTraceFilter hβ e r ψ d (R+1) j)-(Fc z+Fe z) =
            ((q : ℝ)*patternTruncatedTraceFilter hβ c r χ d (R+1) j-Fc z)+
              ((q : ℝ)*patternTruncatedTraceFilter hβ e r ψ d (R+1) j-Fe z) := by ring
        rw [heq]
        exact abs_add_rpow_le hα.le hα1 _ _
      _ = _ := LambertDigits.Thin.finiteMean_add _ _ _
      _ ≤ B*t (R+1)+B*u (R+1) := add_le_add herrc herre
      _ = _ := by ring
  calc
    _ ≤ LambertDigits.Thin.finiteMean s (fun z=>‖((Fc z+Fe z : ℝ) : UnitAddCircle)‖)+
        LambertDigits.Thin.finiteMean s (fun z=>
          |(q : ℝ)*(patternTruncatedTraceFilter hβ c r χ d (R+1) j+
            patternTruncatedTraceFilter hβ e r ψ d (R+1) j)-(Fc z+Fe z)|^α) :=
      circle_norm_le_mean_add_error s hs _ (fun z=>Fc z+Fe z) hα hα1
    _ ≤ (mixedPeriod d R : ℝ)*(C*(t (T+1)+u (T+1)))+
        B*(t (R+1)+u (R+1)) := add_le_add hclass herr
    _ = _ := by ring

end LambertDigits.Primes.Shifted
#print axioms LambertDigits.Primes.Shifted.two_pattern_integrality_of_field
