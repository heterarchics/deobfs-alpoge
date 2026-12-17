module
public import Proofs.valuation_weight_link
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_height_one_bounds
open NumberField IsDedekindDomain Module FractionalIdeal
open scoped nonZeroDivisors

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

def lift_height_one_above (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) : HeightOneSpectrum (𝓞 L') where
  asIdeal := q.1
  isPrime := q.2.1
  ne_bot := by
    haveI := q.2.2
    exact Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot q.1

def restrict_height_one_below (w' : HeightOneSpectrum (𝓞 L')) : HeightOneSpectrum (𝓞 L) where
  asIdeal := w'.asIdeal.under (𝓞 L)
  isPrime := inferInstance
  ne_bot := fun h => w'.ne_bot (Ideal.eq_bot_of_under_eq_bot h)

theorem restrict_lift_height_one (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) :
    restrict_height_one_below (lift_height_one_above w q) = w := by
  haveI := q.2.2
  exact HeightOneSpectrum.ext (Ideal.LiesOver.over (P := q.1) (p := w.asIdeal)).symm

theorem valuation_lift_ramification (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) (c : L) :
    valuation_log_gaussian_theta_transformations (lift_height_one_above w q) (algebraMap L L' c) = (q.1.ramificationIdx (𝓞 L) : ℤ) * valuation_log_gaussian_theta_transformations w c := by
  haveI := q.2.2
  haveI := q.2.1
  haveI : Module.IsTorsionFree (𝓞 L) (𝓞 L') := isTorsionFree_iff_algebraMap_injective.2
    ((RingHom.injective_iff_ker_eq_bot _).2 (RingOfIntegers.ker_algebraMap_eq_bot L L'))
  haveI : (lift_height_one_above w q).asIdeal.LiesOver w.asIdeal := q.2.2
  have h := HeightOneSpectrum.valuation_liesOver L' w (lift_height_one_above w q) c
  unfold valuation_log_gaussian_theta_transformations
  rw [← h, WithZero.log_pow, nsmul_eq_mul, show (lift_height_one_above w q).asIdeal = q.1 from rfl,
    Ideal.ramificationIdx'_eq_ramificationIdx w.asIdeal q.1 w.ne_bot]
  ring

theorem lifted_height_one_compatible_valuations (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) :
    compatible_valuations w (lift_height_one_above w q) := by
  haveI := q.2.1
  haveI : Module.Finite (𝓞 L) (𝓞 L') := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 L')
  have he : 0 < (q.1.ramificationIdx (𝓞 L) : ℤ) := by exact_mod_cast Ideal.ramificationIdx_pos q.1 (𝓞 L)
  intro c
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [valuation_lt_one_iff_weight_pos _ ((_root_.map_ne_zero _).2 hc), valuation_lt_one_iff_weight_pos _ hc, valuation_lift_ramification]
  constructor
  · intro h
    by_contra h'
    push_neg at h'
    nlinarith
  · intro h
    positivity

theorem abs_norm_lift_inertia (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) :
    (Ideal.absNorm (lift_height_one_above w q).asIdeal : ℝ) = (Ideal.absNorm w.asIdeal : ℝ) ^ q.1.inertiaDeg (𝓞 L) := by
  haveI := q.2.1
  haveI := q.2.2
  haveI : Module.Finite (𝓞 L) (𝓞 L') := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 L')
  have h := Ideal.absNorm_pow_inertiaDeg (p := w.asIdeal) (q := q.1)
  change (Ideal.absNorm q.1 : ℝ) = _
  rw [← h]
  push_cast
  rfl

theorem log_abs_norm_fractional_ideal {I : FractionalIdeal (𝓞 L')⁰ L'} (hI : I ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 L')))
    (hT : ∀ v, count L' v I ≠ 0 → v ∈ T) :
    Real.log (absNorm I : ℝ) = ∑ v ∈ T, (count L' v I : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
  have hfac := finprod_heightOneSpectrum_factorization' (K := L') hI
  have hsub : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 L') =>
      (v.asIdeal : FractionalIdeal (𝓞 L')⁰ L') ^ count L' v I) ⊆ T := by
    intro v boolean_component_weight
    by_contra h_intro_68
    exact boolean_component_weight (by dsimp only; rw [show count L' v I = 0 from by_contra fun h => h_intro_68 (hT v h), zpow_zero])
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at hfac
  conv_lhs => rw [← hfac]
  rw [map_prod, Rat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow]
  · intro v _
    rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast]
    exact zpow_ne_zero _ (Nat.cast_ne_zero.2 fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))

theorem ideal_norm_height_one_decomposition_instance : ideal_norm_height_one_decomposition := by
  intro L L' _ _ _ _ _ I hI0
  classical
  haveI : Module.Finite (𝓞 L) (𝓞 L') := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 L')
  haveI : Module.IsTorsionFree (𝓞 L) (𝓞 L') := isTorsionFree_iff_algebraMap_injective.2
    ((RingHom.injective_iff_ker_eq_bot _).2 (RingOfIntegers.ker_algebraMap_eq_bot L L'))
  haveI : ∀ w : HeightOneSpectrum (𝓞 L), Fintype (w.asIdeal.primesOver (𝓞 L')) := fun w => Fintype.ofFinite _
  let ratio : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.primesOver (𝓞 L') → ℝ := fun w q =>
    (count L' (lift_height_one_above w q) I : ℝ) / (q.1.ramificationIdx (𝓞 L) : ℝ)
  choose if_then_pick generic_point_eq using fun w : HeightOneSpectrum (𝓞 L) =>
    Finset.exists_max_image Finset.univ (ratio w) Finset.univ_nonempty
  set T := (Filter.eventually_cofinite.1 (finite_factors (K := L') I)).toFinset with ht_def
  have hT : ∀ v, count L' v I ≠ 0 → v ∈ T := fun v h => by simpa [T] using h
  set U := T.image (restrict_height_one_below (L := L))
  have nonvanishing_log_representation : ∀ w q, local_weight_for_ideal w (lift_height_one_above w q) I = ratio w q * Real.log (Ideal.absNorm w.asIdeal) := by
    intro w q
    have he : (0 : ℝ) < q.1.ramificationIdx (𝓞 L) := by
      haveI := q.2.1
      exact_mod_cast Ideal.ramificationIdx_pos q.1 (𝓞 L)
    have hP : (0 : ℝ) < valuation_log_gaussian_theta_transformations w (Ideal.absNorm w.asIdeal : L) := by exact_mod_cast abs_norm_weight_positive w
    unfold local_weight_for_ideal
    rw [valuation_lift_ramification]
    push_cast
    simp only [ratio]
    field_simp
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ w, w ∉ U → local_weight_for_ideal w (lift_height_one_above w (if_then_pick w)) I = 0 := by
    intro w hw
    rw [nonvanishing_log_representation]
    have h0 : count L' (lift_height_one_above w (if_then_pick w)) I = 0 := by
      by_contra h
      exact hw (Finset.mem_image.2 ⟨_, hT _ h, restrict_lift_height_one w _⟩)
    simp [ratio, h0]
  have hsupp : Function.support (fun w => local_weight_for_ideal w (lift_height_one_above w (if_then_pick w)) I) ⊆ U := fun w hw => by
    by_contra h
    exact hw (house_zero_eq_zero_house_function_and_theta_polynomials w h)
  refine ⟨fun w => lift_height_one_above w (if_then_pick w), fun w => lifted_height_one_compatible_valuations w _, U.finite_toSet.subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, log_abs_norm_fractional_ideal hI0 T hT,
    ← Finset.sum_fiberwise_of_maps_to (g := restrict_height_one_below (L := L)) (t := U) (fun v boolean_component_weight => Finset.mem_image_of_mem _ boolean_component_weight)]
  have hd : finrank ℚ L' = finrank ℚ L * finrank L L' := (Module.finrank_mul_finrank ℚ L L').symm
  have h_sum_in_span : finrank (𝓞 L) (𝓞 L') = finrank L L' := (IsFractionRing.finrank_eq (𝓞 L) L (𝓞 L') L').symm
  have finrank_pos_6 : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  have h_pow_pos_5 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have hinner : ∑ v ∈ T with restrict_height_one_below v = w, (count L' v I : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      ∑ q : w.asIdeal.primesOver (𝓞 L'),
        (count L' (lift_height_one_above w q) I : ℝ) * Real.log (Ideal.absNorm (lift_height_one_above w q).asIdeal) := by
    refine Finset.sum_bij_ne_zero (fun v boolean_component_weight _ => ⟨v.asIdeal, v.isPrime, ⟨by
        rw [← (Finset.mem_filter.1 boolean_component_weight).2]
        rfl⟩⟩) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ _ => rfl)
    · intro a _ _ b _ _ h
      exact HeightOneSpectrum.ext (congrArg Subtype.val h)
    · intro q _ hq
      refine ⟨lift_height_one_above w q, Finset.mem_filter.2 ⟨hT _ fun h0 => hq (by rw [h0]; simp),
        restrict_lift_height_one w q⟩, hq, rfl⟩
  have log_bound_2 : 0 ≤ Real.log (Ideal.absNorm w.asIdeal : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)))
  have hbound : ∑ q : w.asIdeal.primesOver (𝓞 L'),
      (count L' (lift_height_one_above w q) I : ℝ) * Real.log (Ideal.absNorm (lift_height_one_above w q).asIdeal) ≤
        (finrank L L' : ℝ) * (ratio w (if_then_pick w) * Real.log (Ideal.absNorm w.asIdeal)) := by
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := 𝓞 L) (S := 𝓞 L') w.asIdeal
    rw [h_sum_in_span] at hsum
    calc _ = ∑ q : w.asIdeal.primesOver (𝓞 L'), ((q.1.ramificationIdx (𝓞 L) * q.1.inertiaDeg (𝓞 L) : ℕ) : ℝ) *
          (ratio w q * Real.log (Ideal.absNorm w.asIdeal)) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have he : (0 : ℝ) < q.1.ramificationIdx (𝓞 L) := by
            haveI := q.2.1
            exact_mod_cast Ideal.ramificationIdx_pos q.1 (𝓞 L)
          rw [abs_norm_lift_inertia, Real.log_pow]
          simp only [ratio]
          push_cast
          field_simp
      _ ≤ ∑ q : w.asIdeal.primesOver (𝓞 L'), ((q.1.ramificationIdx (𝓞 L) * q.1.inertiaDeg (𝓞 L) : ℕ) : ℝ) *
          (ratio w (if_then_pick w) * Real.log (Ideal.absNorm w.asIdeal)) :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((generic_point_eq w).2 q (Finset.mem_univ _)) log_bound_2) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, hsum]
  rw [hinner, nonvanishing_log_representation, hd, Nat.cast_mul]
  rw [show (finrank ℚ L : ℝ) / (finrank ℚ L * finrank L L') = 1 / finrank L L' by field_simp,
    div_mul_eq_mul_div, one_mul, div_le_iff₀ finrank_pos_6]
  linarith

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_height_one_bounds
