import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.log_space_fundamental_domain
import Proofs.real_place_product_def
import Proofs.archimedean_weight_integral
import Proofs.place_weight_mellin_transform
import Proofs.log_space_weight_map

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical


private lemma sum_real_places_half_weight (A : Finset {v : InfinitePlace K // v.IsReal})
    (x : InfinitePlace K → ℂ) :
    ∑ v : InfinitePlace K, (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A
      then (1 / 2 : ℂ) else 0) * x v = ∑ w ∈ A, x w.1 / 2 := by
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hf : Finset.univ.filter (fun v : InfinitePlace K ↦
      ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A) =
      A.map (Function.Embedding.subtype _) := by
    ext v
    simp
  rw [hf, Finset.sum_map]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Function.Embedding.coe_subtype]
  ring

private lemma exp_tau_power_identity (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (τ : ℝ) (y : logSpace K) :
    ((Real.exp τ : ℝ) : ℂ) * (((Real.exp τ : ℝ) : ℂ) ^ (shifted_exponent_real_places K A s - 1) *
      (real_place_exp_product A y * real_place_product_times_gaussian A a (fun v ↦ Real.exp τ * log_space_weight_exp y v))) =
      gaussian_exponential_form A s a (fun v ↦ τ + log_space_weight y v) := by
  have kernel_nonzero_2 : ((Real.exp τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos τ).ne'
  rw [cpow_def_of_ne_zero kernel_nonzero_2, ← Complex.ofReal_log (Real.exp_pos τ).le, Real.log_exp]
  have hsum : ∑ v : InfinitePlace K, ((v.mult : ℂ) * s / 2 +
      (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)) *
      ((τ + log_space_weight y v : ℝ) : ℂ) =
      shifted_exponent_real_places K A s * τ + ∑ w ∈ A, ((log_space_weight y w.1 : ℝ) : ℂ) / 2 := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, sum_real_places_half_weight]
    simp_rw [Complex.ofReal_add, add_div]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * ((τ : ℂ) + (log_space_weight y v : ℂ)) =
        (Module.finrank ℚ K : ℂ) * s / 2 * τ := by
      have hm : ∑ v : InfinitePlace K, ((v.mult : ℝ) * log_space_weight y v : ℝ) = 0 :=
        weighted_sum_of_coefficients_zero y
      have hm' : ∑ v : InfinitePlace K, (v.mult : ℂ) * (log_space_weight y v : ℂ) = 0 := by
        exact_mod_cast congrArg (fun r : ℝ ↦ (r : ℂ)) hm
      have hn : ∑ v : InfinitePlace K, (v.mult : ℂ) = (Module.finrank ℚ K : ℂ) := by
        rw [← InfinitePlace.sum_mult_eq]
        push_cast
        rfl
      calc ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * ((τ : ℂ) + (log_space_weight y v : ℂ))
          = (s / 2 * τ) * ∑ v : InfinitePlace K, (v.mult : ℂ) +
            s / 2 * ∑ v : InfinitePlace K, (v.mult : ℂ) * (log_space_weight y v : ℂ) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            ring
        _ = _ := by rw [hn, hm']; ring
    rw [h1, Finset.sum_const, nsmul_eq_mul]
    unfold shifted_exponent_real_places
    ring
  unfold gaussian_exponential_form real_place_exp_product real_place_product_times_gaussian
  rw [hsum]
  push_cast
  simp_rw [← Complex.ofReal_exp]
  rw [← Complex.exp_sum, Complex.exp_add (shifted_exponent_real_places K A s * τ), Complex.ofReal_exp]
  have hu : ∀ x, cexp (τ : ℂ) * ((log_space_weight_exp y x : ℝ) : ℂ) = cexp ((τ : ℂ) + (log_space_weight y x : ℂ)) := by
    intro x
    rw [log_space_weight_exp, Complex.ofReal_exp, Complex.exp_add]
  simp_rw [hu]
  have he : cexp ((τ : ℂ) * (shifted_exponent_real_places K A s - 1)) = cexp (shifted_exponent_real_places K A s * τ) / cexp (τ : ℂ) := by
    rw [← Complex.exp_sub]
    ring_nf
  rw [he]
  field_simp

private noncomputable def to_nnreal_exp (τ : ℝ) : NNReal := Real.toNNReal (Real.exp τ)

private lemma exponential_function_measurable : Measurable to_nnreal_exp :=
  Real.measurable_exp.real_toNNReal

private lemma exp_map_with_density_eq_restrict :
    (volume.withDensity (fun τ ↦ (to_nnreal_exp τ : ENNReal))).map Real.exp =
      (volume : Measure ℝ).restrict (Set.Ioi 0) := by
  ext S hS
  rw [Measure.map_apply Real.measurable_exp hS, withDensity_apply _ (Real.measurable_exp hS),
    Measure.restrict_apply hS]
  have h_zero_locus_prop : S ∩ Set.Ioi 0 = Real.exp '' (Real.exp ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨hx, hx0⟩
      exact ⟨Real.log x, by simpa [Real.exp_log (Set.mem_Ioi.mp hx0)] using hx,
        Real.exp_log (Set.mem_Ioi.mp hx0)⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨hτ, Real.exp_pos τ⟩
  rw [h_zero_locus_prop, ← setLIntegral_one, lintegral_image_eq_lintegral_abs_deriv_mul
    (Real.measurable_exp hS) (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn]
  congr 1
  funext x
  simp [to_nnreal_exp, abs_of_pos (Real.exp_pos x), ENNReal.ofReal]

private lemma real_exp_is_measurable_embedding : MeasurableEmbedding Real.exp :=
  MeasurableEmbedding.of_measurable_inverse Real.measurable_exp
    (by rw [Real.range_exp]; exact measurableSet_Ioi) Real.measurable_log
    (fun x ↦ Real.log_exp x)

private lemma prod_measure_exp_change_of_vars :
    ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod (volume : Measure (logSpace K)) =
      (((volume : Measure ℝ).prod (volume : Measure (logSpace K))).withDensity
        (fun p ↦ (to_nnreal_exp p.1 : ENNReal))).map (Prod.map Real.exp id) := by
  rw [← exp_map_with_density_eq_restrict, ← prod_withDensity_left (exponential_function_measurable.coe_nnreal_ennreal : Measurable
    (fun τ ↦ (to_nnreal_exp τ : ENNReal))), ← Measure.map_prod_map _ _ Real.measurable_exp measurable_id,
    Measure.map_id]

theorem integral_evaluation_formula (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    Integrable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ (shifted_exponent_real_places K A s - 1) *
        (real_place_exp_product A p.2 * real_place_product_times_gaussian A a (fun v ↦ p.1 * log_space_weight_exp p.2 v)))
      ((volume.restrict (Set.Ioi 0)).prod volume) ∧
    ∫ p : ℝ × logSpace K, (p.1 : ℂ) ^ (shifted_exponent_real_places K A s - 1) *
        (real_place_exp_product A p.2 * real_place_product_times_gaussian A a (fun v ↦ p.1 * log_space_weight_exp p.2 v))
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * partial_gamma_factor A s * real_place_product A a *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  obtain ⟨hint, complex_sign_to_zmod2⟩ := integrability_and_integral_evaluation A s hs a ha
  have hmeas : Measurable (fun p : ℝ × logSpace K ↦ to_nnreal_exp p.1) :=
    exponential_function_measurable.comp measurable_fst
  have hΦ : MeasurableEmbedding (Prod.map Real.exp (id : logSpace K → logSpace K)) :=
    real_exp_is_measurable_embedding.prodMap MeasurableEmbedding.id
  have key : ∀ p : ℝ × logSpace K, to_nnreal_exp p.1 • (((Real.exp p.1 : ℝ) : ℂ) ^
      (shifted_exponent_real_places K A s - 1) * (real_place_exp_product A p.2 * real_place_product_times_gaussian A a
        (fun v ↦ Real.exp p.1 * log_space_weight_exp p.2 v))) =
      gaussian_exponential_form A s a (fun v ↦ p.1 + log_space_weight p.2 v) := by
    intro p
    rw [NNReal.smul_def, Complex.real_smul, to_nnreal_exp, Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact exp_tau_power_identity A s a p.1 p.2
  rw [prod_measure_exp_change_of_vars]
  constructor
  · rw [hΦ.integrable_map_iff, integrable_withDensity_iff_integrable_smul hmeas]
    refine ((integrability_equiv_minkowski _).mpr hint).congr ?_
    exact Filter.Eventually.of_forall fun p ↦ (key p).symm
  · rw [hΦ.integral_map, integral_withDensity_eq_integral_smul hmeas]
    have hc : ∫ p : ℝ × logSpace K, to_nnreal_exp p.1 • (fun q : ℝ × logSpace K ↦ (q.1 : ℂ) ^
        (shifted_exponent_real_places K A s - 1) * (real_place_exp_product A q.2 * real_place_product_times_gaussian A a
          (fun v ↦ q.1 * log_space_weight_exp q.2 v))) (Prod.map Real.exp id p)
          ∂((volume : Measure ℝ).prod (volume : Measure (logSpace K))) =
        ∫ p : ℝ × logSpace K, gaussian_exponential_form A s a (fun v ↦ p.1 + log_space_weight p.2 v) :=
      integral_congr_ae (Filter.Eventually.of_forall fun p ↦ key p)
    rw [hc, integral_change_of_variables_minkowski, complex_sign_to_zmod2]
    push_cast
    rw [inv_pow]
    field_simp

end mellin_transform_zeta

end invariant_function_structure
