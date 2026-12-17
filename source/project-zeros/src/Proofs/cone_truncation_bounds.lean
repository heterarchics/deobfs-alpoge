module
public import Proofs.witt_vector_modular_forms
public import Proofs.abel_summation_truncation
public import Proofs.gauge_function_additivity
public import Proofs.adelic_cone_integral
public import Proofs.entropy_indicator_bilinear
public import Proofs.one_point_bound
public import Proofs.transvection_distance_evaluation
public import Proofs.inner_product_identities

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {ξ : encoding_function_type W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem construction_witt_vector_modular_form_construction : uniform_random_variable (fun ω α => lift_to_zmod_power (p := p) (m := m) ι r α ω) := by
  have h := measurable_split_coordinates (p := p) (m := m) (ι := ι) (1 : transfer_structure_congruence p m) (r + 1)
  simpa [lift_to_zmod_power, probabilistic_independence_bounds.no_bad_pair_up_to_r] using h

private theorem cone_scaled_eq_matrix_transform (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • additive_combinatorics_sieve.Cone.truncate_at_j n (combined_subspace U)) =
      scalar_multiple_of_set_sequence (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [scalar_multiple_of_set_sequence, additive_combinatorics_sieve.Cone.truncate_at_j, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

private theorem matrix_transform_is_admissible (k : Fin (r + 1) → ℕ) (n : ℕ) :
    antitone_finitely_supported n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

private theorem cone_scaled_sum_property (n : ℕ) (U : Set ℝ) :
    nonincreasing_in_index p (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j n (combined_subspace U)) := by
  intro i j μ _
  simp only [Pi.smul_apply, Fin.coe_castSucc, Fin.val_succ]
  exact nsmul_le_nsmul_left zero_le (Nat.le_succ _)

theorem main_iterative_bound (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) (hc : antitone_finitely_supported (m + 1) c)
    {η : linear_recurrence_and_polynomial_bounds p W.M} (hη : mf_interpolation_conditions S ι hφ (X := X) (U := U) ξ c η) (hfc : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence c U)) :
    η.sup_value ≤ weighted_cone_sum_cone_evaluation_bounds_3 p (m + 1) (scalar_multiple_of_set_sequence c U) ∧
    (∀ x : ℝ≥0, x ≤ 1 → x * cone_pairing_sum p (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) (scalar_multiple_of_set_sequence c U) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (x • cone_reversed_coefficients S (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power (m := m) ι r α ω)) η) ∧
    (∀ y, antitone_finitely_supported (m + 1) y → modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence y U) → approximate_nondecreasing p (combined_subspace U) (scalar_multiple_of_set_sequence y U) →
      cone_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (cone_reversed_coefficients S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω)) η) ∧
    ∀ y, antitone_finitely_supported (m + 1) y → modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence y U) → ∀ v : option_int_type,
      inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (cone_family_by_option_int S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) v)) η = cone_pairing_sum_reversed p (m + 1) (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) := by
  classical
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (fun ω α => lift_to_zmod_power (p := p) (m := m) ι r α ω) := construction_witt_vector_modular_form_construction ι
  have h_chi_mul : MeasurableSet U := hU.measurableSet
  have ha : all_satisfy_predicate (m + 1) (scalar_multiple_of_set_sequence c U) := binomial_matrix_interpolation_properties.single_term_is_good hc h_chi_mul hUI
  have satisfy_predicate_succ : all_satisfy_predicate (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U)) := by
    rw [cone_scaled_eq_matrix_transform (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U]
    exact binomial_matrix_interpolation_properties.single_term_is_good (matrix_transform_is_admissible _ _) h_chi_mul hUI
  have hdn : inner_product_form (mapped_polynomial_element hφ (X := X) r).eval_composed_with_w_nonzero (witt_vector_mf_construction (U := U) (m := m) S ι c) =
      cone_pairing_sum p (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U)) (scalar_multiple_of_set_sequence c U) := by
    rw [(cone_base_point_characterization S ι hφ hU hUI ok hX).1, witt_vector_mf_construction, ← cone_eval_integer_shift_trivial S satisfy_predicate_succ (cone_scaled_sum_property (m + 1) U) one_point_weighted_sum_probabilistic_independence_bounds 1]
    exact cross_eval_same_residue S satisfy_predicate_succ ha one_point_weighted_sum_probabilistic_independence_bounds (some 1)
  have bound_monotone_exponent := entropy_bilinear_form_bounds.boundary_integral_identity S ι hφ hU hUI ok hX hc hfc
  have total_coeff_degree := entropy_bilinear_form_bounds.entropy_difference_identity (r := r) h_chi_mul hUI hc
  refine ⟨?_, ?_, entropy_bilinear_form_bounds.one_point_infinity_bound S ι hφ hU hUI ok hξ hX hc hη hfc, ?_⟩
  · have := hη.dg
    linarith
  · intro x hx
    have hcon : martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (cone_reversed_coefficients S (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U))
        (fun ω α => lift_to_zmod_power (m := m) ι r α ω)) η = cone_pairing_sum p (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) (scalar_multiple_of_set_sequence c U) := by
      rw [← (cone_base_point_characterization S ι hφ hU hUI ok hX).2, hη.eval_bound_eq, bound_monotone_exponent, neg_neg]
    have h1 := martingale_type_via_monotone_linear_growth.sup_norm_continuous η OnePoint.infty 0 (cone_reversed_coefficients S (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U))
      (fun ω α => lift_to_zmod_power (m := m) ι r α ω)) (x : ℝ) ⟨x.2, by exact_mod_cast hx⟩
    dsimp only at h1
    rw [martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities.geodesic_from_zero _ hx, hcon] at h1
    simpa using h1
  · intro y hy hfy v
    haveI : Infinite (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := Infinite.of_injective _ OnePoint.coe_injective
    have key : ∀ t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p, t ≠ 0 → t ≠ 1 → t ≠ ((v.getD 0 : ℤ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) →
        inner_product_form (cone_family_by_option_int S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) v) (η.support_pair (t : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) =
          cone_pairing_sum_reversed p (m + 1) (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) := by
      intro t height_of_finite_family_nonneg height_eq_one_when_in_ring htv
      have hf := hη.fib (Units.mk0 t height_of_finite_family_nonneg) (by simpa using height_eq_one_when_in_ring)
      simp only [Units.val_mk0] at hf
      rw [hf]
      cases v with
      | none => exact entropy_bilinear_form_bounds.distance_evaluation_identity_full (Z := lift_to_zmod_power (m := m) ι r) S hU hUI ok hξ hc hfc hy hfy one_point_weighted_sum_probabilistic_independence_bounds _
      | some k =>
        simp only [Option.getD_some] at htv
        refine pairing_with_unit_shift (Z := lift_to_zmod_power (m := m) ι r) S hU hUI ok hξ hc hfc hy hfy one_point_weighted_sum_probabilistic_independence_bounds ?_
        apply WittVector.isUnit_of_coeff_zero_ne_zero
        have h0 : (WittVector.teichmuller p t - ((k : ℤ) : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))).coeff 0 = t - (k : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) := by
          change WittVector.constantCoeff (WittVector.teichmuller p t - ((k : ℤ) : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) = _
          rw [map_sub, map_intCast]
          change (WittVector.teichmuller p t).coeff 0 - _ = _
          rw [WittVector.teichmuller_coeff_zero]
        rw [h0]
        exact sub_ne_zero.2 htv
    have hfin : ({OnePoint.infty, ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)), ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)),
        (((v.getD 0 : ℤ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))} : Set (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))).Finite := by
      simp
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ s in cofinite,
        inner_product_form (cone_family_by_option_int S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) v) (η.support_pair s) =
          cone_pairing_sum_reversed p (m + 1) (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) := by
      refine Filter.eventually_cofinite.2 (hfin.subset ?_)
      intro s hs
      induction s using OnePoint.rec with
      | infty => simp
      | coe t =>
        by_contra hF
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_ne_infty, false_or,
          OnePoint.coe_injective.eq_iff, not_or] at hF
        exact hs (key t hF.1 hF.2.1 hF.2.2)
    have hlim := martingale_type_via_monotone_linear_growth.projection_tendsto (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (cone_family_by_option_int S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) v)) η
    simp only [martingale_type_via_monotone_linear_growth.principal_projection_identity] at hlim
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (homogeneous_form_eval_diophantine_approximation_main_2.mono fun s h => h.symm))

end spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction
