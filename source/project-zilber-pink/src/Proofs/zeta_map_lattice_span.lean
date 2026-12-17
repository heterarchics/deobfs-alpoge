module
public import Proofs.trilinear_scalar_construction
public import Proofs.gamma_bound_majorant
import Proofs.submodule_complement_rank
import Proofs.volume_distance_bounds
import Proofs.finset_sum_pairing_identities

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime]

theorem zeta_modular_properties.supremum_squared_upper_bound {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} {ζ : theta_function_properties_trace_identities_and_valuation_bounds p m → M.F} (h : zeta_modular_properties m κ ζ)
    (g : transfer_structure_congruence p m) :
    p_adic_norm_formula (omega_comap p (three_point_finset p) (one_point_case_split_module_map_teichmuller (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0})) (ζ (span_two_element_submodule g 1))
      (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 1})))) ^ 2 ≤ (8 * m + 5) * κ ∧
    p_adic_norm_formula (omega_comap p (three_point_finset p) (one_point_case_split_module_map_teichmuller (ζ (span_two_element_submodule g 0)) (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0 + probabilistic_independence_bounds.apply_group_element_at_index g 1}))
      (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 1})))) ^ 2 ≤ (8 * m + 5) * κ ∧
    ∀ s, p_adic_norm_formula (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0, probabilistic_independence_bounds.apply_group_element_at_index g 1}) ⊞₂ ζ (span_two_element_submodule g s)) ^ 2 =
      (8 * m + 5) * κ :=
  ⟨norm_interpolation_bounds.bound_on_quadratic_form_g0_g1 g h, norm_interpolation_bounds.bound_on_quadratic_form_g0_plus_g1 g h, norm_interpolation_bounds.zeta_join_squared_eq_8m5_kappa g h⟩

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : zeta_measure_structure D) {U : Set ℝ} (hU : IsOpen U)
  (hI : U ⊆ support_interval p)
include hU hI

theorem zeta_measure_structure.zmod_pair_construction {X Y : saturation_set → ZMod (p ^ (m + 1))} (hE : proper_analytic_action_data (pair_height_add X Y)) (s : ZMod p) :
    let x := S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1)
    let y := S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) m
    let h := omega_comap p (three_point_finset p) (def_a x y X Y)
    let h' := omega_comap p (three_point_finset p) (def_b x y X Y)
    ∀ ξ, ξ = h ∨ ξ = h' ∨ ξ = katet_metric_space.mid h h' →
      (8 * m + 5) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) ≤ fin_sum_inclusion (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.box_sum_over_finite_set ξ (proportional_entries_from p s)) (def_c x y X Y s) := by
  intro x y h h' ξ hξ
  refine norm_interpolation_bounds.open_set_volume_bound hE S s hU hI fun η l hl hw => ?_
  obtain ⟨hA, hB⟩ := norm_interpolation_bounds.squared_bound_across_gamma_ordering S hE ((property_of_transformed_function (hw.trans hI)).smul _)
    (integrable_indicator_set hU.measurableSet hI) (norm_interpolation_bounds.interval_le_diameter hw)
  have hB' : p_adic_norm_formula (omega_comap p (three_point_finset p) (norm_interpolation_bounds.one_point_measure_def S (norm_interpolation_bounds.scaled_indicator η l) X Y)) ^ 2 ≤
      fin_sum_inclusion (omega_comap p (three_point_finset p) (norm_interpolation_bounds.one_point_measure_def S (norm_interpolation_bounds.scaled_indicator η l) X Y)) h' := by
    rw [(norm_interpolation_bounds.approximation_distance_bound_measure_interpolation_bounds_3 hE S hl (hw.trans hI)).1]; exact hB
  rcases hξ with e | e | e <;> rw [e]
  exacts [hA, hB', norm_interpolation_bounds.inner_product_midpoint_lower_bound hA hB']

omit hU hI in
private theorem zeta_measure_structure.span_single_element_equals_G {γ : ℝ → ℝ≥0} (hγ : polynomial_function_family p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {a : localization_at_prime_derivation_existence_localization p m}
    (ha : is_initial_value a) :
    S.modular_filter_def γ lam ι (.span _ {a}) = S.G γ (m + 1) (m + 1) (theta_specialization ι a) := by
  rw [S.fg_case_simplifies (Submodule.fg_span_singleton a), ← succ_eq_span_singleton_module_map_teichmuller_3, S.constructed_object_at_coordinate_equals_G hγ ha le_rfl]

omit hU hI in
private theorem zeta_measure_structure.two_element_span_decomposition {γ : ℝ → ℝ≥0} (hγ : polynomial_function_family p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p m) {j : ℕ}
    (hj : j ≤ m + 1) : S.modular_filter_def γ lam ι (sup_of_scaled_elements g ![m + 1, j]) =
      S.G γ (m + 1) (m + 1) (theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g 0)) ⊞₂
        S.G γ (m + 1) j (theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g 1)) := by
  have hj' : ∀ l, (![m + 1, j] : Fin 2 → ℕ) l ≤ m + 1 := fun l => by fin_cases l <;> simp [hj]
  rw [S.fg_case_simplifies (is_fg_module_map_teichmuller_4 g _), S.constructed_object_factors_through_evaluation hγ hj', zeta_measure_structure.g_function_construction, fin_two_sum_eq_pair_add]
  rfl

omit hU hI in
private theorem zeta_measure_structure.translated_span_and_linear_combination {γ : ℝ → ℝ≥0} (hγ : polynomial_function_family p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p m)
    (s : ZMod (p ^ (m + 1))) :
    S.modular_filter_def γ lam ι (span_two_element_submodule g s) =
      S.G γ (m + 1) (m + 1) (fun ω => theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g 0) ω + s * theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g 1) ω) ⊞₂
        S.G γ (m + 1) m (theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g 1)) ∧
    S.modular_filter_def γ lam ι (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0 + s • probabilistic_independence_bounds.apply_group_element_at_index g 1}) =
      S.G γ (m + 1) (m + 1) fun ω => theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g 0) ω + s * theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g 1) ω := by
  obtain ⟨g', h0, h1, he⟩ := exists_basis_modification g s
  have hf : theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g' 0) =
      fun ω => theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g 0) ω + s * theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g 1) ω := by
    rw [h0]; simp only [theta_specialization, binary_form_additive, eval_smul_probabilistic_independence_bounds_3]
  constructor
  · rw [he, S.two_element_span_decomposition hγ lam ι g' m.le_succ, hf, h1 1 one_ne_zero]
  · rw [← h0, S.span_single_element_equals_G hγ lam ι (basis_vector_is_unit g' 0), hf]

theorem zeta_measure_structure.lift_to_extended_index {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : base_change_data p (indicator_nnreal_module_map_teichmuller U) lam) (g : transfer_structure_congruence p m) :
    let ζ := S.modular_filter_def (m := m) (indicator_nnreal_module_map_teichmuller U) lam ι
    omega_comap p (three_point_finset p)
        (one_point_case_split_module_map_teichmuller (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0})) (ζ (span_two_element_submodule g 1)) (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 1}))) =
      omega_comap p (three_point_finset p) (one_point_case_split_module_map_teichmuller (ζ (span_two_element_submodule g 0)) (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0 + probabilistic_independence_bounds.apply_group_element_at_index g 1}))
        (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 1}))) ∧
    ∀ s : ZMod p,
      limit_of_frobenius_twists p (three_point_finset p)
          (one_point_case_split_module_map_teichmuller (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0})) (ζ (span_two_element_submodule g 1)) (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 1})))
          (proportional_entries_from p s) =
        ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0, probabilistic_independence_bounds.apply_group_element_at_index g 1}) ⊞₂ ζ (span_two_element_submodule g s.val) := by
  intro ζ
  have hγ := ok.pf
  have core := (S.mass_lower_bound_instance (ι := ι) ok).supremum_squared_upper_bound g
  have eL := (S.translated_span_and_linear_combination hγ lam ι g 1).2
  rw [one_smul] at eL
  simp only [ζ, eL, span_two_basis_is_max, S.two_element_span_decomposition hγ lam ι g le_rfl, S.span_single_element_equals_G hγ lam ι (basis_vector_is_unit g _),
    fun s => (S.translated_span_and_linear_combination hγ lam ι g s).1, one_mul, zero_mul, add_zero] at core ⊢
  obtain ⟨bound_chain_for, exponential_growth_bounds_4, h_product_ne_bot⟩ := core
  have lc := S.zmod_pair_construction hU hI (X := theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g 0)) (Y := theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g 1))
    (independent_family_measure.equiv_preserves_valid_config (coordinate_expansion_is_polynomial (ι := ι) g 2) (finTwoArrowEquiv _))
  simp only [def_a, def_b, def_c] at lc
  have fib (s : ZMod p) ξ hξ (hn : p_adic_norm_formula ξ ^ 2 ≤ _) := norm_interpolation_bounds.norm_equality_implies_point_equality
    (by rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]; exact hn.trans (h_product_ne_bot _).ge) ((h_product_ne_bot _).trans_le (lc s ξ hξ))
  refine ⟨norm_interpolation_bounds.midpoint_norm_equality bound_chain_for exponential_growth_bounds_4 ?_, fun s => by rw [← limit_component_identity p, fib s _ (.inl rfl) bound_chain_for]⟩
  rw [← matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 _ (proportional_entries_from p ((0 : ZMod p) : OnePoint (ZMod p))),
    fib 0 _ (.inr (.inr rfl)) (norm_interpolation_bounds.midpoint_norm_upper_bound bound_chain_for exponential_growth_bounds_4)]
  exact (h_product_ne_bot _).ge

end entropy_decomposition_determinant.module_map_teichmuller
