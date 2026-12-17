module
public import Proofs.sieve_construction
public import Proofs.filtration_measurable
public import Proofs.spectral_character_approximation
public import Proofs.exceptional_set_measure
public import Proofs.option_indexed_family_split
public import Proofs.index_reconstruction_distance
public import Proofs.zmod_covering_preservation
public import Proofs.reachability_bound
public import Proofs.height_bound_constants
public import Proofs.lattice_projection_approximation
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_error_bound_sieve_construction_and_bounds (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ → ∀ j : Fin F.M,
      E.S.b (sieve_with_X0_def F (reindex_2 F j)) (E.map_to_X_via_action (sieve_with_X0_full_def F (reindex_2 F j))) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (F.S_k j) := by
  intro κ k
  obtain ⟨cF, hF⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_sieve.all_properties_simultaneously (L := L)
  obtain ⟨power_of_two_bound_approximation_framework, hW⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_sieve.exceptional_set_measure_bound (L := L)
  obtain ⟨cN, hN⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework.reachability_bound.reduction_bound_le_T (L := L)
  obtain ⟨pi_form_sum, sorted_enumeration_tail⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2.cone_foldr_summability.inverse_power_dominates_error (L := L) (k + κ + 7)
  refine ⟨max (max (max cF power_of_two_bound_approximation_framework) (max cN pi_form_sum)) 1, ?_⟩
  intro E hE F hM j
  obtain ⟨hf_result_1, bilinear_form_bound, sub_bound, bilinear_form_sub_left, hfc⟩ := hF E (hE.mono (by omega)) F
  have h_discrepancy_bound := hW E (hE.mono (by omega)) F j
  have hε := sorted_enumeration_tail E (hE.mono (by omega))
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have chain_tails_prop : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m F.y := ⟨hf_result_1.1, hf_result_1.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hf_result_1.2.2.2.1⟩
  have chain_tails_property_2 : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m F.sigma_r_V := ⟨sub_bound.1, sub_bound.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, sub_bound.2.2.2.1⟩
  have s_component : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m F.s := ⟨bilinear_form_sub_left.1, bilinear_form_sub_left.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, bilinear_form_sub_left.2.2.2.1⟩
  have hUX : uniform_random_variable F.X := indep_fst (E' := fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω) F.unit_interval_measure
  have proper_analytic_bounded : uniform_random_variable (fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω) := pair_independent_snd (E := F.X) (E' := fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω) F.unit_interval_measure
  have h_proper_analytic_45 : ∀ i : Fin F.M, uniform_random_variable (F.is_bounded_element_bounded_integer_matrix_constructions i) := by
    intro i
    have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : Fin F.M => vec_mod_q E.w.D F.q₁) i) :=
      fun y => ⟨fun _ => y, rfl⟩
    exact uniform_random_variable.comp proper_analytic_bounded (surjective_add_hom_is_measurable _ hs)
  have witt_vector_exists : uniform_random_variable (shifted_pair F.X (F.is_bounded_element_bounded_integer_matrix_constructions j)) := by
    have hs : Function.Surjective ((AddMonoidHom.fst (vec_mod_q E.w.D F.q) (Fin F.M → vec_mod_q E.w.D F.q₁)).prod
        ((Pi.evalAddMonoidHom (fun _ : Fin F.M => vec_mod_q E.w.D F.q₁) j).comp (AddMonoidHom.snd _ _))) :=
      fun y => ⟨(y.1, fun _ => y.2), rfl⟩
    exact uniform_random_variable.comp F.unit_interval_measure (surjective_add_hom_is_measurable _ hs)
  have x_le_shift : uniform_random_variable (reindex_2 F j) := indep_fst (E' := fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω) (filtration_component_measurable F j)
  have dist_bound_two_constructions_2 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_bound_two_constructions E.ℛ (a := F.y) (a' := F.y) hc1 chain_tails_prop chain_tails_prop (fun _ _ _ => le_rfl)
    hf_result_1.2.2.2.2 bilinear_form_bound.2.2.2.2 hf_result_1.2.2.2.2 witt_vector_exists x_le_shift 1 (Or.inl rfl) h_discrepancy_bound
  have h_spectral_approx_bound := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_bound_two_constructions E.ℛ (a := F.sigma_r_V) (a' := F.s) hc1 chain_tails_property_2 s_component
    (spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_sieve.leq_s F)
    sub_bound.2.2.2.2 bilinear_form_sub_left.2.2.2.2 sub_bound.2.2.2.2 witt_vector_exists x_le_shift 1 (Or.inl rfl) h_discrepancy_bound
  have root_threshold := spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_sieve.box_sum_erasable F hf_result_1 bilinear_form_bound F.X F.unit_interval_measure j
  have box_sum_erasable_2 := spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_sieve.box_sum_erasable F hf_result_1 bilinear_form_bound (reindex_2 F j) (filtration_component_measurable F j) j
  have subtype_mem_t := spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_sieve.box_sum_erasable F sub_bound bilinear_form_sub_left F.X F.unit_interval_measure j
  have h_box_sum_erasable := spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_sieve.box_sum_erasable F sub_bound bilinear_form_sub_left (reindex_2 F j) (filtration_component_measurable F j) j
  set ε := E.sc.e * E.sc.T ^ 2 with set_eps
  have imaginary_part_det : dist (sieve_with_X0_def F (reindex_2 F j)) F.Y ≤ ε := by
    show dist (E.ℛ.sieve_map_definition F.y F.q (reindex_2 F j) ⊞₂ span_of_finset_pairwise Finset.univ (fun k => E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)))
      (E.ℛ.sieve_map_definition F.y F.q F.X ⊞₂ span_of_finset_pairwise Finset.univ (fun k => E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k))) ≤ ε
    rw [box_sum_erasable_2, root_threshold]
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact dist_bound_two_constructions_2
  set u' := sieve_with_X0_full_def F (reindex_2 F j) with hu'
  set u := F.p ⊞₂ F.indexed_c j with hu
  have coefficientwise_derivation_on_polynomial : dist u' u ≤ ε := by
    show dist ((E.ℛ.sieve_map_definition F.sigma_r_V F.q (reindex_2 F j) ⊞₂ span_of_finset_pairwise Finset.univ (fun k => E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k))) ⊞₂
        E.ℛ.sieve_map_definition F.c F.q (reindex_2 F j))
      ((E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X ⊞₂ span_of_finset_pairwise Finset.univ (fun k => E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k))) ⊞₂
        E.ℛ.sieve_map_definition F.c F.q (reindex_2 F j)) ≤ ε
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero, h_box_sum_erasable, subtype_mem_t]
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_spectral_approx_bound
  have nb : ∀ x y : E.w.W.M.F, norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
    intro x y
    show dist (x ⊞₂ y) 0 ≤ dist x 0 + dist y 0
    calc dist (x ⊞₂ y) 0 = dist (x ⊞₂ y) (0 ⊞₂ 0) := by rw [midpoint_zero_left]
      _ ≤ dist x 0 + dist y 0 := op_lipschitz _ _ _ _
  have h_nonneg_30 : E.valid_encoding_structure_conditional_midpoint_protocol cN := hE.mono (by omega)
  have bounded_height_via_log_composition : ∀ (a : bounded_measurable_function L), E.parameter_size_constraints_complexity_degree_bounds F.m a F.q₁ →
      norm_from_origin (span_of_finset_pairwise Finset.univ fun i => E.ℛ.sieve_map_definition a F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions i)) ≤ F.M * E.Z ^ 2 := by
    intro a ha
    refine (spectral_character_approximation.main_structure_spectral_character_approximation.height_bound_constants.finset_sum_norm_triangle _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hN E h_nonneg_30 F.m F.q₁ a (F.is_bounded_element_bounded_integer_matrix_constructions i) ha (h_proper_analytic_45 i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set N : ℝ := ((F.M : ℝ) + 2) * E.Z ^ 2 with card_def_x
  have hZ2 : 0 ≤ E.Z ^ 2 := sq_nonneg _
  have param_b_n_k_product : norm_from_origin F.Y ≤ N := by
    refine (nb _ _).trans ?_
    have h1 := hN E h_nonneg_30 F.m F.q F.y F.X hf_result_1 hUX
    have h2 : norm_from_origin F.Y_sum_component ≤ F.M * E.Z ^ 2 := bounded_height_via_log_composition F.y bilinear_form_bound
    show norm_from_origin (E.ℛ.sieve_map_definition F.y F.q F.X) + norm_from_origin F.Y_sum_component ≤ N
    rw [card_def_x]
    nlinarith
  have base_u_squared : norm_from_origin u' ≤ N := by
    refine (nb _ _).trans ?_
    have h1 := hN E h_nonneg_30 F.m F.q F.sigma_r_V (reindex_2 F j) sub_bound x_le_shift
    have h2 := bounded_height_via_log_composition F.s bilinear_form_sub_left
    have h3 := hN E h_nonneg_30 F.m F.q F.c (reindex_2 F j) hfc x_le_shift
    have h4 := nb (E.ℛ.sieve_map_definition F.sigma_r_V F.q (reindex_2 F j)) (base_sieve_def F)
    show norm_from_origin (E.ℛ.sieve_map_definition F.sigma_r_V F.q (reindex_2 F j) ⊞₂ base_sieve_def F) + norm_from_origin (E.ℛ.sieve_map_definition F.c F.q (reindex_2 F j)) ≤ N
    have h2' : norm_from_origin (base_sieve_def F) ≤ F.M * E.Z ^ 2 := h2
    rw [card_def_x]
    nlinarith
  have quadratic_form_real_part_nonnegativity : E.S.pair_equiv_fin_mul.lub_value (E.map_to_X_via_action u') = 0 := additive_combinatorics_sieve.Field.field_galois_approximation.lattice_point_approximation.projection_kills_element E.S.pair_equiv_fin_mul _
  have h_nonneg_cast : E.S.pair_equiv_fin_mul.lub_value (E.map_to_X_via_action u) = 0 := additive_combinatorics_sieve.Field.field_galois_approximation.lattice_point_approximation.projection_kills_element E.S.pair_equiv_fin_mul _
  have hL := E.S.pair_equiv_fin_mul.b_lipschitz_in_y_continuous_lub_embedding_3 (sieve_with_X0_def F (reindex_2 F j)) F.Y quadratic_form_real_part_nonnegativity
  have hR := E.S.pair_equiv_fin_mul.b_lipschitz_in_n_continuous_lub_embedding_3 F.Y quadratic_form_real_part_nonnegativity h_nonneg_cast
  have le_mul_of_one : dist (E.map_to_X_via_action u') filtration_data_field_galois_approximation.o ≤ E.A * N := by
    refine le_trans (le_of_eq (E.S.pair_equiv_fin_mul.dist_projection_to_origin_eq_norm _)) ?_
    refine (step_function_structure_entropy_decomposition_determinant.le_R E.S.pair_equiv_fin_mul.sub_unit_trivial _).trans ?_
    rw [norm_smul_nnreal]
    exact mul_le_mul_of_nonneg_left base_u_squared (NNReal.coe_nonneg _)
  have hdn : dist (E.map_to_X_via_action u') (E.map_to_X_via_action u) ≤ E.A * ε := by
    refine (additive_combinatorics_sieve.Field.field_galois_approximation.lattice_point_approximation.is_lipschitz_continuous_lub_embedding E.S.pair_equiv_fin_mul _ _).trans ?_
    rw [normed_smul_metric_space.dist_smul_eq_mul_dist_v2]
    exact mul_le_mul_of_nonneg_left coefficientwise_derivation_on_polynomial (NNReal.coe_nonneg _)
  have hε0 : 0 ≤ ε := le_trans dist_nonneg imaginary_part_det
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have beta_ne_zero : 0 < E.g.β := by
    obtain ⟨⟨_, hW'⟩, _⟩ := E.beta_T_bounds
    obtain ⟨_, _, h_bound_122, _, _⟩ := hW'
    have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
    linarith [(one_le_pow₀ analytic_approx : (1 : ℝ) ≤ E.sc.T ^ E.nat_matrix_to_real), h_bound_122]
  have hA : (E.A : ℝ) ≤ E.g.β * E.Z := by
    show ((E.g.β * E.Z).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal _ (by positivity)]
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have valuation_bound_submodule_2 : 0 ≤ N := by positivity
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.one_le_m_plus_one
  have h_scaled_bound_8 : N ≤ 3 * E.Z ^ κ * E.Z ^ 2 := by
    rw [card_def_x]
    nlinarith
  have iterate_height_growth : (12 : ℝ) ≤ E.Z ^ 4 := by
    have : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) this 4]
  have hfin : 4 * E.A * N * ε ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc 4 * E.A * N * ε ≤ 4 * (E.g.β * E.Z) * (3 * E.Z ^ κ * E.Z ^ 2) * (E.Z ^ (k + κ + 7))⁻¹ := by
          gcongr
      _ = 12 * E.g.β * (E.Z ^ k * E.Z ^ 4)⁻¹ := by
          field_simp
          ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
          have h4 : 12 * (E.Z ^ 4)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            exact iterate_height_growth
          rw [mul_inv]
          calc 12 * E.g.β * ((E.Z ^ k)⁻¹ * (E.Z ^ 4)⁻¹) = E.g.β * (E.Z ^ k)⁻¹ * (12 * (E.Z ^ 4)⁻¹) := by ring
            _ ≤ E.g.β * (E.Z ^ k)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left h4 (mul_nonneg beta_ne_zero.le (by positivity))
            _ = E.g.β * (E.Z ^ k)⁻¹ := by ring
  have key : E.S.b (sieve_with_X0_def F (reindex_2 F j)) (E.map_to_X_via_action u') - E.S.b F.Y (E.map_to_X_via_action u) ≤ 4 * E.A * N * ε := by
    have e1 : E.S.b (sieve_with_X0_def F (reindex_2 F j)) (E.map_to_X_via_action u') - E.S.b F.Y (E.map_to_X_via_action u') ≤
        2 * dist (sieve_with_X0_def F (reindex_2 F j)) F.Y * dist (E.map_to_X_via_action u') filtration_data_field_galois_approximation.o := (abs_le.mp hL).2
    have e2 : E.S.b F.Y (E.map_to_X_via_action u') - E.S.b F.Y (E.map_to_X_via_action u) ≤
        2 * norm_from_origin F.Y * dist (E.map_to_X_via_action u') (E.map_to_X_via_action u) := (abs_le.mp hR).2
    have t1 : 2 * dist (sieve_with_X0_def F (reindex_2 F j)) F.Y * dist (E.map_to_X_via_action u') filtration_data_field_galois_approximation.o ≤ 2 * ε * (E.A * N) := by
      gcongr
    have t2 : 2 * norm_from_origin F.Y * dist (E.map_to_X_via_action u') (E.map_to_X_via_action u) ≤ 2 * N * (E.A * ε) := by
      gcongr
    nlinarith
  show E.S.b (sieve_with_X0_def F (reindex_2 F j)) (E.map_to_X_via_action u') - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (E.map_to_X_via_action u)
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds

end
