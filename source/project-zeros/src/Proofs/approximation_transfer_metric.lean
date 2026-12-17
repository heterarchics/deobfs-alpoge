module

public import Proofs.diophantine_approximation_stability
public import Proofs.energy_residual_bounds
public import Proofs.fiber_independence_option_sum
public import Proofs.operator_norm_and_concentration
public import Proofs.elliptic_curve_reduction_bound
public import Proofs.mod_reduction_counting
public import Proofs.modular_transform_preservation
public import Proofs.probabilistic_shift_bound
public import Proofs.multi_dim_approx
public import Proofs.counting_bound_error
public import Proofs.bilinear_pairing_inequality
public import Proofs.modular_reduction_transfer

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace approximation_transfer

private theorem distance_symmetry_approximation_transfer_3 {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x y : X) : inner_product_form x y = inner_product_form y x := by
  simp only [inner_product_form, dist_comm]
  ring

private theorem outer_measure_ne_symmetry {α : Type*} (A B : product_finite_type → α) :
    probability_x (fun ω => A ω ≠ B ω) = probability_x (fun ω => B ω ≠ A ω) := by
  congr 1
  funext ω
  exact propext ne_comm

private theorem outer_measure_ne_triangle_inequality {α : Type*} (A B C : product_finite_type → α) :
    probability_x (fun ω => A ω ≠ C ω) ≤ probability_x (fun ω => A ω ≠ B ω) + probability_x (fun ω => B ω ≠ C ω) := by
  unfold probability_x
  calc well_typed_assignment.real {ω | A ω ≠ C ω} ≤ well_typed_assignment.real ({ω | A ω ≠ B ω} ∪ {ω | B ω ≠ C ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        by_contra h'
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h'
        exact hω (h'.1.trans h'.2)
    _ ≤ _ := measureReal_union_le _ _

private theorem matrix_combination_outer_measure_bound (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {q q' : ι → ℕ} (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (X' : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i)) (i : ι) :
    probability_x (fun ω => E.matrix_transformed_family G r X i ω ≠ E.matrix_transformed_family G r X' i ω) ≤
      ∑ l, probability_x (fun ω => E.lift_to_power r (X l) ω ≠ E.lift_to_power r (X' l) ω) := by
  unfold probability_x
  calc well_typed_assignment.real {ω | E.matrix_transformed_family G r X i ω ≠ E.matrix_transformed_family G r X' i ω} ≤
        well_typed_assignment.real (⋃ l ∈ (Finset.univ : Finset ι), {ω | E.lift_to_power r (X l) ω ≠ E.lift_to_power r (X' l) ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_univ, exists_prop, true_and]
        by_contra h'
        push_neg at h'
        apply hω
        simp only [main_structure_spectral_character_approximation.matrix_transformed_family]
        exact Finset.sum_congr rfl fun l _ => by rw [h' l]
    _ ≤ _ := measureReal_biUnion_finset_le _ _


theorem main_approximation_transfer_lemma_approximation_transfer_3 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → bounded_measurable_function L) (s : bounded_measurable_function L) (G : Matrix ι ι ℤ)
      (q q' q'' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (W : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i)) (W' : ∀ i, product_finite_type → vec_mod_q E.w.D (q'' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) (q' i)) →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) (q'' i)) → (∀ i τ j μ, a i τ j μ ≤ s τ j μ) →
      (∀ i, E.closeness_condition m r (E.Z ^ k')⁻¹ (a i)) → E.closeness_condition m r (E.Z ^ k')⁻¹ s → (∀ i, E.closeness_condition m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.good_norm_condition m r (q i)) → (∀ i, E.good_norm_condition m r (q' i)) → (∀ i, E.good_norm_condition m r (q'' i)) →
      E.family_independence X → E.family_independence W → E.family_independence W' →
      (∀ i, probability_x (fun ω => E.lift_to_power r (W i) ω ≠ E.matrix_transformed_family G r X i ω) ≤ E.sc.τ / 16) →
      (∀ i, probability_x (fun ω => E.lift_to_power r (W' i) ω ≠ E.matrix_transformed_family G r X i ω) ≤ E.sc.τ / 16) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) ≤
        inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q'' W')) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cS, hS⟩ := modular_reduction_counting_independence.ite_equiv (L := L)
  obtain ⟨cF, hF⟩ := modular_reduction_counting_independence.reduction_preserves_relation (L := L)
  obtain ⟨h_disjoint_surjective_2, h_extra_hypothesis_4⟩ := modular_reduction_counting_independence.exists_power_r_divisors (L := L) κ
  obtain ⟨threshold_k, combined_param, hA⟩ := modular_reduction_counting_independence.probabilistic_shift_bound (L := L) κ (k + 4)
  obtain ⟨approx_bound, h_intro_59⟩ := modular_reduction_counting_independence.multi_dim_approximation_bound (L := L) κ (k + 4 + κ + 1)
  obtain ⟨large_bound_formula, hK⟩ := modular_reduction_counting_independence.main_counting_bound_with_error (L := L) κ (k + 4)
  obtain ⟨h_main_ineq_2, hSt⟩ := modular_reduction_counting_independence.main_inequality_with_error (L := L) κ (k + 4)
  obtain ⟨khatri_rao_transpose, scalar_multiple_of_set_sequence, hT⟩ := modular_reduction_counting_independence.transfer (L := L) κ (k + 4)
  obtain ⟨ceiling_quotient_formula, c1, hR1⟩ := stability_under_perturbation (L := L) κ (k + 4 + κ + 1)
  obtain ⟨degree_formula_local_embedding_approximation, c2, valuation_compat⟩ := stability_under_perturbation (L := L) κ (k + 5 + κ + 1)
  obtain ⟨unit_shift_lemma, matrix_divisibility_implies_subspace_preservation, valuation_compat_expansion⟩ := stability_under_perturbation (L := L) κ (k + 4 + κ + 1)
  obtain ⟨cN, hN⟩ := exists_multi_dimensional_residual_bound (L := L) κ
  refine ⟨threshold_k + khatri_rao_transpose + ceiling_quotient_formula + degree_formula_local_embedding_approximation + unit_shift_lemma, cS + cF + h_disjoint_surjective_2 + combined_param + approx_bound + large_bound_formula + h_main_ineq_2 + scalar_multiple_of_set_sequence + c1 + c2 + matrix_divisibility_implies_subspace_preservation + cN, ?_⟩
  intro E hE ι _ _ m r a c s G q q' q'' _ _ _ X W W' hcard hr h_intro_24 h_extension_2 hFa hFs hFc h_condition hle h_main_apply hRs h_transform_set
    h_bilinear_bound_2 h_extra_hypothesis_6 h_multiset_reindex hX hW hW' w_subset_x h_aux_5
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have hτ : 0 < E.sc.τ := E.sc.tau_positive_2
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have e1 : E.product_construction_diophantine_approximation_main_10 a q X = E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X := by
      unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
      congr 1
      funext i
      exact isEmptyElim i
    have e2 : E.product_construction_diophantine_approximation_main_10 c q' W = E.product_construction_diophantine_approximation_main_10 c q'' W' := by
      unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
      congr 1
      funext i
      exact isEmptyElim i
    rw [e1, e2]
    have : (0 : ℝ) < (E.Z ^ k)⁻¹ := by positivity
    linarith
  have h_intro_39 : E.valid_encoding_structure_conditional_midpoint_protocol cS := hE.mono (by omega)
  have hEF : E.valid_encoding_structure_conditional_midpoint_protocol cF := hE.mono (by omega)
  have h_midpoint_protocol : E.valid_encoding_structure_conditional_midpoint_protocol h_disjoint_surjective_2 := hE.mono (by omega)
  have subalgebra_le_e : E.valid_encoding_structure_conditional_midpoint_protocol combined_param := hE.mono (by omega)
  have h_valid_encoding_3 : E.valid_encoding_structure_conditional_midpoint_protocol approx_bound := hE.mono (by omega)
  have energy_eq : E.valid_encoding_structure_conditional_midpoint_protocol large_bound_formula := hE.mono (by omega)
  have h_midpoint_cond : E.valid_encoding_structure_conditional_midpoint_protocol h_main_ineq_2 := hE.mono (by omega)
  have h_e_le_t : E.valid_encoding_structure_conditional_midpoint_protocol scalar_multiple_of_set_sequence := hE.mono (by omega)
  have fourier_parity : E.valid_encoding_structure_conditional_midpoint_protocol c1 := hE.mono (by omega)
  have implies_euclidean_plane : E.valid_encoding_structure_conditional_midpoint_protocol c2 := hE.mono (by omega)
  have lie_adj_intertwining : E.valid_encoding_structure_conditional_midpoint_protocol matrix_divisibility_implies_subspace_preservation := hE.mono (by omega)
  have h_nonneg_30 : E.valid_encoding_structure_conditional_midpoint_protocol cN := hE.mono (by omega)
  have sieve_map_definition : ∀ {b : bounded_measurable_function L} (j : ℕ), j ≤ threshold_k + khatri_rao_transpose + ceiling_quotient_formula + degree_formula_local_embedding_approximation + unit_shift_lemma →
      E.closeness_condition m r (E.Z ^ (threshold_k + khatri_rao_transpose + ceiling_quotient_formula + degree_formula_local_embedding_approximation + unit_shift_lemma))⁻¹ b → E.closeness_condition m r (E.Z ^ j)⁻¹ b := fun j hj h =>
    closeness_condition.mono le_rfl le_rfl (inv_anti₀ (pow_pos h_z_nonneg _) (pow_le_pow_right₀ jac_det_field hj)) h
  have house_pow_le_pow_house : ∀ j : ℕ, E.Z ^ (κ + 1) * (E.Z ^ (j + κ + 1))⁻¹ = (E.Z ^ j)⁻¹ := by
    intro j
    rw [show j + κ + 1 = (κ + 1) + j by ring, pow_add E.Z (κ + 1) j, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h_z_nonneg.ne'), one_mul]
  have witt_map_eq : (m : ℝ) ≤ E.Z := (hFa i₀).2.2.1
  obtain ⟨hS2, det_diophantine, hST, modular_difference_expression_derivative, h_poly_expr, -, h32, h_ramsey_bound, h_two_pow_bound, h_val_bound_7, h_log_height_le⟩ := hS E h_intro_39 m r witt_map_eq hr
  obtain ⟨weighted_max_norm, D, H, h_nonvanishing_result, h_weighted_bound, hD, h_weighted_max_norm, h_divisor_exists, h_proper_analytic_action_4, h_ae_linear⟩ :=
    h_extra_hypothesis_4 E h_midpoint_protocol r q q' X W hcard hr (fun i => (h_bilinear_bound_2 i).2.1) hX hW
  have h_degree_bounds : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (modular_reduction_counting_independence.energy_power_bound E 2) := fun i => hF E hEF m r (q i) _ (a i) (hFa i) hS2 h_two_pow_bound
  have h_param_constraints_8 : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (modular_reduction_counting_independence.energy_power_bound E 3) := fun i => hF E hEF m r (q i) _ s (hFs i) det_diophantine h_val_bound_7
  have h_param_constraint_3 : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) E.top := fun i => hF E hEF m r (q' i) _ (c i) (hFc i) hST le_rfl
  obtain ⟨h_comp_data, h_w_none_eq, -, -⟩ := modular_reduction_counting_independence.preservation_of_properties_under_transform E G r weighted_max_norm D H h_log_height_le (fun _ => h_poly_expr) h_extension_2 h_proper_analytic_action_4
  have h_det_norm_eq : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) ≤ E.Z ^ (κ + 1) := by
    rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm (S := E.S)]
    exact hN E h_nonneg_30 m c q' W hcard hFc (option_indexed_independence_and_orthogonality.value_independence hW)
  have h_n_le_x : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X)) ≤ E.Z ^ (κ + 1) := by
    rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm (S := E.S)]
    exact hN E h_nonneg_30 m (fun _ => s) q X hcard hFs (option_indexed_independence_and_orthogonality.value_independence hX)
  have hnα : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) (fun i => modular_reduction_counting_independence.modular_subtraction (weighted_max_norm i) (D i)) ⊞₂
      E.product_construction_diophantine_approximation_main_10 (fun _ => s) (fun _ => modular_reduction_counting_independence.energy_power_bound E 3) D)) ≤ 2 * E.Z ^ (κ + 1) := by
    rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm (S := E.S)]
    refine (spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.subadditivity_of_seminorm (h := E.w.tomasking_structure) _ _).trans ?_
    have h1 := hN E h_nonneg_30 m a (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) (fun i => modular_reduction_counting_independence.modular_subtraction (weighted_max_norm i) (D i)) hcard h_degree_bounds h_comp_data
    have h2 := hN E h_nonneg_30 m (fun _ => s) (fun _ => modular_reduction_counting_independence.energy_power_bound E 3) D hcard h_param_constraints_8 (option_indexed_independence_and_orthogonality.value_independence hD)
    linarith
  have prob_approx_bound : ∀ i, probability_x (fun ω => E.lift_to_power r (X i) ω ≠ E.lift_to_power r (weighted_max_norm i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ) := fun i => by
    rw [outer_measure_ne_symmetry]
    exact h_weighted_bound i
  have h_le_self_pow_2 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ jac_det_field
  have hsum : ∀ i, probability_x (fun ω => E.matrix_transformed_family G r X i ω ≠ E.matrix_transformed_family G r weighted_max_norm i ω) ≤ E.sc.τ / 32 := fun i => by
    refine (matrix_combination_outer_measure_bound E G r X weighted_max_norm i).trans ?_
    calc ∑ l, probability_x (fun ω => E.lift_to_power r (X l) ω ≠ E.lift_to_power r (weighted_max_norm l) ω) ≤ ∑ _l : ι, E.sc.τ / (32 * E.Z ^ κ) :=
          Finset.sum_le_sum fun l _ => prob_approx_bound l
      _ = (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ E.Z ^ κ * (E.sc.τ / (32 * E.Z ^ κ)) :=
          mul_le_mul_of_nonneg_right hcard (div_nonneg hτ.le (by positivity))
      _ = E.sc.τ / 32 := by field_simp
  have h_tau_div_bound : E.sc.τ / (32 * E.Z ^ κ) ≤ E.sc.τ / 8 :=
    div_le_div_of_nonneg_left hτ.le (by norm_num) (by nlinarith)
  have d0 := hR1 E fourier_parity m r a q (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) X weighted_max_norm hcard hFa h_degree_bounds (fun i => sieve_map_definition ceiling_quotient_formula (by omega) (h_main_apply i))
    h_bilinear_bound_2 (fun _ => hS2) hX h_nonvanishing_result (fun i => (prob_approx_bound i).trans h_tau_div_bound)
  have combined_index_type_admissible_pair_data_bundle : inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) ≤
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) weighted_max_norm)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) + (E.Z ^ (k + 4))⁻¹ := by
    have h := cross_inner_product_approx (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X))
      (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) weighted_max_norm))
    rw [distance_symmetry_approximation_transfer_3 (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)), distance_symmetry_approximation_transfer_3 (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W))] at h
    have hb : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) * dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X))
        (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) weighted_max_norm)) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← house_pow_le_pow_house (k + 4)]
      exact mul_le_mul h_det_norm_eq d0 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have full_sum_bounds_and_degree_inequality := hA E subalgebra_le_e m r a c s (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) q' (fun _ => modular_reduction_counting_independence.energy_power_bound E 3) weighted_max_norm W D hcard hr h_degree_bounds
    hFc h_param_constraints_8 (sieve_map_definition threshold_k (by omega) hRs) (fun i => sieve_map_definition threshold_k (by omega) (h_transform_set i)) (fun _ => det_diophantine) h_extra_hypothesis_6 h_nonvanishing_result hW hD h_weighted_max_norm h_ae_linear
  have d2 := h_intro_59 E h_valid_encoding_3 m a s (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) (fun _ => modular_reduction_counting_independence.energy_power_bound E 3) weighted_max_norm D hcard h_degree_bounds h_param_constraints_8 hle
    (fun _ => h32) h_weighted_max_norm
  have doubled_fin : inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) weighted_max_norm ⊞₂
        E.product_construction_diophantine_approximation_main_10 (fun _ => s) (fun _ => modular_reduction_counting_independence.energy_power_bound E 3) D)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) ≤
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) (fun i => modular_reduction_counting_independence.modular_subtraction (weighted_max_norm i) (D i)) ⊞₂
        E.product_construction_diophantine_approximation_main_10 (fun _ => s) (fun _ => modular_reduction_counting_independence.energy_power_bound E 3) D)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) + (E.Z ^ (k + 4))⁻¹ := by
    have h := cross_inner_product_approx (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W))
      (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) weighted_max_norm ⊞₂ E.product_construction_diophantine_approximation_main_10 (fun _ => s) (fun _ => modular_reduction_counting_independence.energy_power_bound E 3) D))
      (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) (fun i => modular_reduction_counting_independence.modular_subtraction (weighted_max_norm i) (D i)) ⊞₂
        E.product_construction_diophantine_approximation_main_10 (fun _ => s) (fun _ => modular_reduction_counting_independence.energy_power_bound E 3) D))
    rw [distance_symmetry_approximation_transfer_3 (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)), distance_symmetry_approximation_transfer_3 (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W))] at h
    have hb : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) * dist
        (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) weighted_max_norm ⊞₂ E.product_construction_diophantine_approximation_main_10 (fun _ => s) (fun _ => modular_reduction_counting_independence.energy_power_bound E 3) D))
        (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) (fun i => modular_reduction_counting_independence.modular_subtraction (weighted_max_norm i) (D i)) ⊞₂
          E.product_construction_diophantine_approximation_main_10 (fun _ => s) (fun _ => modular_reduction_counting_independence.energy_power_bound E 3) D)) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← house_pow_le_pow_house (k + 4), dist_comm]
      exact mul_le_mul h_det_norm_eq d2 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have h_prob_bound : ∀ i, probability_x (fun ω => E.lift_to_power r (W i) ω ≠ E.lift_to_power r ((modular_reduction_counting_independence.modular_matrix_action E G (modular_reduction_counting_independence.modular_linear_combination E G r D H) (fun l => modular_reduction_counting_independence.modular_subtraction (weighted_max_norm l) (D l))) i) ω) ≤ E.sc.τ / 8 := fun i => by
    rw [modular_reduction_counting_independence.evaluation_identity_modular_reduction_counting_independence E G r weighted_max_norm D H h_log_height_le (fun _ => modular_difference_expression_derivative) (fun _ => h_poly_expr) i]
    have h := outer_measure_ne_triangle_inequality (E.lift_to_power r (W i)) (E.matrix_transformed_family G r X i) (E.matrix_transformed_family G r weighted_max_norm i)
    linarith [w_subset_x i, hsum i]
  have d3 := valuation_compat E implies_euclidean_plane m r c q' (fun _ => E.top) W (modular_reduction_counting_independence.modular_matrix_action E G (modular_reduction_counting_independence.modular_linear_combination E G r D H) (fun l => modular_reduction_counting_independence.modular_subtraction (weighted_max_norm l) (D l))) hcard hFc h_param_constraint_3 (fun i => sieve_map_definition degree_formula_local_embedding_approximation (by omega) (h_transform_set i))
    h_extra_hypothesis_6 (fun _ => hST) hW h_w_none_eq h_prob_bound
  have index_type_sum_torus_fourier_theta_series : inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) (fun i => modular_reduction_counting_independence.modular_subtraction (weighted_max_norm i) (D i)) ⊞₂ E.product_construction_diophantine_approximation_main_10 (fun _ => s) (fun _ => modular_reduction_counting_independence.energy_power_bound E 3) D)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) ≤ inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) (fun i => modular_reduction_counting_independence.modular_subtraction (weighted_max_norm i) (D i)) ⊞₂ E.product_construction_diophantine_approximation_main_10 (fun _ => s) (fun _ => modular_reduction_counting_independence.energy_power_bound E 3) D)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (modular_reduction_counting_independence.modular_matrix_action E G (modular_reduction_counting_independence.modular_linear_combination E G r D H) (fun l => modular_reduction_counting_independence.modular_subtraction (weighted_max_norm l) (D l))))) + (E.Z ^ (k + 4))⁻¹ := by
    have h := cross_inner_product_approx (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) (fun i => modular_reduction_counting_independence.modular_subtraction (weighted_max_norm i) (D i)) ⊞₂ E.product_construction_diophantine_approximation_main_10 (fun _ => s) (fun _ => modular_reduction_counting_independence.energy_power_bound E 3) D)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (modular_reduction_counting_independence.modular_matrix_action E G (modular_reduction_counting_independence.modular_linear_combination E G r D H) (fun l => modular_reduction_counting_independence.modular_subtraction (weighted_max_norm l) (D l)))))
    have hb : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) (fun i => modular_reduction_counting_independence.modular_subtraction (weighted_max_norm i) (D i)) ⊞₂ E.product_construction_diophantine_approximation_main_10 (fun _ => s) (fun _ => modular_reduction_counting_independence.energy_power_bound E 3) D)) * dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (modular_reduction_counting_independence.modular_matrix_action E G (modular_reduction_counting_independence.modular_linear_combination E G r D H) (fun l => modular_reduction_counting_independence.modular_subtraction (weighted_max_norm l) (D l))))) ≤ (E.Z ^ (k + 4))⁻¹ := by
      have h5 : E.Z ^ (κ + 1) * (E.Z ^ (k + 5 + κ + 1))⁻¹ = (E.Z ^ (k + 5))⁻¹ := house_pow_le_pow_house (k + 5)
      have root_decomposition_last : 2 * (E.Z ^ (k + 5))⁻¹ ≤ (E.Z ^ (k + 4))⁻¹ := by
        rw [pow_succ, mul_inv]
        have : 0 < (E.Z ^ (k + 4))⁻¹ := by positivity
        have : 2 * E.Z⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one h_z_nonneg]
          linarith [E.lower_bound_z]
        nlinarith
      calc _ ≤ (2 * E.Z ^ (κ + 1)) * (E.Z ^ (k + 5 + κ + 1))⁻¹ :=
            mul_le_mul hnα d3 dist_nonneg (by positivity)
        _ = 2 * (E.Z ^ (k + 5))⁻¹ := by rw [mul_assoc, h5]
        _ ≤ _ := root_decomposition_last
    linarith [(abs_le.mp h).2]
  have rational_zmult_zero := hK E energy_eq m r a c s G (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) (fun _ => modular_reduction_counting_independence.energy_power_bound E 3) weighted_max_norm D H hcard hr h_intro_24
    h_extension_2 h_degree_bounds h_param_constraints_8 h_param_constraint_3 (fun _ => modular_difference_expression_derivative) (fun _ => h_poly_expr) (fun _ => h32) (fun _ => h_ramsey_bound) h_proper_analytic_action_4
  have h_theta_vanishing := hSt E h_midpoint_cond m r a c s G (fun _ => modular_reduction_counting_independence.energy_power_bound E 2) (fun _ => modular_reduction_counting_independence.energy_power_bound E 3) weighted_max_norm D H hcard hr h_intro_24
    h_extension_2 h_degree_bounds h_param_constraints_8 h_param_constraint_3 (fun _ => modular_difference_expression_derivative) (fun _ => h_poly_expr) (fun _ => h32) (fun _ => h_ramsey_bound) h_proper_analytic_action_4
  have theta_vanishing_on_family_theta_vanishing_modular_invariance_3 := hT E h_e_le_t m r c s G q q' (fun _ => modular_reduction_counting_independence.energy_power_bound E 3) X W D H hcard hr h_intro_24 h_extension_2 hFs h_param_constraints_8 hFc h_param_constraint_3
    (sieve_map_definition khatri_rao_transpose (by omega) hRs) (fun i => sieve_map_definition khatri_rao_transpose (by omega) (h_transform_set i)) h_bilinear_bound_2 h_extra_hypothesis_6 (fun _ => det_diophantine) (fun _ => h_poly_expr) hX hW h_divisor_exists w_subset_x
  have h_lift_approx_bound : ∀ i, probability_x (fun ω => E.lift_to_power r (W i) ω ≠ E.lift_to_power r (W' i) ω) ≤ E.sc.τ / 8 := fun i => by
    have h := outer_measure_ne_triangle_inequality (E.lift_to_power r (W i)) (E.matrix_transformed_family G r X i) (E.lift_to_power r (W' i))
    rw [outer_measure_ne_symmetry (E.matrix_transformed_family G r X i)] at h
    linarith [w_subset_x i, h_aux_5 i]
  have h_derivation_bound := valuation_compat_expansion E lie_adj_intertwining m r c q' q'' W W' hcard hFc h_condition (fun i => sieve_map_definition unit_shift_lemma (by omega) (h_transform_set i)) h_extra_hypothesis_6 h_multiset_reindex hW hW'
    h_lift_approx_bound
  have independence_or_degeneracy_alias : inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) ≤ inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q'' W')) + (E.Z ^ (k + 4))⁻¹ := by
    have h := cross_inner_product_approx (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q'' W'))
    have hb : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X)) * dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q'' W')) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← house_pow_le_pow_house (k + 4)]
      exact mul_le_mul h_n_le_x h_derivation_bound dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have z_sub_x_ne_zero : 8 * (E.Z ^ (k + 4))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have transition_matrix_existence : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h_valuation_sum_2 : (8 : ℝ) ≤ E.Z ^ 4 :=
      le_trans (by norm_num) (le_trans E.lower_bound_z (by simpa using pow_le_pow_right₀ jac_det_field (show 1 ≤ 4 by norm_num)))
    have h4 : (E.Z ^ 4)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_valuation_sum_2
    rw [pow_add, mul_inv]
    nlinarith
  linarith [combined_index_type_admissible_pair_data_bundle, full_sum_bounds_and_degree_inequality, doubled_fin, index_type_sum_torus_fourier_theta_series, rational_zmult_zero, h_theta_vanishing, theta_vanishing_on_family_theta_vanishing_modular_invariance_3, independence_or_degeneracy_alias]

end approximation_transfer

end spectral_character_approximation.main_structure_spectral_character_approximation

end
