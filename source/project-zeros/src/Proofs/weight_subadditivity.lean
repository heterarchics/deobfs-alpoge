module

public import Proofs.diophantine_approximation_stability
public import Proofs.energy_residual_bounds
public import Proofs.reduction_distance_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem weight_subadditive_binary {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x y : X) :
    norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  have h1 := normed_smul_metric_space.norm_sq_expansion x y
  have h2 := (abs_le.mp (normed_smul_metric_space.inner_le_norm_mul_norm_normed_cone_structure_3 x y)).2
  have hx := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 x
  have hy := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 y
  have hxy := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (x ⊞₂ y)
  nlinarith

theorem finset_sum_norm_triangle {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ν : Type} [Fintype ν]
    (u : ν → X) : norm_from_origin (span_of_finset_pairwise Finset.univ u) ≤ ∑ i, norm_from_origin (u i) := by
  classical
  have key : ∀ l : List ν, norm_from_origin ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => norm_from_origin (u i)).sum := by
    intro l
    induction l with
    | nil => simp [normed_smul_metric_space.norm_zero_normed_cone_structure_3]
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact le_trans (weight_subadditive_binary _ _) (by linarith)
  have h := key (Finset.univ : Finset ν).toList
  unfold span_of_finset_pairwise
  refine le_of_le_of_eq h ?_
  exact Finset.sum_map_toList _ _

theorem single_var_weight_sq_bound : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m q : ℕ) [NeZero q] (a : bounded_measurable_function L) (X : product_finite_type → vec_mod_q E.w.D q), E.parameter_size_constraints_complexity_degree_bounds m a q → uniform_random_variable X →
      norm_from_origin (E.eval_S a q X) ^ 2 ≤ automorphism_family_distance m a a + (E.sc.T)⁻¹ := by
  refine ⟨3, fun E hE m q _ a X hF hX => ?_⟩
  have hypotheses_imply_all_satisfying : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := ⟨hF.1, hF.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hF.2.2.2.1⟩
  have hc3 : 3 ≤ E.nat_matrix_to_real := hE.1
  have h1 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.resultant_difference_bound E.ℛ (by omega) (by omega) hypotheses_imply_all_satisfying hypotheses_imply_all_satisfying hF.2.2.2.2 hX
  rw [normed_smul_metric_space.norm_sq_eq_sq_norm] at h1
  have h_coeff_eq_5 := (abs_le.mp h1).2
  have h_main_bound_3 : norm_from_origin (E.eval_S a q X) = norm_from_origin (E.ℛ.sieve_map_definition a q X) := by
    show norm_from_origin (E.S.res.field_map _) = _
    unfold additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.field_map
    exact (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ _ 0).2
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have h_t_pos_2 : 0 < E.sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
    have hp : E.sc.T ^ 3 ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx hc3
    have hpos : 0 < E.sc.T ^ 3 := by positivity
    have h_ratio_bound_6 : E.sc.e ≤ (E.sc.T ^ 3)⁻¹ := le_trans he (inv_anti₀ hpos hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right h_ratio_bound_6 (by positivity)
      _ = (E.sc.T)⁻¹ := by
          have valuation_subring_integral : E.sc.T ≠ 0 := h_t_pos_2.ne'
          field_simp
  rw [h_main_bound_3]
  linarith

theorem multi_var_weight_bound : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (b : ν → bounded_measurable_function L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (is_bounded_element_bounded_integer_matrix_constructions : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (b i) (q i)) → E.family_independence is_bounded_element_bounded_integer_matrix_constructions →
      norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q is_bounded_element_bounded_integer_matrix_constructions)) ≤ Fintype.card ν * (E.Z * E.sc.T) := by
  obtain ⟨c, hc⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.exists_uniform_residual_bound (L := L)
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m b q _ is_bounded_element_bounded_integer_matrix_constructions hF hX
  have hU : ∀ i, uniform_random_variable (is_bounded_element_bounded_integer_matrix_constructions i) := (entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff.mp hX).1
  have h_z_nonneg : 0 ≤ E.Z := by linarith [E.lower_bound_z]
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have hZT : E.Z ≤ E.Z * E.sc.T := le_mul_of_one_le_right h_z_nonneg analytic_approx
  have hi : ∀ i, norm_from_origin (E.ℛ.sieve_map_definition (b i) (q i) (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ E.Z * E.sc.T := fun i =>
    le_trans ((pow_le_pow_iff_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) h_z_nonneg two_ne_zero).mp
      (hc E hE m (q i) (b i) (is_bounded_element_bounded_integer_matrix_constructions i) (hF i) (hU i))) hZT
  have h_main_bound_3 : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q is_bounded_element_bounded_integer_matrix_constructions)) = norm_from_origin (E.product_construction_diophantine_approximation_main_10 b q is_bounded_element_bounded_integer_matrix_constructions) := by
    show norm_from_origin (E.S.res.field_map _) = _
    unfold additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.field_map
    exact (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ _ 0).2
  rw [h_main_bound_3]
  calc norm_from_origin (E.product_construction_diophantine_approximation_main_10 b q is_bounded_element_bounded_integer_matrix_constructions) ≤ ∑ i, norm_from_origin (E.ℛ.sieve_map_definition (b i) (q i) (is_bounded_element_bounded_integer_matrix_constructions i)) := finset_sum_norm_triangle _
    _ ≤ ∑ _i : ν, E.Z * E.sc.T := Finset.sum_le_sum fun i _ => hi i
    _ = Fintype.card ν * (E.Z * E.sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework

end
