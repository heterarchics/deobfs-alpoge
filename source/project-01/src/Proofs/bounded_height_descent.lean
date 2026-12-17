import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data
open bounded_height_framework_2.E (integer_valued_function realizes_L exists_nonvanishing_homogeneous transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth (primrec_fst_of_tuple nontrivial_weight_pair)
open bounded_height_framework_2.G (partition_block dimension_parameters)

variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem bounded_height_estimate (hR : all_carry_structures_hold) (hF : all_frame_structures_hold) {a : main_data_bundle K dep τ} (hK : K.parameter_constraints_scaled_element_existence)
    (V : a.auxiliary_structure_auxiliary_submodule_constructions) {g : exists_renaming_subgroup} {z : ι → K.C → ℤ} {s t : partition_block dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : exists_nonvanishing_homogeneous (transformed_process g a.F) (primrec_fst_of_tuple (lift_z_with_pair K dep z) a.F) K.π) :
    K.circuit_decomposition_def a.F (evaluate_z_on_dep K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.scaled_lambda 52)
      90 1 := by
  obtain ⟨h₀, -, -, pullback_pos_def_instance, -⟩ := (hF K).2 dep z 0
  rw [h₀, zero_add] at pullback_pos_def_instance
  have h_y_bound_3 : exists_nonvanishing_homogeneous (transformed_process g a.F) (primrec_fst_of_tuple (lift_z_with_pair K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have h₁ := (hR K hK a.F (K.row_at_label (dimension_parameters dep))).carry a.F (lift_z_with_pair K dep z) (evaluate_z_on_dep K dep z) g
    (G.wt dep s t) (V.x s t) (K.scaled_lambda 60) 99 1 1 a.indexed_family_indep.1 h_y_bound_3 pullback_pos_def_instance (V.rep s t hst).2.1
  have h₂ := (hR K hK a.F (evaluate_z_on_dep K dep z)).mono _ _ _ _ _ 90 _ 1 h₁
    (hK.w_antitone (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₂

private theorem step_descent_estimate (hS : approximation_step_property_sieve_bilinear_intersection_axioms) {a : main_data_bundle K dep τ} (hK : K.parameter_constraints_scaled_element_existence)
    (h_intro_139 : monomial_kind K dep τ) (V : a.auxiliary_structure_auxiliary_submodule_constructions) {g : exists_renaming_subgroup} {z : ι → K.C → ℤ} {s t : partition_block dep → ℝ≥0} (l : ℤ)
    (hw : nontrivial_weight_pair s t)
    (h : K.circuit_decomposition_def a.F (evaluate_z_on_dep K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t)
      ((1 : ℕ) * K.scaled_lambda 52) 90 1) :
    a.growth_bounds_and_global_properties (A.act_on_subgroup g ((V.x s t).step l)) (construct_submodule_family K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK h_intro_139 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem public_result_37 : implication_chain_g_sieve_bilinear_intersection_axioms := by
  intro hR hF hP hS hO A n ι _ _ K dep τ a hK h_intro_139 V
  have indicator_weighted_sum_circuit_complexity_encoding : ∀ (g : exists_renaming_subgroup) z s t (l : ℤ), nontrivial_weight_pair s t →
      exists_nonvanishing_homogeneous (transformed_process g a.F) (primrec_fst_of_tuple (lift_z_with_pair K dep z) a.F) K.π →
      a.growth_bounds_and_global_properties (A.act_on_subgroup g ((V.x s t).step l)) (construct_submodule_family K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.growth_bounds_and_global_properties (A.act_on_subgroup g ((V.x s t).step l)) (construct_submodule_family K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := bounded_height_estimate hR hF hK V hw.1 hoff
    refine ⟨step_descent_estimate hS hK h_intro_139 V l hw hrp, fun hle => step_descent_estimate hS hK h_intro_139 V l hw ?_⟩
    exact hP K hK a.F z 0 s t _ _ _ _ _ (fun β => Or.inl (hle β)) hrp
  have hadm : ∀ x, a.density_condition_good_points_density x → coefficient_growth_bound_sieve_bilinear_intersection_axioms K a.q a.matrix_weighted_bound_property 2 x.y := fun x hx l I =>
    (hx.1 l I).trans (by gcongr; norm_num)
  refine ⟨indicator_weighted_sum_circuit_complexity_encoding, fun x hx => ⟨(indicator_weighted_sum_circuit_complexity_encoding (a.mv x.y) x.y x.s x.t _ hx.2 (a.twisted_step_bound x.y (hadm x hx))).1,
    ?_⟩⟩
  have hrp := bounded_height_estimate hR hF hK V hx.2.1 (a.twisted_step_bound x.y (hadm x hx))
  have h_ball_bound := V.shift_join x.s x.t x.β
  have hb : |((V.tag_of x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.scaled_lambda 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [h_ball_bound.1, h_ball_bound.2]
  have h₁ := hS a hK h_intro_139 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.scaled_lambda 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]
    field_simp [hK.lam_pos_parameter_bounds_inequalities.ne', (hK.q_pow_pos 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.q_pow_pos 4) (hK.q_pow_monotone (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.scaled_lambda 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK h_intro_139 _ (V.val x) _ (V.submodule_family_from_aux x) _ _ _ _ h₁).1 hle le_rfl

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
