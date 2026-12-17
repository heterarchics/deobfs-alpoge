module
public import Proofs.lattice_search_constructions
public import Proofs.field_isometry_condition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace lattice_search_data

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p}

def corner_distance_structure (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S) (u : 𝓞 L) (x : w.W.M.F) : Prop :=
  ∃ V₀ : product_finite_type → 𝓞 L, Loc V₀ ∧ probability_x (fun o => V₀ o ≠ D.theta_automorphic_forms.V none o + u * D.theta_automorphic_forms.V (some (.inr ())) o) ≤ sc.τ / 4 ∧
    w.good_reduction_element sc D.theta_automorphic_forms.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.theta_automorphic_forms.U γ)) x

def swapped_covering_condition (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S) (x : w.W.M.F) : Prop :=
  w.good_reduction_element sc (D.theta_automorphic_forms.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.theta_automorphic_forms.τ) (some (.inr ()), D.theta_automorphic_forms.τ)) D.theta_automorphic_forms.V x

end lattice_search_data

structure main_construction_data_lattice_approximation_and_height_bounds (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] (N : ℕ) [NeZero N]
    (reindexed_Q : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (C : Type) [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt}
    {p : place_type_measure_minkowski_constructions L} (S : dense_embedding_data w.tomasking_structure cp p) where
  D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S
  E : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S
  X_eq : E.theta_automorphic_forms.X = D.theta_automorphic_forms.X
  Y_apply : E.Y = D.Y
  theta_level_eq : E.theta_automorphic_forms.T₀ = D.theta_automorphic_forms.T₀
  term_yvutsn : E.ul = D.ul
  c0_eq : E.c₀ = D.c₀
  consistency_eq_beta : D.theta_automorphic_forms.scaled_power_matrix = g.β
  consistency_mask_eq : E.theta_automorphic_forms.scaled_power_matrix = g.β
  b : ℕ
  b' : ℕ
  node : ∀ a : 𝓞 L, ∃ s : algebraic_closure_zmod p.1.P,
    s ^ ((p.1.P : ℕ) ^ b) = p.1.ι (D.theta_automorphic_forms.τ • a) ∧ s ^ ((p.1.P : ℕ) ^ b') = p.1.ι (E.theta_automorphic_forms.τ • a)
  wide : max (((p.1.P : ℕ) : ℝ) ^ b * D.hi) (((p.1.P : ℕ) : ℝ) ^ b' * E.hi) ≤
    Fintype.card C / 2 * min (((p.1.P : ℕ) : ℝ) ^ b * D.lo) (((p.1.P : ℕ) : ℝ) ^ b' * E.lo)
  reduced_matrix_construction : ((p.1.P : ℕ) : ℝ) ^ b * D.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ b' * E.lo) ∨
    ((p.1.P : ℕ) : ℝ) ^ b' * E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ b * D.lo)
  xs : C → w.W.M.F
  witt_congruence_2 : ∀ v, D.corner_distance_structure (D.ul v) (xs v)
  us : C → w.W.M.F
  witt_congruence_pair : ∀ v, E.corner_distance_structure (D.ul v) (us v)
  eval_eq_at_base_valuation_bounds_existence_2 : ∀ v, norm_from_origin (S.residual_map (xs v)) = norm_from_origin (S.residual_map (xs D.c₀))
  eval_eq_at_base_valuation_bounds_existence_3 : ∀ v, norm_from_origin (S.residual_map (us v)) = norm_from_origin (S.residual_map (us D.c₀))
  invariant_x : ∀ v, inner_product_form (S.residual_map (xs v)) (S.residual_map (us v)) = inner_product_form (S.residual_map (xs D.c₀)) (S.residual_map (us D.c₀))
  u' : w.W.M.F
  swapped_valuation_cond : E.swapped_covering_condition u'
  v₁ : C
  lattice_height_bound : ℝ
  nonneg_7 : 0 ≤ lattice_height_bound
  h_inner_product_bound : inner_product_form (S.residual_map (us v₁)) (E.field_access E.theta_automorphic_forms.X) ≤ E.def_height_bounds_and_constructions_5 + lattice_height_bound
  w_field_2 : w.W.M.F
  param_b_n_k_product : w.W.M.F
  field_surj_onto_4 : additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto w.tomasking_structure (kernel_quotient_path_construction w.W D.theta_automorphic_forms.X)
  h_surj_onto : additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto w.tomasking_structure w_field_2
  surj_onto_kernel : additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto w.tomasking_structure (kernel_quotient_path_construction w.W D.Y)
  field_surj_onto_2 : additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto w.tomasking_structure param_b_n_k_product
  orthogonality : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (kernel_quotient_path_construction w.W D.theta_automorphic_forms.X) w_field_2
  h_orthogonal_9 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (kernel_quotient_path_construction w.W D.Y) param_b_n_k_product
  is_orthogonal_all : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction w.W D.theta_automorphic_forms.X) w_field_2 (xs D.c₀)
  is_orthogonal : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction w.W D.theta_automorphic_forms.X) w_field_2 u'
  is_orthogonal_all_levels : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction w.W D.Y) param_b_n_k_product (xs D.c₀)
  h_orthogonal_levels_2 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction w.W D.Y) param_b_n_k_product u'
  field_height_bound : inner_product_form (xs D.c₀) (kernel_quotient_path_construction w.W D.theta_automorphic_forms.X) ≤ D.base_sum_none + lattice_height_bound
  inner_prod_bound_3 : inner_product_form (xs D.c₀) (kernel_quotient_path_construction w.W D.Y) ≤ D.def_height_bounds_and_constructions_5 + lattice_height_bound
  inner_product_bound_9 : inner_product_form u' (kernel_quotient_path_construction w.W D.theta_automorphic_forms.X) ≤ E.def_height_bounds_and_constructions_5 + lattice_height_bound
  h_inner_product_bound_4 : inner_product_form u' (kernel_quotient_path_construction w.W D.Y) ≤ E.base_sum_none + lattice_height_bound
  diff_squared_evals_bound : |norm_from_origin (S.residual_map u') ^ 2 - norm_from_origin (S.residual_map (us D.c₀)) ^ 2| ≤ lattice_height_bound
  combined_structural_conditions_analytic_coordinate_subalgebra : ℝ
  h_structural_cond : 1 ≤ combined_structural_conditions_analytic_coordinate_subalgebra
  times_exp_le_beta_T_sq : D.hi ≤ g.β * combined_structural_conditions_analytic_coordinate_subalgebra ∧ E.hi ≤ g.β * combined_structural_conditions_analytic_coordinate_subalgebra
  height_product_bound_2 : ((p.1.P : ℕ) : ℝ) ^ b * D.hi ≤ g.β * combined_structural_conditions_analytic_coordinate_subalgebra ∧ ((p.1.P : ℕ) : ℝ) ^ b' * E.hi ≤ g.β * combined_structural_conditions_analytic_coordinate_subalgebra
  pow_le : ((p.1.P : ℕ) : ℝ) ^ b ≤ combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 ∧ ((p.1.P : ℕ) : ℝ) ^ b' ≤ combined_structural_conditions_analytic_coordinate_subalgebra ^ 3
  ball_bounds : norm_from_origin (S.residual_map (xs D.c₀)) ^ 2 ≤ combined_structural_conditions_analytic_coordinate_subalgebra ∧ norm_from_origin (S.residual_map (us D.c₀)) ^ 2 ≤ combined_structural_conditions_analytic_coordinate_subalgebra ∧ norm_from_origin (S.residual_map u') ^ 2 ≤ combined_structural_conditions_analytic_coordinate_subalgebra
  eta_bound_6 : g.η⁻¹ ≤ combined_structural_conditions_analytic_coordinate_subalgebra
  eta_le_s_neg_three : g.η ≤ 1
  field_power_bound : D.extended_sum_with_sigma ≤ combined_structural_conditions_analytic_coordinate_subalgebra ∧ D.def_height_bounds_and_constructions_5 ≤ combined_structural_conditions_analytic_coordinate_subalgebra ∧ D.base_sum_none ≤ combined_structural_conditions_analytic_coordinate_subalgebra ∧ E.extended_sum_with_sigma ≤ combined_structural_conditions_analytic_coordinate_subalgebra ∧ E.def_height_bounds_and_constructions_5 ≤ combined_structural_conditions_analytic_coordinate_subalgebra ∧ E.base_sum_none ≤ combined_structural_conditions_analytic_coordinate_subalgebra
  h_sc_le_threshold : combined_structural_conditions_analytic_coordinate_subalgebra ≤ sc.T ^ ((1 : ℝ) / 10)
  F_d_equals_f0 : norm_from_origin (S.field_access D.theta_automorphic_forms.X) ^ 2 ≤ combined_structural_conditions_analytic_coordinate_subalgebra ∧ norm_from_origin (S.field_access D.Y) ^ 2 ≤ combined_structural_conditions_analytic_coordinate_subalgebra

end spectral_character_approximation.lattice_approximation_and_height_bounds
