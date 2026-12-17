module

public import Proofs.p_adic_ball_approx
public import Proofs.rank_invariant_group_action

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
open normed_smul_metric_space katet_metric_space Module
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {G : modular_function_space W j} (T : ultraproduct_structure_probabilistic_independence_bounds (chosen_scalar_action_map W j) (mf_truncation G))

def low_level_map_evaluation_maps_and_complement_decomposition_2 (term_index_type : Submodule (ZMod p) (finsupp_zmod_p p)) : T.N.F := T.low (choose_good_lift G term_index_type)
def degree_shifted_map (d₀ : ℕ) (term_index_type : Submodule (ZMod p) (finsupp_zmod_p p)) : T.N.F := T.full_step_window_sub.to_module_map (choose_good_lift G term_index_type d₀)
def evaluation_map_with_params (D : dense_data_structure W) (η l : ℝ) (d₀ : ℕ) : T.N.F := T.full_step_window_sub.to_module_map (diagonal_plus_convolution_lift D η l (1 : transfer_structure_congruence p j) d₀)

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {term_index_type h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)} {d₀ : ℕ}
include h hG

private theorem compatibility_and_limit_property (d₀ : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (degree_shifted_map T d₀ (supported_submodule_probabilistic_independence_bounds_2 p d₀)) (evaluation_map_with_params T D η l d₀) ∧
    (∀ u, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (canonical_lift G d₀) (diagonal_plus_convolution_lift D η l (1 : transfer_structure_congruence p j) d₀) u →
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (degree_shifted_map T d₀ (supported_submodule_probabilistic_independence_bounds_2 p d₀)) (evaluation_map_with_params T D η l d₀) (T.full_step_window_sub.to_module_map u)) ∧
    ∀ x, good_sequence_properties (mf_truncation G) x → (∀ᶠ d in atTop, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (canonical_lift G d₀) (diagonal_plus_convolution_lift D η l (1 : transfer_structure_congruence p j) d₀) (x d)) →
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (degree_shifted_map T d₀ (supported_submodule_probabilistic_independence_bounds_2 p d₀)) (evaluation_map_with_params T D η l d₀) (T.low x) :=
  T.constant_preserves_relation (main_construction_properties_probabilistic_independence_bounds_2 h hG (one_subfield_membership_stabilized d₀)).1 ((eventually_ge_atTop d₀).mono fun _ hd =>
    bot_eq_x h hG ▸ dual_Y_covers_X_f h hG bot_le hd)
theorem complement_decomposition_direct_sum (d₀ : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (degree_shifted_map T d₀ (supported_submodule_probabilistic_independence_bounds_2 p d₀)) (evaluation_map_with_params T D η l d₀) := (compatibility_and_limit_property T h hG d₀).1
theorem complement_le_main_subspace (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (degree_shifted_map T d₀ (supported_submodule_probabilistic_independence_bounds_2 p d₀)) (evaluation_map_with_params T D η l d₀) (degree_shifted_map T d₀ term_index_type) :=
  (compatibility_and_limit_property T h hG d₀).2.1 _ (dual_Y_covers_X_f h hG hB le_rfl)
theorem complement_le_projection (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (degree_shifted_map T d₀ (supported_submodule_probabilistic_independence_bounds_2 p d₀)) (evaluation_map_with_params T D η l d₀) (low_level_map_evaluation_maps_and_complement_decomposition_2 T term_index_type) :=
  (compatibility_and_limit_property T h hG d₀).2.2 _ (weight_function_monomial_basis_property h hG hB) ((eventually_ge_atTop d₀).mono fun _ hd => dual_Y_covers_X_f h hG hB hd)
private theorem f_h_orthogonality_nonzero_coeff (d₀ : ℕ) : evaluation_map_with_params T D η l d₀ ⊞₂ degree_shifted_map T d₀ (supported_submodule_probabilistic_independence_bounds_2 p d₀) = 0 := (add2_comm _ _).trans (complement_decomposition_direct_sum T h hG d₀)
private theorem complement_membership_implies_orthogonality {x : T.N.F} (k : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (degree_shifted_map T d₀ (supported_submodule_probabilistic_independence_bounds_2 p d₀)) (evaluation_map_with_params T D η l d₀) x) :
    normed_smul_metric_space.sieve_parameter_conditions (evaluation_map_with_params T D η l d₀) (degree_shifted_map T d₀ (supported_submodule_probabilistic_independence_bounds_2 p d₀)) x := normed_smul_metric_space.sieve_parameter_conditions.symm (((complement_decomposition_direct_sum T h hG d₀).step_decomposition_iff _).1 k)

theorem linear_map_decomposition_identity (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) :
    T.full_step_window_sub.to_module_map (choose_good_lift G term_index_type d₀ ⊞₂ diagonal_plus_convolution_lift D η l (1 : transfer_structure_congruence p j) d₀) = degree_shifted_map T d₀ term_index_type ⊞₂ evaluation_map_with_params T D η l d₀ :=
  (T.additive_norm_implies_isometry ((eventually_ge_atTop d₀).mono fun _ hd => bot_eq_x h hG ▸ measure_additivity_with_correction h hG bot_le hB hd)).2
theorem linear_map_kernel_decomposition {φ : witt_vector_height_bounds p} (hφ : is_nonzero_vanishing_eventually p φ) (hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.full_step_window_sub.to_module_map (eventually_vanishing_lift D η l G φ) = degree_shifted_map T d₀ (LinearMap.ker φ ⊓ supported_submodule_probabilistic_independence_bounds_2 p d₀) ⊞₂ evaluation_map_with_params T D η l d₀ := by
  rw [full_functional_equals_truncation h hG hφ hd, kernel_constrained_lift, linear_map_decomposition_identity T h hG inf_le_right]

theorem projection_of_bottom_is_zero_evaluation_maps_and_complement_decomposition_2 : low_level_map_evaluation_maps_and_complement_decomposition_2 T ⊥ = 0 := by
  rw [low_level_map_evaluation_maps_and_complement_decomposition_2, show choose_good_lift G ⊥ = mf_truncation G from funext fun _ => bot_eq_x h hG, T.low_of_V_is_zero]
theorem projection_of_B_has_zero_complement (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) : (low_level_map_evaluation_maps_and_complement_decomposition_2 T term_index_type).step_mean = 0 :=
  T.eventually_constant_limit (weight_function_monomial_basis_property h hG hB) ((eventually_ge_atTop d₀).mono fun d hd => by
    rw [← bot_eq_x h hG, (properties_triple h hG (hB.trans (p_adic_ball_monotone hd))).1.step_mean, (properties_triple h hG bot_le).1.step_mean, sub_zero])
theorem projection_distance_squared_formula (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) : dist (low_level_map_evaluation_maps_and_complement_decomposition_2 T term_index_type) (low_level_map_evaluation_maps_and_complement_decomposition_2 T h_cartan_matrix) ^ 2 = submodule_distance_sq term_index_type h_cartan_matrix := by
  rw [low_level_map_evaluation_maps_and_complement_decomposition_2, low_level_map_evaluation_maps_and_complement_decomposition_2, T.quotient_distance_formula (weight_function_monomial_basis_property h hG hB) (weight_function_monomial_basis_property h hG hB') ((eventually_ge_atTop d₀).mono fun d hd =>
    ⟨weight_function_additive_on_join h hG (hB.trans (p_adic_ball_monotone hd)) (hB'.trans (p_adic_ball_monotone hd)),
      distance_formula_evaluation_maps_and_complement_decomposition h hG (hB.trans (p_adic_ball_monotone hd)) (hB'.trans (p_adic_ball_monotone hd))⟩), Real.sq_sqrt (distance_sq_nonneg hB hB')]
theorem orthogonal_projections_inner_product_zero (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (and_subspace_intersection_trivial : term_index_type ⊓ h_cartan_matrix = ⊥) : inner_product_form (low_level_map_evaluation_maps_and_complement_decomposition_2 T term_index_type) (low_level_map_evaluation_maps_and_complement_decomposition_2 T h_cartan_matrix) = 0 := by
  rw [inner_product_form, norm_from_origin, norm_from_origin, ← projection_of_bottom_is_zero_evaluation_maps_and_complement_decomposition_2 T h hG, projection_distance_squared_formula T h hG hB bot_le, projection_distance_squared_formula T h hG hB' bot_le, projection_distance_squared_formula T h hG hB hB']
  rw [submodule_distance_sq, submodule_distance_sq, submodule_distance_sq, and_subspace_intersection_trivial, inf_bot_eq, inf_bot_eq, finrank_bot]
  ring
theorem projection_of_join_equals_direct_sum (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (and_subspace_intersection_trivial : term_index_type ⊓ h_cartan_matrix = ⊥) :
    low_level_map_evaluation_maps_and_complement_decomposition_2 T term_index_type ⊞₂ low_level_map_evaluation_maps_and_complement_decomposition_2 T h_cartan_matrix = low_level_map_evaluation_maps_and_complement_decomposition_2 T (term_index_type ⊔ h_cartan_matrix) :=
  T.low_additive_on_V (weight_function_monomial_basis_property h hG hB) (weight_function_monomial_basis_property h hG hB') (weight_function_monomial_basis_property h hG (sup_le hB hB'))
    ((eventually_ge_atTop d₀).mono fun d hd => ⟨weight_function_additive_on_join h hG (hB.trans (p_adic_ball_monotone hd)) (hB'.trans (p_adic_ball_monotone hd)), by
      rw [(pair_formula_and_meet_join h hG (hB.trans (p_adic_ball_monotone hd)) (hB'.trans (p_adic_ball_monotone hd))).2, and_subspace_intersection_trivial, bot_eq_x h hG]⟩)

theorem projection_complement_join_identity (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (and_subspace_intersection_trivial : term_index_type ⊓ h_cartan_matrix = ⊥) :
    low_level_map_evaluation_maps_and_complement_decomposition_2 T term_index_type ⊞₂ degree_shifted_map T d₀ h_cartan_matrix = degree_shifted_map T d₀ (term_index_type ⊔ h_cartan_matrix) := by
  have ev := (eventually_ge_atTop d₀).mono fun d hd => filter_decomposition_additivity h hG hB hB' and_subspace_intersection_trivial hd
  have e := ev.mono fun _ hd => hd.1.symm
  rw [low_level_map_evaluation_maps_and_complement_decomposition_2, degree_shifted_map, T.low_adds_constant (weight_function_monomial_basis_property h hG hB) ((shifted_sequence_vanishing _ _).congr e) (ev.mono fun _ hd => hd.2), degree_shifted_map, T.homogeneous_system_logHeight_bound,
    T.low_respects_eventual_equality (shifted_sequence_vanishing _ _) e]
theorem complement_plus_main_direct_sum_full (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (and_subspace_intersection_trivial : term_index_type ⊓ h_cartan_matrix = ⊥) (sup : term_index_type ⊔ h_cartan_matrix = supported_submodule_probabilistic_independence_bounds_2 p d₀) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (low_level_map_evaluation_maps_and_complement_decomposition_2 T term_index_type) (degree_shifted_map T d₀ h_cartan_matrix ⊞₂ evaluation_map_with_params T D η l d₀) := by
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, ← normed_smul_metric_space.sieve_parameter_conditions.shift_assoc (f_h_orthogonality_nonzero_coeff T h hG d₀) (complement_membership_implies_orthogonality T h hG (complement_le_projection T h hG hB))
    (complement_membership_implies_orthogonality T h hG (complement_le_main_subspace T h hG hB')), projection_complement_join_identity T h hG hB hB' and_subspace_intersection_trivial, sup]
  exact complement_decomposition_direct_sum T h hG d₀
theorem inner_product_nonnegativity_evaluation_maps_and_complement_decomposition (hB : term_index_type ≤ h_cartan_matrix) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) :
    0 ≤ inner_product_form (low_level_map_evaluation_maps_and_complement_decomposition_2 T term_index_type) (degree_shifted_map T d₀ h_cartan_matrix ⊞₂ evaluation_map_with_params T D η l d₀) := by
  rw [← linear_map_decomposition_identity T h hG hB']
  refine T.inner_product_inequality_limit_limit_map_properties_2 (weight_function_monomial_basis_property h hG (hB.trans hB')) _ ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  rw [← bot_eq_x h hG, measure_vanishes_under_ordering h hG hB hB' hd, measure_vanishes_under_ordering h hG bot_le hB' hd, sub_zero]

private theorem projection_distance_and_linear_map_identity (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) :
    dist (degree_shifted_map T d₀ term_index_type) (degree_shifted_map T d₀ h_cartan_matrix) = dist (choose_good_lift G term_index_type d₀) (choose_good_lift G h_cartan_matrix d₀) ∧
      T.full_step_window_sub.to_module_map (choose_good_lift G term_index_type d₀ ⊞₂ choose_good_lift G h_cartan_matrix d₀) = degree_shifted_map T d₀ term_index_type ⊞₂ degree_shifted_map T d₀ h_cartan_matrix :=
  T.additive_norm_implies_isometry ((eventually_ge_atTop d₀).mono fun _ hd => evaluation_additive_evaluation_maps_and_complement_decomposition h hG hB hB' hd)
theorem dist_sq_of_shifted_pairs (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) :
    dist (degree_shifted_map T d₀ term_index_type ⊞₂ evaluation_map_with_params T D η l d₀) (degree_shifted_map T d₀ h_cartan_matrix ⊞₂ evaluation_map_with_params T D η l d₀) ^ 2 = submodule_distance_sq term_index_type h_cartan_matrix := by
  rw [normed_smul_metric_space.sieve_parameter_conditions.shift_isometry (f_h_orthogonality_nonzero_coeff T h hG d₀) (complement_membership_implies_orthogonality T h hG (complement_le_main_subspace T h hG hB)) (complement_membership_implies_orthogonality T h hG (complement_le_main_subspace T h hG hB')),
    (projection_distance_and_linear_map_identity T h hG hB hB').1, distance_formula_evaluation_maps_and_complement_decomposition h hG hB hB', Real.sq_sqrt (distance_sq_nonneg hB hB')]
theorem orthogonality_of_shifted_pairs (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (sup : term_index_type ⊔ h_cartan_matrix = supported_submodule_probabilistic_independence_bounds_2 p d₀) :
    inner_product_form (degree_shifted_map T d₀ term_index_type ⊞₂ evaluation_map_with_params T D η l d₀) (degree_shifted_map T d₀ h_cartan_matrix ⊞₂ evaluation_map_with_params T D η l d₀) = 0 := by
  have : Module.Finite (ZMod p) term_index_type := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) h_cartan_matrix := Submodule.finiteDimensional_of_le hB'
  have dim := congrArg (Nat.cast : ℕ → ℝ) (Submodule.finrank_sup_add_finrank_inf_eq term_index_type h_cartan_matrix)
  have zero : degree_shifted_map T d₀ (supported_submodule_probabilistic_independence_bounds_2 p d₀) ⊞₂ evaluation_map_with_params T D η l d₀ = 0 := complement_decomposition_direct_sum T h hG d₀
  rw [sup, Nat.cast_add, Nat.cast_add] at dim
  rw [inner_product_form, norm_from_origin, norm_from_origin, ← zero, dist_sq_of_shifted_pairs T h hG hB le_rfl, dist_sq_of_shifted_pairs T h hG hB' le_rfl, dist_sq_of_shifted_pairs T h hG hB hB', submodule_distance_sq, submodule_distance_sq,
    submodule_distance_sq, inf_eq_left.2 hB, inf_eq_left.2 hB']
  linear_combination Real.log p * dim
theorem meet_join_decomposition_shifted (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) :
    (degree_shifted_map T d₀ term_index_type ⊞₂ evaluation_map_with_params T D η l d₀) ⊞₂ (degree_shifted_map T d₀ h_cartan_matrix ⊞₂ evaluation_map_with_params T D η l d₀) =
      T.full_step_window_sub.to_module_map (choose_good_lift G (term_index_type ⊔ h_cartan_matrix) d₀ ⊞₂ choose_good_lift G (term_index_type ⊓ h_cartan_matrix) d₀) ⊞₂ evaluation_map_with_params T D η l d₀ ⊞₂ evaluation_map_with_params T D η l d₀ := by
  have o := f_h_orthogonality_nonzero_coeff T h hG d₀
  have k := complement_membership_implies_orthogonality T h hG (complement_le_main_subspace T h hG hB)
  have k' := complement_membership_implies_orthogonality T h hG (complement_le_main_subspace T h hG hB')
  rw [← normed_smul_metric_space.sieve_parameter_conditions.shift_assoc o (k.box o (zero_mem_congruence_set o)) k', add2_comm _ (degree_shifted_map T d₀ h_cartan_matrix), ← normed_smul_metric_space.sieve_parameter_conditions.shift_assoc o k' k,
    add2_comm (degree_shifted_map T d₀ h_cartan_matrix), ← (projection_distance_and_linear_map_identity T h hG hB hB').2, (pair_formula_and_meet_join h hG hB hB').2]

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
