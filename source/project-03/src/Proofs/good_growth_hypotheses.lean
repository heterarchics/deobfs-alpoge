module
public import Proofs.nonvanishing_height_scheme
public import Proofs.cone_lift_height
public import Proofs.determinant_transfer_identity

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open bounded_height_framework.V.algebraic_independence_bounding simultaneous_vanishing_lift

structure good_growth_structure_admissible_structure_main_existence (M₁ : ℕ → ℕ) (M₂ M₃ : ℕ → ℕ → ℕ) (G : ℕ → ℕ) : Prop where
  iterated_exp_properties_hold : combined_conclusion_height_bound_roth_theorem G
  pull_zero : flatness_divisibility G
  sections : growth_bound_G_of_sum G
  gauss_norm : V.height_bound_framework_2.shift_difference_property G
  cones : modulus_growth_condition_admissible_structure_main_existence G M₁
  frames : uniform_height_bound_gte2 M₂ fun g n M d => G (g + n + M) * d
  separates : shifted_kernel_sum_bounds M₃
  harmonic : height_bound_property_admissible_structure_main_existence_2 M₃ G
  vanishing_gradient_submodule : determinant_nonvanishing_height M₃ G

structure main_theorem_structure_entropy_axioms_and_sumset_bounds : Prop where
  f_is_additive : growth_hierarchy_axioms_algebraic_independence_bounding
  diagonal : genus2_frame_multiplicativity_gaussian_theta_transformations_3
  invertible : symmetric_matrix_nonsingular_combination
  volume : lift_implies_target
  form : determinant_span_membership
  height_nonvanishing : height_bound_nonvanishing_lemmas
  point : inner_product_norm
  chain : derivation_frobenius_formula
  minor : prime_ideal_derivations
  truncation_submodule : frobenius_formula_implies_valuation_ring_extension
  galois_interpolation_main : valuation_subring_divisibility
  triple_from_pair : etale_lift_valuation_closing
  projection : transcendence_cone_existence
  levelZero : fourth_implication
  sections : implies_cone_lift_height_bound
  kernel : valuation_subring_approximation_4
  gauss_norm : polynomial_homogenization_lift
  build_monic_poly : lift_preserves_independence_bound
  step : main_log_height_bound
  all : lift_preserves_discriminant_bound
  evaluation : transfer_identity_admissible_structure_main_existence
  derivation_transfer_property_public : derivation_transfer_property
  reduce_to_single_pivot : polynomial_approximation_vanishing
  shape : sum_distributivity_frobenius
  change : joint_coordinate_properties
  flat : derivation_implies_coordinate_property_admissible_structure_main_existence_2
  rank : coordinate_property_P0_and_P
  patch_matrix_derivations : char_zero_construction
  roots : weighted_homogeneous_quotient_lift
  positivity : combined_threshold_property
  degree_plus_one_le_val_plus_bound : lift_preserves_existence_root
  sized : lift_preserves_admissible_structure_main_existence_3
  inductive_box_twist_len_property : commutativity_under_representation_2
  frame_derivation_id : lift_preserves_bounded_module
  std_index_map : lift_preserves_multiplicative_bound
  complex : dual_number_derivation_2
  points : weighted_homogeneous_main_theorem
  top : degree_height_monotonicity

def to_fin_n (M₁ : ℕ → ℕ) (M₂ M₃ : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  let N := aux_bound_g_n (max g 2) n
  M₁ (max g 2) * (M₂ (max g 2) N * M₃ (max g 2) N * M₃ (max g 2) (bounding_function_admissible_structure_main_existence (max g 2) N))

theorem iterated_degree_bound_under_good_growth (S : main_theorem_structure_entropy_axioms_and_sumset_bounds) {M₁ : ℕ → ℕ} {M₂ M₃ : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G)
    (h : lift_chain_structure G (good_growth_structure_admissible_structure_main_existence M₁ M₂ M₃)) :
    height_bound_property_admissible_structure_main_existence_3 (to_fin_n M₁ M₂ M₃) fun g n M d => iterated_99_composition^[6] G (g + n + M + d) := by
  have good : ∀ i, good_function_structure_probabilistic_independence_bounds (iterated_99_composition^[i] G) := fun i => by
    induction i with
    | zero => exact hG
    | succ i ih => rw [Function.iterate_succ_apply']; exact (S.f_is_additive _ ih).2.2.1
  have J : ∀ i j, level_relation 1 (iterated_99_composition^[i] G) (iterated_99_composition^[1 + j + i] G) := fun i j => by
    rw [Function.iterate_add_apply]; exact (S.f_is_additive _ (good i)).2.2.2.2.2.2.2.2.2.1 1 j
  have L : ∀ i j, Lift (iterated_99_composition^[i] G) (iterated_99_composition^[1 + j + i] G) := fun i j =>
    ((S.f_is_additive _ (good i)).2.2.2.2.2.2.2.2.2.2 0 _ (J i j)).1
  have I : ∀ i, good_growth_structure_admissible_structure_main_existence M₁ M₂ M₃ (iterated_99_composition^[i] G) := fun i =>
    h _ (by simpa using ((S.f_is_additive _ hG).2.2.2.2.2.2.2.2.2.1 0 i).2)
  have A : ∀ i, group_hypotheses_conjunction (iterated_99_composition^[i] G) := fun i => ⟨(I i).iterated_exp_properties_hold.1, (I i).iterated_exp_properties_hold.2.1, (I i).iterated_exp_properties_hold.2.2.1⟩
  have zero := S.levelZero (S.triple_from_pair (S.truncation_submodule S.chain) S.galois_interpolation_main) _ _ (L 1 0) (I 1).iterated_exp_properties_hold (I 1).sections
    (S.projection S.minor _ _ (J 0 0) (I 0).iterated_exp_properties_hold)
  have point := S.point _ _ (L 2 0) (S.volume _ _ (L 0 1)) (S.height_nonvanishing _ _ (L 1 0) (S.form S.invertible _ _ (L 0 0)))
  have step := S.step _ _ (L 3 0) (I 3).iterated_exp_properties_hold point (S.kernel (S.sections S.chain) _ _ (L 2 0) (I 2).iterated_exp_properties_hold zero)
    (S.gauss_norm _ _ (L 0 2) (I 0).iterated_exp_properties_hold (I 0).gauss_norm) (S.build_monic_poly _ _ (L 0 2) (I 0).iterated_exp_properties_hold)
  have std_index_map := S.std_index_map S.patch_matrix_derivations (main_result_admissible_structure_main_existence_2 (S.reduce_to_single_pivot S.evaluation) (S.shape S.evaluation) S.change
    (S.flat S.derivation_transfer_property_public) S.rank) S.roots _ _ (L 1 3) (A 1) (S.frame_derivation_id _ _ (L 0 0) (A 0) (I 0).pull_zero)
  have points := S.points S.complex _ _ _ _ _ (L 1 3) (I 1).frames (I 1).vanishing_gradient_submodule
    (S.positivity _ _ _ (L 0 0) (I 0).separates (I 0).harmonic (I 0).vanishing_gradient_submodule)
  exact S.top S.diagonal S.inductive_box_twist_len_property _ _ _ _ (L 5 0) (fun g n hg => Nat.mul_pos (Nat.mul_pos ((I 0).frames g hg n).1
    ((I 0).separates g n hg).1) ((I 0).separates g _ hg).1) (I 5).cones (S.degree_plus_one_le_val_plus_bound _ _ (L 0 4)) (S.sized _ _ (L 0 4))
    std_index_map points (S.all _ _ (J 4 0) step)

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
