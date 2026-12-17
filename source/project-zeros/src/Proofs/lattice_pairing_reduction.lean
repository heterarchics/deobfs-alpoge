module

public import Proofs.height_function_structure
public import Proofs.field_isometry_condition
public import Proofs.bilinear_form_lipschitz_bounds
public import Proofs.bracket_convexity_bound
public import Proofs.bilinear_distance_bounds
public import Proofs.lattice_bilinear_reduction
public import Proofs.lattice_eval_orthogonal
public import Proofs.isometry_predicate_property
public import Proofs.prime_element_transform
public import Proofs.scaled_covering_element
public import Proofs.valuation_approximation_ineq
public import Proofs.nonneg_scaling_support
public import Proofs.kernel_equivariance_local
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.dense_embedding_data
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L}
  (S : dense_embedding_data h c p)

theorem pairing_vanishes_on_kernel_lattice_pairing_reduction {u u' y : h.W.M.F} (hu : field_galois_approximation.field_surj_onto h u) (hu' : field_galois_approximation.field_surj_onto h u') (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u')
    (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' y) (hy : y.step_mean = 0) : additive_combinatorics_sieve.negative_inner_sum S.pair_equiv_fin_mul u y = 0 := by
  have hu0 := field_galois_approximation.field_surj_onto.F_map_mean_zero hu
  have h_u_prime_ne_zero := field_galois_approximation.field_surj_onto.F_map_mean_zero hu'
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨x', hx', rfl⟩ := hu'
  have hl := S.line x x' hx hx' h_le_two_s_minus_t (S.base_point y) (S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound y y).2.1
  have choice_2_aI1_n1_le_k0_2T := (S.pair_equiv_fin_mul.inner_product_and_distance_inequality (h.W.F x) y).1
  have choice_a_n1_bound := (S.pair_equiv_fin_mul.inner_product_and_distance_inequality (h.W.F x') y).1
  rw [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hu0, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hy] at choice_2_aI1_n1_le_k0_2T
  rw [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve h_u_prime_ne_zero, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hy] at choice_a_n1_bound
  have transition_matrix_existence := (h_le_two_s_minus_t.step_partition_characterization y).1 hk
  rw [inner_symm_normed_cone_structure y, inner_symm_normed_cone_structure y] at transition_matrix_existence
  unfold additive_combinatorics_sieve.negative_inner_sum
  linarith

theorem map_preserves_pairing_lattice_pairing_reduction {u u' : h.W.M.F} (hu : field_galois_approximation.field_surj_onto h u) (hu' : field_galois_approximation.field_surj_onto h u') (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u') :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.residual_map u) (S.residual_map u') := by
  exact prime_element_transform_preservation.map_preserves_pairing_lattice_pairing_reduction S hu hu' h_le_two_s_minus_t

theorem map_preserves_kernel_and_addition {u u' y : h.W.M.F} (hu : field_galois_approximation.field_surj_onto h u) (hu' : field_galois_approximation.field_surj_onto h u') (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u')
    (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' y) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (S.residual_map u) (S.residual_map u') (S.residual_map y) ∧ inner_product_form (S.residual_map y) (S.residual_map u) = inner_product_form y u ∧
      S.residual_map (y ⊞₂ u) = S.residual_map y ⊞₂ S.residual_map u := by
  exact prime_element_transform_preservation.map_preserves_kernel_and_addition S hu hu' h_le_two_s_minus_t hk

theorem scaled_top_bottom_pairing (matrix_block_diagonal_support : partition_block) (t : ℝ≥0) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.residual_map (t • matrix_block_diagonal_support.top h.W)) (S.residual_map (t • matrix_block_diagonal_support.tag_negate h.W)) := by
  have hg : is_renaming_perm matrix_block_diagonal_support.g.1 := matrix_block_diagonal_support.g.2
  have hT : field_galois_approximation.field_surj_onto h (matrix_block_diagonal_support.top h.W) := by
    rw [partition_block.top_eq_g_smul (W := h.W)]
    have hp := kernel_quotient_valid (independent_family_measure.reindex_is_local matrix_block_diagonal_support.I)
    exact ⟨(path_x.F (Setoid.ker (coordinate_projection_probabilistic_independence_bounds matrix_block_diagonal_support.I))).move matrix_block_diagonal_support.g.1, hp.move hg, (h.W.action_commutes_with_embedding_admissible_group_action matrix_block_diagonal_support.g hp).symm⟩
  exact prime_element_transform_preservation.map_preserves_pairing_lattice_pairing_reduction S (field_galois_approximation.field_surj_onto.smul hT t) (field_galois_approximation.field_surj_onto.smul (field_galois_approximation.element_of_type_B_satisfies_property matrix_block_diagonal_support) t)
    ((partition_block.top_relation (W := h.W) matrix_block_diagonal_support).smul t)

theorem indexed_family_pairing {κ : Type} (s : Finset κ) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (I : κ → Finset pair_index_type_entropy_decomposition_determinant)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (t : κ → ℝ≥0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.residual_map (span_of_finset_pairwise s fun i => t i • (partition_block.mk g (I i)).top h.W))
      (S.residual_map (span_of_finset_pairwise s fun i => t i • (partition_block.mk g (I i)).tag_negate h.W)) := by
  classical
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : ∀ i ∈ s.toList, ∀ j ∈ s.toList, i ≠ j → Disjoint (I i) (I j) := fun i hi j hj hij =>
    hI i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hij
  have uniformizer_prop : ∀ J : Finset pair_index_type_entropy_decomposition_determinant, (path_x.F (rescaled_eta J)).is_admissible_path_admissible_path_inner_product := fun J => by
    have := kernel_quotient_valid (independent_family_measure.reindex_is_local J)
    rwa [ker_indicator_eq_partition] at this
  have hT : ∀ i ∈ s.toList, (additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.scale_nonneg (t i) (path_x.F (rescaled_eta (I i)))).is_admissible_path_admissible_path_inner_product ∧
      (additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.scale_nonneg (t i) (path_x.F (rescaled_eta (I i)))).is_valid_path (I i) := fun i _ =>
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.scale_nonneg_preserves_support (t i) (uniformizer_prop (I i)) (path_x.map_F_preserves_support le_rfl)
  have hN : ∀ i ∈ s.toList, (additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.scale_nonneg (t i) (path_x.transcendence_degree ⊤ (I i))).is_admissible_path_admissible_path_inner_product ∧
      (additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.scale_nonneg (t i) (path_x.transcendence_degree ⊤ (I i))).is_valid_path (I i) := fun i _ =>
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.scale_nonneg_preserves_support (t i) (top_level_finset_satisfies_property (I i)) (path_x.map_preserves_support_admissible_path_inner_product le_top)
  have subspace_family_trivial := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.prod_of_disjoint_supports h.W I s.toList _ hnd hdis hT
  have scaled_partial_sum_probabilistic_independence_bounds_3 := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.prod_of_disjoint_supports h.W I s.toList _ hnd hdis hN
  have eT : (span_of_finset_pairwise s fun i => t i • (partition_block.mk g (I i)).top h.W) =
      g • h.W.F (path_x.list_sum_admissible_path_inner_product (s.toList.map fun i => additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.scale_nonneg (t i) (path_x.F (rescaled_eta (I i))))) := by
    unfold span_of_finset_pairwise
    rw [show (fun i => t i • (partition_block.mk g (I i)).top h.W) =
        fun i => g • h.W.F (additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.scale_nonneg (t i) (path_x.F (rescaled_eta (I i)))) from
        funext fun i => additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.top_component_scale_eq h.W (t i) g (I i), additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.smul_foldr_distrib, subspace_family_trivial.2.2]
  have denominator_bound_bound_expression_positivity : (span_of_finset_pairwise s fun i => t i • (partition_block.mk g (I i)).tag_negate h.W) =
      g • h.W.F (path_x.list_sum_admissible_path_inner_product (s.toList.map fun i => additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.scale_nonneg (t i) (path_x.transcendence_degree ⊤ (I i)))) := by
    unfold span_of_finset_pairwise
    rw [show (fun i => t i • (partition_block.mk g (I i)).tag_negate h.W) =
        fun i => g • h.W.F (additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.scale_nonneg (t i) (path_x.transcendence_degree ⊤ (I i))) from
        funext fun i => additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.bottom_component_scale_eq h.W (t i) g (I i), additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.smul_foldr_distrib, scaled_partial_sum_probabilistic_independence_bounds_3.2.2]
  have hg : is_renaming_perm g.1 := g.2
  have prime_ideal : field_galois_approximation.field_surj_onto h (span_of_finset_pairwise s fun i => t i • (partition_block.mk g (I i)).top h.W) := by
    rw [eT]
    exact ⟨_, subspace_family_trivial.1.move hg, (h.W.action_commutes_with_embedding_admissible_group_action g subspace_family_trivial.1).symm⟩
  have transform_neg_I_smul_composition : field_galois_approximation.field_surj_onto h (span_of_finset_pairwise s fun i => t i • (partition_block.mk g (I i)).tag_negate h.W) := by
    rw [denominator_bound_bound_expression_positivity]
    exact ⟨_, scaled_partial_sum_probabilistic_independence_bounds_3.1.move hg, (h.W.action_commutes_with_embedding_admissible_group_action g scaled_partial_sum_probabilistic_independence_bounds_3.1).symm⟩
  have hO : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (span_of_finset_pairwise s fun i => t i • (partition_block.mk g (I i)).top h.W)
      (span_of_finset_pairwise s fun i => t i • (partition_block.mk g (I i)).tag_negate h.W) := by
    rw [eT, denominator_bound_bound_expression_positivity]
    unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair
    simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    rw [← admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action, additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.orthogonal_products_vanish h.W I s.toList _ _ hnd hdis hT hN
      (fun i _ => additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure.nonneg_scaling_orthogonality.top_bottom_orthogonality h.W (t i) (I i)), admissible_structure_entropy_decomposition_determinant.action_fixes_zero]
  exact prime_element_transform_preservation.map_preserves_pairing_lattice_pairing_reduction S prime_ideal transform_neg_I_smul_composition hO

theorem independent_pairing_decomposition {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (shifted_pair Z Z')) :
    S.field_access (shifted_pair Z Z') = S.field_access Z ⊞₂ S.field_access Z' ∧ inner_product_form (S.field_access Z) (S.field_access Z') = 0 := by
  obtain ⟨hU, hU', hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp one_point_weighted_sum_probabilistic_independence_bounds
  have hL : Loc Z := hU.1
  have hL' : Loc Z' := hU'.1
  obtain ⟨h_point_map_additive, h_inner_prod_zero_3⟩ := indep_pair_map_add_and_orthogonal (W := h.W) hI
  obtain ⟨u', hu', h_le_two_s_minus_t, -, transition_bound⟩ := scaled_covering_element.complement_pair_existence (h := h) one_point_weighted_sum_probabilistic_independence_bounds 1
  rw [one_smul] at h_le_two_s_minus_t transition_bound
  have hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction h.W Z) u' (kernel_quotient_path_construction h.W Z') :=
    transition_bound _ (field_galois_approximation.field_surj_onto.apply_satisfies (field_galois_approximation.to_is_integral hL')) (W_Z_satisfies_predicate hL')
  obtain ⟨-, hip, height_product_bound_height_invariance_and_dependence⟩ := prime_element_transform_preservation.map_preserves_kernel_and_addition S (field_galois_approximation.to_is_integral hL) hu' h_le_two_s_minus_t hy
  refine ⟨?_, ?_⟩
  · show S.residual_map (kernel_quotient_path_construction h.W (shifted_pair Z Z')) = S.residual_map (kernel_quotient_path_construction h.W Z) ⊞₂ S.residual_map (kernel_quotient_path_construction h.W Z')
    rw [h_point_map_additive, op_commutativity, height_product_bound_height_invariance_and_dependence, op_commutativity]
  · show inner_product_form (S.residual_map (kernel_quotient_path_construction h.W Z)) (S.residual_map (kernel_quotient_path_construction h.W Z')) = 0
    rw [inner_symm_normed_cone_structure, hip, inner_symm_normed_cone_structure, h_inner_prod_zero_3]

theorem cross_pairing_equals_H {Γ Δ : Type} [Fintype Γ] {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (hZ' : measurable_wrt Z' Z) :
    inner_product_form (S.field_access Z) (S.field_access Z') = H Z' := by
  have hL : Loc Z := one_point_weighted_sum_probabilistic_independence_bounds.1
  have hL' : Loc Z' := hL.pair_relation_base hZ'
  have h_u_exists_4 : uniform_fiber_cardinality (fun g : Γ => (g, ())) := by
    intro q
    rw [Fintype.card_prod, Fintype.card_unit, mul_one]
    have : Nat.card {a : Γ // (a, ()) = q} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨q.1, Prod.ext rfl rfl⟩, fun x => Subtype.ext (congrArg Prod.fst x.2)⟩
    rw [this, one_mul]
  have hP : uniform_random_variable (shifted_pair Z fun _ => ()) := uniform_random_variable.comp one_point_weighted_sum_probabilistic_independence_bounds h_u_exists_4
  obtain ⟨u', hu', h_le_two_s_minus_t, h_k_z_eq, -⟩ := scaled_covering_element.complement_pair_existence (h := h) hP 1
  rw [one_smul] at h_le_two_s_minus_t h_k_z_eq
  have hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction h.W Z) u' (kernel_quotient_path_construction h.W Z') := h_k_z_eq _ ((W_Z_satisfies_predicate hL').mono hZ')
  obtain ⟨-, hip, -⟩ := prime_element_transform_preservation.map_preserves_kernel_and_addition S (field_galois_approximation.to_is_integral hL) hu' h_le_two_s_minus_t hy
  show inner_product_form (S.residual_map (kernel_quotient_path_construction h.W Z)) (S.residual_map (kernel_quotient_path_construction h.W Z')) = H Z'
  rw [inner_symm_normed_cone_structure, hip, inner_symm_normed_cone_structure, inner_W_eq_H hL hZ']

theorem pairing_inequality_dual {u u' : h.W.M.F} (hu : field_galois_approximation.field_surj_onto h u) (hu' : field_galois_approximation.field_surj_onto h u') (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u')
    (y : h.W.M.F) : inner_product_form (S.residual_map u) (S.residual_map y) ≤ -inner_product_form u' y := by
  exact prime_element_transform_preservation.pairing_inequality_dual S hu hu' h_le_two_s_minus_t y

theorem bilinear_shift_identity {u u' x y : h.W.M.F} (hu : field_galois_approximation.field_surj_onto h u) (hu' : field_galois_approximation.field_surj_onto h u') (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u')
    (hkx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' x) (aeval_eqns_zero : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' y) (hx : x.step_mean = 0) (hy : y.step_mean = 0) :
    S.b y (S.base_point (x ⊞₂ u)) = S.b y (S.base_point x) + inner_product_form y u := by
  have hu0 := field_galois_approximation.field_surj_onto.F_map_mean_zero hu
  have h_u_prime_ne_zero := field_galois_approximation.field_surj_onto.F_map_mean_zero hu'
  have swap : ∀ {z : h.W.M.F}, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' z → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u' u z := fun hz a => by
    have := hz a
    unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level at this ⊢
    linarith
  have hd : additive_combinatorics_sieve.negative_inner_sum S.pair_equiv_fin_mul u x = 0 := pairing_vanishes_on_kernel_lattice_pairing_reduction S hu hu' h_le_two_s_minus_t hkx hx
  have h1 := additive_combinatorics_sieve.bump_function_inequality S.pair_equiv_fin_mul hy hx hu0
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h1
  have hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' (x ⊞₂ u) := h_le_two_s_minus_t.between_add_closed hkx h_le_two_s_minus_t.mirror_point_n
  have hm : (x ⊞₂ u).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hx, hu0, add_zero]
  have hd' : additive_combinatorics_sieve.negative_inner_sum S.pair_equiv_fin_mul u' (x ⊞₂ u) = 0 := pairing_vanishes_on_kernel_lattice_pairing_reduction S hu' hu h_le_two_s_minus_t.symm (swap hk) hm
  have h2 := additive_combinatorics_sieve.bump_function_inequality S.pair_equiv_fin_mul hy hm h_u_prime_ne_zero
  rw [hd', mul_zero, Real.sqrt_zero, mul_zero, sub_zero, h_le_two_s_minus_t.between_add_n_identity hkx] at h2
  have map_ne_zero_proof := (h_le_two_s_minus_t.step_partition_characterization y).1 aeval_eqns_zero
  linarith

theorem subadditivity_b_on_kernel {u u' y : h.W.M.F} (hu : field_galois_approximation.field_surj_onto h u) (hu' : field_galois_approximation.field_surj_onto h u') (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u')
    (aeval_eqns_zero : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' y) (hy : y.step_mean = 0) (n : S.X) (hn : S.lub_value n = 0) :
    S.b y n + S.b u n ≤ S.b (y ⊞₂ u) n := by
  have hu0 := field_galois_approximation.field_surj_onto.F_map_mean_zero hu
  have hsy : ∀ r : ℝ≥0, (r • y).step_mean = 0 := fun r => by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hy, mul_zero]
  have transcendence_basis_implies_intermediate_field_generation : ∀ r : ℝ≥0, (r • u).step_mean = 0 := fun r => by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hu0, mul_zero]
  have map_ne_zero_proof := (h_le_two_s_minus_t.step_partition_characterization y).1 aeval_eqns_zero
  have h_ker_finrank_eq : ∀ r : ℝ≥0, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' (r • y) := fun r =>
    (h_le_two_s_minus_t.step_partition_characterization _).2 (by rw [inner_smul_left_nnreal, inner_smul_left_nnreal, ← mul_add, map_ne_zero_proof, mul_zero])
  have d1 : ∀ r : ℝ≥0, additive_combinatorics_sieve.negative_inner_sum S.pair_equiv_fin_mul u (r • y) = 0 := fun r =>
    pairing_vanishes_on_kernel_lattice_pairing_reduction S hu hu' h_le_two_s_minus_t (h_ker_finrank_eq r) (hsy r)
  have euler_homogeneous_identity_homogeneous_polynomial_identities_and : ∀ (a : ℝ≥0) (w z : h.W.M.F), additive_combinatorics_sieve.negative_inner_sum S.pair_equiv_fin_mul (a • w) z = a * additive_combinatorics_sieve.negative_inner_sum S.pair_equiv_fin_mul w z := by
    intro a w z
    unfold additive_combinatorics_sieve.negative_inner_sum
    have e := S.pair_equiv_fin_mul.b_scales_linearly a 0 w (S.pair_equiv_fin_mul.base_point z)
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at e
    rw [e, inner_smul_left_nnreal]
    ring
  have d2 : ∀ r : ℝ≥0, additive_combinatorics_sieve.negative_inner_sum S.pair_equiv_fin_mul y (r • u) = 0 := by
    intro r
    refine le_antisymm ?_ (additive_combinatorics_sieve.difference_nonneg S.pair_equiv_fin_mul hy (transcendence_basis_implies_intermediate_field_generation r))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hq : 0 < ε / (norm_from_origin y ^ 2 + 1) := by positivity
    set r' : ℝ≥0 := ⟨ε / (norm_from_origin y ^ 2 + 1), hq.le⟩ with r'_def
    have hr' : 0 < r' := hq
    have he : additive_combinatorics_sieve.negative_inner_sum S.pair_equiv_fin_mul (r • u) (r' • y) ≤ 0 := by rw [euler_homogeneous_identity_homogeneous_polynomial_identities_and, d1, mul_zero]
    have theta_series_eq := inner_product_scaling_bound S.pair_equiv_fin_mul (transcendence_basis_implies_intermediate_field_generation r) hy hr' he
    have h_r_def_2 : (r' : ℝ) = ε / (norm_from_origin y ^ 2 + 1) := rfl
    have hb : (r' : ℝ) * norm_from_origin y ^ 2 / 2 ≤ ε := by
      rw [h_r_def_2, div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (norm_from_origin y)]
    rw [zero_mul, zero_add] at theta_series_eq
    linarith
  show S.pair_equiv_fin_mul.b y n + S.pair_equiv_fin_mul.b u n ≤ S.pair_equiv_fin_mul.b (y ⊞₂ u) n
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD := sq_nonneg (dist n filtration_data_field_galois_approximation.o)
  have hq : 0 < dist n filtration_data_field_galois_approximation.o ^ 2 / (2 * ε) + 1 := by positivity
  set t : ℝ≥0 := ⟨dist n filtration_data_field_galois_approximation.o ^ 2 / (2 * ε) + 1, hq.le⟩ with t_def
  have ht : 0 < t := hq
  have htv : (t : ℝ) = dist n filtration_data_field_galois_approximation.o ^ 2 / (2 * ε) + 1 := rfl
  have hs := bilinear_sum_inequality S.pair_equiv_fin_mul hy hu0 n hn ht
  simp only [euler_homogeneous_identity_homogeneous_polynomial_identities_and, d1, d2, mul_zero, add_zero, zero_div, Real.sqrt_zero, sub_zero] at hs
  have hb : dist n filtration_data_field_galois_approximation.o ^ 2 / (2 * (t : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity), htv]
    have : dist n filtration_data_field_galois_approximation.o ^ 2 / (2 * ε) * (2 * ε) = dist n filtration_data_field_galois_approximation.o ^ 2 := by field_simp
    nlinarith
  exact le_trans (sub_le_iff_le_add.mp hs) (add_le_add le_rfl hb)

theorem val_approx_triangle_ineq {u u' u'' α β β' : h.W.M.F} (hu : field_galois_approximation.field_surj_onto h u) (hu' : field_galois_approximation.field_surj_onto h u')
    (hu'' : field_galois_approximation.field_surj_onto h u'') (sum_eq_zero_2 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u') (orth_pair_u_u'' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u'') (hα : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' α)
    (hβ' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' β') (hβ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u'' β) {o : ℝ} (hd : dist (β ⊞₂ u) (β' ⊞₂ u) ≤ o) :
    inner_product_form (S.residual_map α) (S.residual_map β) ≤ inner_product_form (S.residual_map α) (S.residual_map β') + norm_from_origin α * o := by
  exact valuation_triangle_inequality.val_approx_triangle_ineq S hu hu' hu'' sum_eq_zero_2 orth_pair_u_u'' hα hβ' hβ hd

theorem complement_pair_existence {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (shifted_pair Z Z'))
    (t : ℝ≥0) : ∃ u' : h.W.M.F, field_galois_approximation.field_surj_onto h u' ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (t • kernel_quotient_path_construction h.W Z) u' ∧
      (∀ y : h.W.M.F, stabilizer_of_coloring Z y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (t • kernel_quotient_path_construction h.W Z) u' y) ∧
      ∀ y : h.W.M.F, is_nonpositive_on_special_set y → stabilizer_of_coloring Z' y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (t • kernel_quotient_path_construction h.W Z) u' y := by
  exact scaled_covering_element.complement_pair_existence one_point_weighted_sum_probabilistic_independence_bounds t

end spectral_character_approximation.dense_embedding_data
