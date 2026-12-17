module

public import Proofs.bounded_admissible_set
public import Proofs.cone_group_actions
public import Proofs.equivariant_lattice_pairing
public import Proofs.step_membership_equivariance
public import Proofs.submodule_measure_validity
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

namespace group_action_invariance_and_stabilizer_closure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem group_action_isometry_group_action_invariance_and_stabilizer_closure (h : Ext L) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (a b : h.W.M.F) : dist (g • a) (g • b) = dist a b :=
  (h.W.action_isometry_admissible_group_action g).dist_eq a b

theorem group_action_invariant_interpolation_group_action (h : Ext L) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (a : h.W.M.F) : norm_from_origin (g • a) = norm_from_origin a := by
  show dist (g • a) 0 = dist a 0
  rw [← group_action_isometry_group_action_invariance_and_stabilizer_closure h g a 0]
  congr 1
  exact (h.W.action_fixes_zero g).symm

theorem group_action_preserves_group_action_invariance_and_stabilizer_closure_3 (h : Ext L) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (a : h.W.M.F) : (g • a).step_mean = a.step_mean := by
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2]

theorem group_action_commutes_scalar_nnreal (h : Ext L) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (c : ℝ≥0) (a : h.W.M.F) : g • (c • a) = c • (g • a) := by
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]

theorem group_action_distributes_over_addition_group_action_invariance_and_stabilizer_closure (h : Ext L) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (c : ℝ≥0) (a b : h.W.M.F) :
    g • (c • (a ⊞₂ b)) = c • (g • a ⊞₂ g • b) := by
  simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul, admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action]

theorem closed_under_scalar (h : Ext L) {I : Finset pair_index_type_entropy_decomposition_determinant} {a : h.W.M.F} (ha : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I a) (c : ℝ≥0) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (c • a) := fun g I' hg hd => by
  rw [group_action_commutes_scalar_nnreal h g c a, ha g I' hg hd]

theorem support_of_sum (h : Ext L) {I : Finset pair_index_type_entropy_decomposition_determinant} {a b : h.W.M.F} (ha : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I a) (hb : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I b) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (a ⊞₂ b) := fun g I' hg hd => by
  have e1 : g • a = a := ha g I' hg hd
  have e2 : g • b = b := hb g I' hg hd
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at e1 e2 ⊢
  rw [admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action, e1, e2]

theorem finite_set_union_of_list (h : Ext L) : ∀ l : List h.W.M.F, (∀ x ∈ l, ∃ I : Finset pair_index_type_entropy_decomposition_determinant, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) →
    ∃ J₀ : Finset pair_index_type_entropy_decomposition_determinant, ∀ x ∈ l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J₀ x
  | [], _ => ⟨∅, by simp⟩
  | a :: l, hl => by
    obtain ⟨Ia, ha⟩ := hl a (by simp)
    obtain ⟨J₀, hJ₀⟩ := finite_set_union_of_list h l fun x hx => hl x (by simp [hx])
    refine ⟨Ia ∪ J₀, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha.mono (by intro n hn; simp [hn])
    · exact (hJ₀ x hx).mono (by intro n hn; simp [hn])

theorem zero_satisfies_property_descent_convergence (h : Ext L) : is_zero_element (0 : h.W.M.F) := by
  show (0 : h.W.M.F).step_mean = 0
  rw [← normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3 (0 : h.W.M.F), step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous]
  simp

theorem birkhoff_bump_estimate {h : masking_structure L} {p : place_type_measure_minkowski_constructions L} {n : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hn : n ∈ zero_locus_with_condition_set (h.block_diagonal_matrix_house_bound_infrastructure p))
    {Y Y₀ U₂ U₀ W₂ w : h.W.M.F} {A : ℝ≥0} {θ ρ : ℝ}
    (hY : is_zero_element Y) (h_trace_mem : is_zero_element Y₀) (hU₂ : is_zero_element U₂) (hU₀ : is_zero_element U₀) (hW₂ : is_zero_element W₂)
    (hw : is_zero_element w) (h_d_le_ypow : dist Y Y₀ ≤ θ) (hdU : dist U₂ U₀ ≤ θ) (total_degree_le_n : dist (A • W₂) (A • w) ≤ θ)
    (h_det_norm_eq : norm_from_origin W₂ ≤ ρ) (norm_bound_4 : norm_from_origin Y₀ ≤ ρ) (hθ : 0 ≤ θ) (hA : 1 ≤ (A : ℝ)) :
    |(h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b Y (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) n (A • (U₂ ⊞₂ W₂))) -
        (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b Y (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) n (A • U₂))| ≤
      |(h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b Y₀ (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) n (A • (U₀ ⊞₂ w))) -
        (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b Y₀ (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) n (A • U₀))| + 4 * A * θ * ρ := by
  have hρ : 0 ≤ ρ := (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _).trans norm_bound_4
  have cs : ∀ a : h.W.M.F, is_zero_element a → is_zero_element (A • a) := fun a ha => by
    have e : a.step_mean = 0 := ha
    show (A • a).step_mean = 0
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, e, mul_zero]
  have tuple_x : ∀ a b : h.W.M.F, is_zero_element a → is_zero_element b → is_zero_element (a ⊞₂ b) := fun a b ha hb => by
    have e : a.step_mean = 0 := ha
    have e' : b.step_mean = 0 := hb
    show (a ⊞₂ b).step_mean = 0
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, e, e', add_zero]
  have hm : ∀ z : h.W.M.F, is_zero_element z → upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) n z ∈ zero_locus_set (h.block_diagonal_matrix_house_bound_infrastructure p) :=
    fun z hz => (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).mem_z n hn z hz
  have ceiling_quotient_formula := cs _ (tuple_x _ _ hU₂ hW₂)
  have degree_formula_local_embedding_approximation := cs _ hU₂
  have k1' := cs _ (tuple_x _ _ hU₀ hw)
  have action_intertwines_real := cs _ hU₀
  have modular_form_fourier_parity := busemann_bilinear_lipschitz (hm _ ceiling_quotient_formula) (hm _ degree_formula_local_embedding_approximation) hY h_trace_mem
  have E2 := busemann_bilinear_lipschitz (hm _ ceiling_quotient_formula) (hm _ k1') h_trace_mem (zero_satisfies_property_descent_convergence h.toExt)
  have lie_adjugation_intertwining := busemann_bilinear_lipschitz (hm _ degree_formula_local_embedding_approximation) (hm _ action_intertwines_real) h_trace_mem (zero_satisfies_property_descent_convergence h.toExt)
  have quotient_eval_jacobian_determinant := busemann_at_zero (hm _ ceiling_quotient_formula)
  have busemann_at_zero_2 := busemann_at_zero (hm _ k1')
  have quadratic_form_lattice_bounds := busemann_at_zero (hm _ degree_formula_local_embedding_approximation)
  have h_two_le_z := busemann_at_zero (hm _ action_intertwines_real)
  have measurable_pair_projections : dist (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) n (A • (U₂ ⊞₂ W₂))) (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) n (A • U₂)) ≤ A * ρ := by
    refine (retraction_lipschitz hn ceiling_quotient_formula degree_formula_local_embedding_approximation).trans ?_
    rw [normed_smul_metric_space.dist_smul_nnreal, dist_comm, normed_smul_metric_space.dist_op_right]
    exact mul_le_mul_of_nonneg_left h_det_norm_eq (NNReal.coe_nonneg A)
  have h_last_cond_6 : dist (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) n (A • (U₂ ⊞₂ W₂))) (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) n (A • (U₀ ⊞₂ w))) ≤
      A * θ + θ := by
    refine (retraction_lipschitz hn ceiling_quotient_formula k1').trans ?_
    rw [normed_smul_metric_space.smul_dist_add, normed_smul_metric_space.smul_dist_add]
    refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
    rw [normed_smul_metric_space.dist_smul_nnreal]
    have := mul_le_mul_of_nonneg_left hdU (NNReal.coe_nonneg A)
    linarith
  have dist_upper_bound : dist (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) n (A • U₂)) (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) n (A • U₀)) ≤ A * θ := by
    refine (retraction_lipschitz hn degree_formula_local_embedding_approximation action_intertwines_real).trans ?_
    rw [normed_smul_metric_space.dist_smul_nnreal]
    exact mul_le_mul_of_nonneg_left hdU (NNReal.coe_nonneg A)
  have h_dist_le_rho : dist Y₀ 0 ≤ ρ := norm_bound_4
  have valuation_subring_matrix_transfer := mul_le_mul h_d_le_ypow measurable_pair_projections dist_nonneg hθ
  have lie_adjoint_and_bilinear_forms := mul_le_mul h_dist_le_rho h_last_cond_6 dist_nonneg hρ
  have gaussian_sum_period_domain := mul_le_mul h_dist_le_rho dist_upper_bound dist_nonneg hρ
  have product_manifold_block_decomposition : θ * ρ ≤ A * (θ * ρ) := le_mul_of_one_le_left (mul_nonneg hθ hρ) hA
  have L1 := le_abs_self ((h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b Y₀ (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) n (A • (U₀ ⊞₂ w))) -
    (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b Y₀ (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) n (A • U₀)))
  have L2 := neg_abs_le ((h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b Y₀ (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) n (A • (U₀ ⊞₂ w))) -
    (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b Y₀ (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) n (A • U₀)))
  rw [abs_le] at modular_form_fourier_parity E2 lie_adjugation_intertwining ⊢
  constructor <;>
    linarith [modular_form_fourier_parity.1, modular_form_fourier_parity.2, E2.1, E2.2, lie_adjugation_intertwining.1, lie_adjugation_intertwining.2, valuation_subring_matrix_transfer, lie_adjoint_and_bilinear_forms, gaussian_sum_period_domain, product_manifold_block_decomposition, quotient_eval_jacobian_determinant, busemann_at_zero_2, quadratic_form_lattice_bounds, h_two_le_z, L1, L2]

end group_action_invariance_and_stabilizer_closure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {p : place_type_measure_minkowski_constructions L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace mirror_pair_structure

theorem birkhoff_bounded_difference (U : mirror_pair_structure h p ℓ A ρ o) {γ : ℝ}
    (hγ : U.r * √(2 * (U.e + U.κ)) + U.ε + A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ perturbed_pair_set h.toExt ℓ o → ∀ z w : h.W.M.F, choice_admissibility h.toExt ρ z →
      choice_admissibility h.toExt ρ w → approximable_by_cones h.toExt {y, u} {z, w} →
        |U.s.constructed_extension_data.b y (U.s.constructed_extension_data.base_point (A • (u ⊞₂ w))) - U.s.constructed_extension_data.b y (U.s.constructed_extension_data.base_point (A • u))| ≤ A * γ := by
  intro y u h_y_le_u_sq z w _ hw hap
  simp only [perturbed_pair_set, Set.mem_setOf_eq] at h_y_le_u_sq
  obtain ⟨hy0, hu0, i, g, hdy, hdu⟩ := h_y_le_u_sq
  obtain ⟨hw0, h_norm_lt_rho⟩ := hw
  obtain ⟨k, I, J, h_disjoint_surj_2, -, hA, hB⟩ := exists_power_r_divisors h.toExt hap g⁻¹ U.I₀
  obtain ⟨aeval_eqns_zero, hyI⟩ := hA y (Set.mem_insert _ _)
  obtain ⟨hku, h_u_2⟩ := hA u (Set.mem_insert_of_mem _ (Set.mem_singleton u))
  have h_pos_weight : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (k • w) := hB w (Set.mem_insert_of_mem _ (Set.mem_singleton w))
  obtain ⟨J₀, hJ₀⟩ := group_action_invariance_and_stabilizer_closure.finite_set_union_of_list h.toExt U.s.node_field_element fun x hx =>
    let ⟨I', _, hI'⟩ := U.s.tail_span x hx; ⟨I', hI'⟩
  obtain ⟨σ, h_sigma_fixes, h_sigma_5, h_approx_field, h_integrable_15, -, half_kj_le_sig⟩ := sigma_fixes_and_maps U.s J₀ hJ₀ h_disjoint_surj_2.symm
  obtain ⟨g₀, hg₀⟩ := (construct_from_ext h.toExt).spec (I ∪ J ∪ U.I₀)
  have hK1 : I ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have hK2 : J ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have h_one_le_pow_2 : U.I₀ ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have cayley_transform_cayley_transform_exponential : (construct_from_ext h.toExt).φ (k • y) = g₀ • k • y := hg₀ _ (hyI.mono hK1)
  have curry_pair : (construct_from_ext h.toExt).φ (k • u) = g₀ • k • u := hg₀ _ (h_u_2.mono hK1)
  have mk_renaming_perm : (construct_from_ext h.toExt).φ (k • w) = g₀ • k • w := hg₀ _ (h_pos_weight.mono hK2)
  have c1 : (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1 = g₀ • (U.mirror_pair_fn i).1 := hg₀ _ ((U.line_condition i).1.mono h_one_le_pow_2)
  have c2 : (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2 = g₀ • (U.mirror_pair_fn i).2 := hg₀ _ ((U.line_condition i).2.mono h_one_le_pow_2)
  have h_inclusion_eq : (construct_from_ext h.toExt).φ (A • (k • u ⊞₂ k • w)) =
      A • ((construct_from_ext h.toExt).φ (k • u) ⊞₂ (construct_from_ext h.toExt).φ (k • w)) := by
    rw [hg₀ _ (group_action_invariance_and_stabilizer_closure.closed_under_scalar h.toExt
      (group_action_invariance_and_stabilizer_closure.support_of_sum h.toExt (h_u_2.mono hK1) (h_pos_weight.mono hK2)) A), curry_pair, mk_renaming_perm,
      group_action_invariance_and_stabilizer_closure.group_action_distributes_over_addition_group_action_invariance_and_stabilizer_closure h.toExt]
  have h_smul : (construct_from_ext h.toExt).φ (A • (k • u)) = A • (construct_from_ext h.toExt).φ (k • u) := by
    rw [hg₀ _ (group_action_invariance_and_stabilizer_closure.closed_under_scalar h.toExt (h_u_2.mono hK1) A), curry_pair, group_action_invariance_and_stabilizer_closure.group_action_commutes_scalar_nnreal h.toExt]
  have threshold_bound_height_bound_thue_siegel : σ • (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1 = (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1 := h_sigma_5 _ (U.line_condition i).1
  have fU : σ • (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2 = (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2 := h_sigma_5 _ (U.line_condition i).2
  have eg : ∀ a b : h.W.M.F, dist (g⁻¹ • a) b = dist a (g • b) := fun a b => by
    rw [← group_action_invariance_and_stabilizer_closure.group_action_isometry_group_action_invariance_and_stabilizer_closure h.toExt g (g⁻¹ • a) b, smul_inv_smul]
  have imaginary_part_det : dist (σ • (construct_from_ext h.toExt).φ (k • y)) ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1) ≤ U.θ := by
    rw [← threshold_bound_height_bound_thue_siegel, group_action_invariance_and_stabilizer_closure.group_action_isometry_group_action_invariance_and_stabilizer_closure h.toExt, cayley_transform_cayley_transform_exponential, c1, group_action_invariance_and_stabilizer_closure.group_action_isometry_group_action_invariance_and_stabilizer_closure h.toExt, aeval_eqns_zero]
    have t1 := dist_triangle (g⁻¹ • y) (ℓ i).1 (U.mirror_pair_fn i).1
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : dist (g⁻¹ • y) (ℓ i).1 ≤ o := by rw [eg]; exact hdy
    linarith [(U.Z_satisfies_relation i).1, dist_comm (U.mirror_pair_fn i).1 (ℓ i).1]
  have entrywise_differentiability_quadratic_form_factorization : dist (σ • (construct_from_ext h.toExt).φ (k • u)) ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2) ≤ U.θ := by
    rw [← fU, group_action_invariance_and_stabilizer_closure.group_action_isometry_group_action_invariance_and_stabilizer_closure h.toExt, curry_pair, c2, group_action_invariance_and_stabilizer_closure.group_action_isometry_group_action_invariance_and_stabilizer_closure h.toExt, hku]
    have t1 := dist_triangle (g⁻¹ • u) (ℓ i).2 (U.mirror_pair_fn i).2
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : dist (g⁻¹ • u) (ℓ i).2 ≤ o := by rw [eg]; exact hdu
    linarith [(U.Z_satisfies_relation i).2, dist_comm (U.mirror_pair_fn i).2 (ℓ i).2]
  have def_height_bounds_and_constructions_5 : is_zero_element (σ • (construct_from_ext h.toExt).φ (k • y)) := by
    show (σ • (construct_from_ext h.toExt).φ (k • y)).step_mean = 0
    rw [cayley_transform_cayley_transform_exponential, group_action_invariance_and_stabilizer_closure.group_action_preserves_group_action_invariance_and_stabilizer_closure_3 h.toExt, group_action_invariance_and_stabilizer_closure.group_action_preserves_group_action_invariance_and_stabilizer_closure_3 h.toExt, group_action_invariance_and_stabilizer_closure.group_action_preserves_group_action_invariance_and_stabilizer_closure_3 h.toExt]
    exact hy0
  have mU : is_zero_element (σ • (construct_from_ext h.toExt).φ (k • u)) := by
    show (σ • (construct_from_ext h.toExt).φ (k • u)).step_mean = 0
    rw [curry_pair, group_action_invariance_and_stabilizer_closure.group_action_preserves_group_action_invariance_and_stabilizer_closure_3 h.toExt, group_action_invariance_and_stabilizer_closure.group_action_preserves_group_action_invariance_and_stabilizer_closure_3 h.toExt, group_action_invariance_and_stabilizer_closure.group_action_preserves_group_action_invariance_and_stabilizer_closure_3 h.toExt]
    exact hu0
  have threshold_max_approximation_framework : is_zero_element (σ • (construct_from_ext h.toExt).φ (k • w)) := by
    show (σ • (construct_from_ext h.toExt).φ (k • w)).step_mean = 0
    rw [mk_renaming_perm, group_action_invariance_and_stabilizer_closure.group_action_preserves_group_action_invariance_and_stabilizer_closure_3 h.toExt, group_action_invariance_and_stabilizer_closure.group_action_preserves_group_action_invariance_and_stabilizer_closure_3 h.toExt, group_action_invariance_and_stabilizer_closure.group_action_preserves_group_action_invariance_and_stabilizer_closure_3 h.toExt]
    exact hw0
  have h_det_norm_eq : norm_from_origin (σ • (construct_from_ext h.toExt).φ (k • w)) = norm_from_origin w := by
    rw [mk_renaming_perm, group_action_invariance_and_stabilizer_closure.group_action_invariant_interpolation_group_action h.toExt, group_action_invariance_and_stabilizer_closure.group_action_invariant_interpolation_group_action h.toExt, group_action_invariance_and_stabilizer_closure.group_action_invariant_interpolation_group_action h.toExt]
  have norm_bound_4 : norm_from_origin ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1) ≤ ρ := by
    rw [c1, group_action_invariance_and_stabilizer_closure.group_action_invariant_interpolation_group_action h.toExt]; exact (U.norm_le i).1
  have hρ : 0 ≤ ρ := (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _).trans (U.norm_le i).1
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast U.bound_A_jR_ge_R
  have h_poly_coeff_nonneg : A ≠ 0 := fun h0 => by
    have := U.bound_A_jR_ge_R
    rw [h0] at this
    exact absurd this (by norm_num)
  have h_second_component_19 : (A : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos hA1).ne'
  obtain ⟨subfield_gen_canonical_le, -⟩ := U.tree_weight_function
  have h_trace_mem : is_zero_element ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1) := (subfield_gen_canonical_le _ (U.mem i).1).1
  have hU₀ : is_zero_element ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2) := by
    have e1 : (A • (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2).step_mean = 0 := (subfield_gen_canonical_le _ (U.mem i).2.1).1
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous] at e1
    exact (mul_eq_zero.1 e1).resolve_left h_second_component_19
  have h_min_model : (A • σ • (construct_from_ext h.toExt).φ (k • w)).step_mean = 0 := by
    have e : (σ • (construct_from_ext h.toExt).φ (k • w)).step_mean = 0 := threshold_max_approximation_framework
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, e, mul_zero]
  obtain ⟨h_inductive_2, coeff_complex_height_bound, hzb, hzJ, det_nonzero⟩ :=
    approximation_within_epsilon h.toExt h_min_model (group_action_invariance_and_stabilizer_closure.closed_under_scalar h.toExt (half_kj_le_sig _ h_pos_weight) A) U.h_theta_pos
  have h_det_eq : A • (A⁻¹ • h_inductive_2) = h_inductive_2 := by rw [smul_smul, mul_inv_cancel₀ h_poly_coeff_nonneg, one_smul]
  have hwc : is_zero_element (A⁻¹ • h_inductive_2) := by
    have e : h_inductive_2.step_mean = 0 := coeff_complex_height_bound
    show (A⁻¹ • h_inductive_2).step_mean = 0
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, e, mul_zero]
  have h_sieve_bound_4 : A • (A⁻¹ • h_inductive_2) ∈ bounded_admissible_set h.toExt U.r' := by
    rw [h_det_eq]
    simp only [bounded_admissible_set, Set.mem_setOf_eq]
    refine ⟨coeff_complex_height_bound, hzb, ?_, h_approx_field, h_integrable_15, hzJ⟩
    have t1 : norm_from_origin h_inductive_2 ≤ dist h_inductive_2 (A • σ • (construct_from_ext h.toExt).φ (k • w)) +
        norm_from_origin (A • σ • (construct_from_ext h.toExt).φ (k • w)) := dist_triangle h_inductive_2 (A • σ • (construct_from_ext h.toExt).φ (k • w)) 0
    rw [normed_smul_metric_space.norm_smul_nnreal, h_det_norm_eq, dist_comm] at t1
    have t2 := mul_le_mul_of_nonneg_left h_norm_lt_rho (NNReal.coe_nonneg A)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := U.ack_bound_by_iterate_bounded_complex_field_properties
    have symplectic_action_implies_matrix_en : U.θ ≤ A * U.θ := le_mul_of_one_le_left U.h_theta_pos.le hA1
    linarith
  have hst := retraction_structure.descent_target_property.birkhoff_bounded_difference (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)) U.s.grid_endpoint_in_set U.u_range_countable U.tree_weight_function U.adm
    (U.mem i).2.2.1 hU₀ hwc h_sieve_bound_4 U.kappa_nonneg
  have hg : ∀ (Y : h.W.M.F) (m m' : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X),
      (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term U.s.def_height_bounds_and_constructions_3 Y m - (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term U.s.def_height_bounds_and_constructions_3 Y m' =
        (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b Y m - (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b Y m' := fun Y m m' => by
    show (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b Y m - (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b Y U.s.def_height_bounds_and_constructions_3 -
      ((h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b Y m' - (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b Y U.s.def_height_bounds_and_constructions_3) = _
    ring
  have hst' : |(h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1)
        (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) U.s.def_height_bounds_and_constructions_3 (A • ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2 ⊞₂ A⁻¹ • h_inductive_2))) -
      (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1)
        (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) U.s.def_height_bounds_and_constructions_3 (A • (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2))| ≤ U.r * √(2 * (U.e + U.κ)) + U.ε := by
    rw [← hg]; exact hst
  have total_degree_le_n : dist (A • σ • (construct_from_ext h.toExt).φ (k • w)) (A • (A⁻¹ • h_inductive_2)) ≤ U.θ := by rw [h_det_eq]; exact det_nonzero
  have h_norm_bound_49 : norm_from_origin (σ • (construct_from_ext h.toExt).φ (k • w)) ≤ ρ := by rw [h_det_norm_eq]; exact h_norm_lt_rho
  have box_extension_bound := group_action_invariance_and_stabilizer_closure.birkhoff_bump_estimate U.s.grid_endpoint_in_set def_height_bounds_and_constructions_5 h_trace_mem mU hU₀ threshold_max_approximation_framework hwc imaginary_part_det entrywise_differentiability_quadratic_form_factorization total_degree_le_n h_norm_bound_49 norm_bound_4 U.h_theta_pos.le hA1
  have ball_bounded_prop : ∀ Z : h.W.M.F, (h.universal_parametrization_main p).map_X_group_action_on_points σ (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) U.s.def_height_bounds_and_constructions_3 Z) = upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) U.s.def_height_bounds_and_constructions_3 (σ • Z) := by
    intro Z
    rw [action_commutes_with_approximation_and_galois_module_lifting (h.block_diagonal_matrix_house_bound_infrastructure p) (h.universal_parametrization_main p) (⟨h.W.act, h.W.log_bound_invariant⟩ : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) h.W.M)
      (by intro g' κ _ S; exact h.action_commutes_with_submodule_map p g' S) σ U.s.def_height_bounds_and_constructions_3 Z, h_sigma_fixes]
    rfl
  have hb : ∀ (Y : h.W.M.F) (m : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X),
      (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b Y m = (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b (σ • Y) ((h.universal_parametrization_main p).map_X_group_action_on_points σ m) :=
    fun Y m => (equivariant_group_action_distance.S_b_invariant h p σ Y m).symm
  have e1 : (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b ((construct_from_ext h.toExt).φ (k • y))
      (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) U.s.def_height_bounds_and_constructions_3 (A • ((construct_from_ext h.toExt).φ (k • u) ⊞₂ (construct_from_ext h.toExt).φ (k • w)))) =
      (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b (σ • (construct_from_ext h.toExt).φ (k • y)) (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) U.s.def_height_bounds_and_constructions_3
        (A • (σ • (construct_from_ext h.toExt).φ (k • u) ⊞₂ σ • (construct_from_ext h.toExt).φ (k • w)))) := by
    rw [hb, ball_bounded_prop, group_action_invariance_and_stabilizer_closure.group_action_distributes_over_addition_group_action_invariance_and_stabilizer_closure h.toExt]
  have e2 : (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b ((construct_from_ext h.toExt).φ (k • y))
      (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) U.s.def_height_bounds_and_constructions_3 (A • (construct_from_ext h.toExt).φ (k • u))) =
      (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b (σ • (construct_from_ext h.toExt).φ (k • y)) (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) U.s.def_height_bounds_and_constructions_3
        (A • σ • (construct_from_ext h.toExt).φ (k • u))) := by
    rw [hb, ball_bounded_prop, group_action_invariance_and_stabilizer_closure.group_action_commutes_scalar_nnreal h.toExt]
  have h_valuation_bound_15 : ∀ x : h.W.M.F, U.s.constructed_extension_data.b y (U.s.constructed_extension_data.base_point x) = U.s.constructed_extension_data.b (k • y) (U.s.constructed_extension_data.base_point (k • x)) :=
    fun x => by rw [spectral_character_approximation.dense_embedding_data.equivariant_linear_map U.s.constructed_extension_data k x, spectral_character_approximation.dense_embedding_data.S_b_invariant U.s.constructed_extension_data k y]
  have hvol : ∀ x : h.W.M.F, U.s.constructed_extension_data.lub_value (U.s.constructed_extension_data.base_point x) = 0 := fun x => by
    show U.s.constructed_extension_data.pair_equiv_fin_mul.lub_value (U.s.constructed_extension_data.pair_equiv_fin_mul.step_function_map x.is_rat_of) = 0
    rw [entropy_decomposition_determinant.theory_with_continuous_lub.f_of_f_is_identity]
    exact step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero (submodule_measure_validity.sub_unit_trivial h.toExt) x
  rw [h_valuation_bound_15, h_valuation_bound_15, group_action_invariance_and_stabilizer_closure.group_action_distributes_over_addition_group_action_invariance_and_stabilizer_closure h.toExt, group_action_invariance_and_stabilizer_closure.group_action_commutes_scalar_nnreal h.toExt,
    U.s.extension_bilinear_form_formula (k • y) (hvol _), U.s.extension_bilinear_form_formula (k • y) (hvol _), U.s.embedding_compatibility_equivariant_reduction_and_bilinear_forms, U.s.embedding_compatibility_equivariant_reduction_and_bilinear_forms, h_inclusion_eq, h_smul,
    hg, e1, e2]
  have key : 0 ≤ (A : ℝ) * U.θ * (6 * ρ + 5 * U.θ) :=
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg A) U.h_theta_pos.le) (by linarith [U.h_theta_pos])
  linarith [box_extension_bound, hst', hγ, key]

end mirror_pair_structure

end spectral_character_approximation.matroid_extension
