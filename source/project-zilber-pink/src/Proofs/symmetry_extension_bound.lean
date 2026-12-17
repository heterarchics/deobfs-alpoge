import Proofs.orbit_symmetry_extension
import Proofs.move_group_energy_bounds
import Proofs.projection_orth_decomp
import Proofs.step_function_integration_2
import Proofs.sup_convolution_approximation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultraproduct_transfer_framework.polynomial_function_family.symmetry_extension
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.structure_lt_m bounded_height_framework.E.ultraproduct_transfer_framework

theorem proj2_add_homomorphism {L : Type*} [valued_complete_lattice L] (u v : step_function_structure_entropy_decomposition_determinant L) : u.is_rat_of ⊞₂ v.is_rat_of = (u ⊞₂ v).is_rat_of := by
  rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity, step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity,
    step_function_structure_entropy_decomposition_determinant.step_add_compose, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

theorem depends_on_superset_symmetry_extension_2 {Γ : Type} {E : saturation_set → Γ} {J J' : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn E (J : Set pair_index_type_entropy_decomposition_determinant)) (left_kernel_of_one_minus_eps : J ⊆ J') :
    DependsOn E (J' : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ hx => h fun i hi => hx i (Finset.mem_coe.2 (left_kernel_of_one_minus_eps (Finset.mem_coe.1 hi)))

theorem diophantine_union {ι : Type} (W : Finset ι) (q : ι → Finset pair_index_type_entropy_decomposition_determinant → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset pair_index_type_entropy_decomposition_determinant, ∀ i ∈ W, q i N := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨∅, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨N ∪ J, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ Finset.subset_union_right left_kernel_of_one_minus_eps
    · exact mono _ _ _ Finset.subset_union_left (hN i hi)

theorem sqrt_two_r_delta_bound {X r D δ : ℝ} (h_log_height_nonneg_3 : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) : X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsr : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, hs]
  have hB : 0 ≤ Real.sqrt 2 * r + δ := by positivity
  have hsq : X ^ 2 ≤ (Real.sqrt 2 * r + δ) ^ 2 := by
    rcases le_total δ (Real.sqrt 2 * r) with hc | hc
    · have h2 : (Real.sqrt 2 * r - δ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hD 2
      nlinarith [sq_nonneg δ, mul_nonneg (mul_nonneg hs0 hr) hδ]
    · have radius_bound_3 : 2 * r ≤ Real.sqrt 2 * r + δ := by nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr]
      have h4 : (2 * r) ^ 2 ≤ (Real.sqrt 2 * r + δ)     ^ 2 := pow_le_pow_left₀ (by positivity) radius_bound_3 2
      nlinarith [sq_nonneg D]
  exact (pow_le_pow_iff_left₀ h_log_height_nonneg_3 hB two_ne_zero).1 hsq

theorem norm_sq_action_identity {A : matroid_structure_entropy_decomposition_determinant_3} (g : exists_renaming_subgroup) (y : A.M.F) :
    p_adic_norm_formula (y ⊞₂ g • y).is_rat_of ^ 2 = 4 * p_adic_norm_formula y.is_rat_of ^ 2 - dist y (g • y) ^ 2 := by
  have hm : entropy_decomposition_determinant.lift_sum_formula (A.M.Sub Unit) = 1 := A.mass
  have hnm : p_adic_norm_formula (g • y).is_rat_of = p_adic_norm_formula y.is_rat_of := partition_degree_bounds.approx_map_preserves_norm g y
  have h_sieve_weight_2 : (g • y).step_mean = y.step_mean := admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2 A.toadmissible_structure_entropy_decomposition_determinant g y
  have e1 := normed_smul_metric_space.norm_sq_expansion y.is_rat_of (g • y).is_rat_of
  have e2 := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure y.is_rat_of (g • y).is_rat_of
  have g_inverse_lipschitz : dist y (g • y) ^ 2 = dist y.is_rat_of (g • y).is_rat_of ^ 2 := by
    rw [step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps hm y (g • y), h_sieve_weight_2]; ring
  rw [← proj2_add_homomorphism]
  rw [hnm] at e1 e2
  linarith

theorem symmetry_extension_under_all_properties (hR : master_conjunction_of_all_properties_sieve_approximation_implications) (hX : independence_transfer_property) (hD : isometric_orbit_distance_equality_axioms_hypotheses_approximation_properties_2) (hF : orbit_displacement_existence_axioms_hypotheses_approximation_properties_2) : symmetry_extension_2 := by
  classical
  have hT : transcendence_height_bounds := hR.2.2.2.1
  have h_extend_scalars_2 : unit_scalar_preserves_smoothness_and_degree := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro A d n S I y e m h_last_component_11 h_intro_var_17 he sieve_card_bound
  obtain ⟨evaluate_at_onepoint, h_mem_filter_6, h_d_eq_eval⟩ := id h_last_component_11
  have h_main_arith_3 : ∀ g : exists_renaming_subgroup, S.main_arithmetic_geometry_results (g • y) := fun g => by
    obtain ⟨a, b, c⟩ := h_extend_scalars_2 d y S.cubic_rational_function_identity g evaluate_at_onepoint h_mem_filter_6
    exact (show A.finite_step_range_condition (g • y) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g • y) S.cubic_rational_function_identity ∧ d.D (g • y) ≤ S.data_structure_height_bounds_and_theta_series_approximation from ⟨a, b, c.le.trans h_d_eq_eval⟩)
  have pred_trace : 0 ≤ S.transpose_2 := Real.sqrt_nonneg _
  have alg_hom_result : ∀ (P : Nat.Primes) (k : exists_renaming_subgroup), A.field_map P (k • y) = k • A.field_map P y := fun P k => A.restriction_commutes_with_map P k y
  obtain ⟨germ_valuation_axioms, hB1, h1⟩ := h_intro_var_17
  obtain ⟨N₀, hN₀⟩ := diophantine_union S.W (fun P J => P ∉ germ_valuation_axioms → ∃ (Γ : Type) (E : saturation_set → Γ) (w : (A.res P).M.F),
      DependsOn E (J : Set pair_index_type_entropy_decomposition_determinant) ∧ Indep E (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) ∧ (∀ h : exists_renaming_subgroup, loc_action h E = E → h • w = w) ∧
      dist (A.field_map P y) w ≤ e)
    (fun P J J' left_kernel_of_one_minus_eps hq hP => by
      obtain ⟨Γ, E, w, hE, h_prod_bound⟩ := hq hP
      exact ⟨Γ, E, w, depends_on_superset_symmetry_extension_2 hE left_kernel_of_one_minus_eps, h_prod_bound⟩)
    (fun P hP => by
      by_cases theta_in_nonunits : P ∈ germ_valuation_axioms
      · exact ⟨∅, fun h => absurd theta_in_nonunits h⟩
      · obtain ⟨Γ, E, w, h_ae_linear, hfix, hdist⟩ := h1 P hP theta_in_nonunits
        obtain ⟨J, left_kernel_of_one_minus_eps⟩ := h_ae_linear.1
        exact ⟨J, fun _ => ⟨Γ, E, w, left_kernel_of_one_minus_eps, h_ae_linear, hfix, hdist⟩⟩)
  have hN : ∀ P ∈ S.W, P ∉ germ_valuation_axioms → ∃ (Γ : Type) (E : saturation_set → Γ) (w : (A.res P).M.F),
      DependsOn E ((I ∪ N₀ : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) ∧ Indep E (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) ∧
      (∀ h : exists_renaming_subgroup, loc_action h E = E → h • w = w) ∧ dist (A.field_map P y) w ≤ e := fun P hP theta_in_nonunits => by
    obtain ⟨Γ, E, w, hE, h_prod_bound⟩ := hN₀ P hP theta_in_nonunits
    exact ⟨Γ, E, w, depends_on_superset_symmetry_extension_2 hE Finset.subset_union_right, h_prod_bound⟩
  obtain ⟨g, K', hK', h_poly_comb_prop⟩ := probabilistic_independence_bounds.exists_disjoint_extension ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
  have moller_column_decomposition : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_sdiff.1 h).2 hxI
    · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
  have modular_difference_expression_derivative : Disjoint K' ((I ∪ N₀) \ I) :=
    Finset.disjoint_left.2 fun x hx hx' => Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
  have union_subset_2 : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
  have eval_linear_fiber_at_infinity : renaming_disjoint_prop I g := by
    unfold renaming_disjoint_prop; exact ⟨(I ∪ N₀) \ I ∪ K', moller_column_decomposition, (probabilistic_independence_bounds.related_by_perm_on_finset.renaming h_poly_comb_prop).1⟩
  obtain ⟨g', N', hNN', h_integrable_10, homogeneous_component_preserved_under_move⟩ := hF y evaluate_at_onepoint (I ∪ N₀)
  obtain ⟨general_block_matrix, p_adic_instances, h3⟩ := hT S y (g' • y) h_last_component_11 (h_main_arith_3 g')
  obtain ⟨P, h_meromorphic_entries, theta_in_nonunits⟩ : ∃ P ∈ S.W, P ∉ germ_valuation_axioms ∪ general_block_matrix := by
    by_contra hno
    push_neg at hno
    have hc1 := Finset.card_le_card (show S.W ⊆ germ_valuation_axioms ∪ general_block_matrix from fun P hP => hno P hP)
    have norm_inv_two_complex_le_one := Finset.card_union_le germ_valuation_axioms general_block_matrix
    have hc : (S.W.card : ℝ) ≤ germ_valuation_axioms.card + general_block_matrix.card := by exact_mod_cast hc1.trans norm_inv_two_complex_le_one
    have h0 : (0 : ℝ) ≤ general_block_matrix.card := Nat.cast_nonneg _
    linarith
  rw [Finset.mem_union, not_or] at theta_in_nonunits
  obtain ⟨Γ, E, w, h_nonneg_17, h_ae_linear, hfix, hdist⟩ := hN P h_meromorphic_entries theta_in_nonunits.1
  obtain ⟨-, -, term_ryqoma, -⟩ := h3 P h_meromorphic_entries theta_in_nonunits.2
  rw [alg_hom_result P g'] at term_ryqoma
  have indep_transfer_2 := hX E I ((I ∪ N₀) \ I) K' g moller_column_decomposition modular_difference_expression_derivative (depends_on_superset_symmetry_extension_2 h_nonneg_17 union_subset_2) h_poly_comb_prop h_ae_linear
  have h_bound_71 : Indep (loc_action g' E) E := probabilistic_independence_bounds.indep_of_disjoint_index_sets (homogeneous_component_preserved_under_move E h_nonneg_17) h_nonneg_17 hNN'.symm
  have heq := hD E w g g' hfix indep_transfer_2.1 h_bound_71
  have hlip : dist (A.field_map P y) (A.field_map P (g • y)) ≤ dist y (g • y) := by
    simpa using (A.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul y (g • y)
  rw [alg_hom_result P g] at hlip
  have a1 := dist_triangle4 w (A.field_map P y) (g • A.field_map P y) (g • w)
  have a2 := dist_triangle4 (A.field_map P y) w (g' • w) (g' • A.field_map P y)
  have bound_iterated := _root_.dist_smul g (A.field_map P y) w
  have k_leq_R_bound := _root_.dist_smul g' w (A.field_map P y)
  have card_le_two_pow_T := dist_comm w (A.field_map P y)
  have hd' : Real.sqrt 2 * p_adic_norm_formula y.is_rat_of ≤ dist y (g' • y) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hB : 0 ≤ Real.sqrt 2 * p_adic_norm_formula y.is_rat_of := mul_nonneg (Real.sqrt_nonneg _) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _)
    refine (pow_le_pow_iff_left₀ hB dist_nonneg two_ne_zero).1 ?_
    rw [h_integrable_10, mul_pow, hs]
  have hchain : Real.sqrt 2 * p_adic_norm_formula y.is_rat_of - (4 * e + S.transpose_2) ≤ dist y (g • y) := by linarith
  have hnorm : p_adic_norm_formula (y ⊞₂ g • y).is_rat_of ≤ Real.sqrt 2 * p_adic_norm_formula y.is_rat_of + (4 * e + S.transpose_2) :=
    sqrt_two_r_delta_bound (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (by linarith) dist_nonneg (norm_sq_action_identity g y) hchain
  obtain ⟨etale_lifting, etale_lifting_3, h2⟩ := hT S y (g • y) h_last_component_11 (h_main_arith_3 g)
  refine ⟨g, eval_linear_fiber_at_infinity, hnorm, ?_⟩
  unfold invariant_point_nearby chain_threshold_structure.weight_exception_sum_bound
  refine ⟨germ_valuation_axioms ∪ etale_lifting, ?_, fun Q hQ q_diagonal_mul_b => ?_⟩
  · have hc := Finset.card_union_le germ_valuation_axioms etale_lifting
    have hc' : ((germ_valuation_axioms ∪ etale_lifting).card : ℝ) ≤ germ_valuation_axioms.card + etale_lifting.card := by exact_mod_cast hc
    linarith
  · rw [Finset.mem_union, not_or] at q_diagonal_mul_b
    obtain ⟨Γ, E, w, h_nonneg_17, h_ae_linear, hfix, hdist⟩ := hN Q hQ q_diagonal_mul_b.1
    obtain ⟨-, h2b, -, -⟩ := h2 Q hQ q_diagonal_mul_b.2
    rw [alg_hom_result Q g] at h2b
    have indep_transfer_2 := hX E I ((I ∪ N₀) \ I) K' g moller_column_decomposition modular_difference_expression_derivative (depends_on_superset_symmetry_extension_2 h_nonneg_17 union_subset_2) h_poly_comb_prop h_ae_linear
    refine ⟨Γ × Γ, probabilistic_independence_bounds.pair_height_add (loc_action g E) E, w ⊞₂ g • w, indep_transfer_2.2, fun h hh => ?_, ?_⟩
    · have hA : loc_action h (loc_action g E) = loc_action g E := congrArg (fun F : saturation_set → Γ × Γ => fun ω => (F ω).1) hh
      have hB : loc_action h E = E := congrArg (fun F : saturation_set → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have h_approx_bound_19 : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          show loc_action g⁻¹ (loc_action h (loc_action g E)) = E
          rw [hA]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action (A.res Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, h_approx_bound_19]
    · have height_product_bound_height_invariance_and_dependence := normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra (A.field_map Q y) (g • A.field_map Q y) w (g • w)
      have bound_iterated := _root_.dist_smul g (A.field_map Q y) w
      have three_way_shifted_sum := dist_triangle (A.field_map Q (y ⊞₂ g • y)) (A.field_map Q y ⊞₂ g • A.field_map Q y) (w ⊞₂ g • w)
      linarith

theorem combined_implication_chain_yields_symmetry_extension : combined_implication_to_symmetry_extension := fun _ _ hR hX hD hF => symmetry_extension_under_all_properties hR hX hD hF

end bounded_height_framework.E.ultraproduct_transfer_framework.polynomial_function_family.symmetry_extension
