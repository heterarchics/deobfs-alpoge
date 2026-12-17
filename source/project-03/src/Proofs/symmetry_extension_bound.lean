import Proofs.orbit_symmetry_extension
import Proofs.color_move_energy_invariance
import Proofs.orthogonal_pair_projection
import Proofs.step_function_copair_integral
import Proofs.sup_convolution_lattice

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultraproduct_transfer_framework.approximation_transfer_3.symmetry_extension
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.ultraproduct_transfer_framework

theorem proj2_add_homomorphism {L : Type*} [valued_complete_lattice L] (u v : step_function_structure_entropy_decomposition_determinant L) : u.shift_by_neg_mean ⊞₂ v.shift_by_neg_mean = (u ⊞₂ v).shift_by_neg_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm,
    step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

theorem depends_on_superset_symmetry_extension_2 {Γ : Type} {E : product_finite_type → Γ} {J J' : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn E (J : Set pair_index_type_entropy_decomposition_determinant)) (left_kernel_of_one_minus_eps : J ⊆ J') :
    DependsOn E (J' : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ hx => h fun i hi => hx i (Finset.mem_coe.2 (left_kernel_of_one_minus_eps (Finset.mem_coe.1 hi)))

theorem submodule_order_embedding {ι : Type} (W : Finset ι) (q : ι → Finset pair_index_type_entropy_decomposition_determinant → Prop)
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

theorem sqrt_two_r_delta_bound {X r D δ : ℝ} (h_log_height_nonneg_4 : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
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
  exact (pow_le_pow_iff_left₀ h_log_height_nonneg_4 hB two_ne_zero).1 hsq

theorem norm_sq_action_identity {A : adelic_structure} (g : exists_renaming_subgroup) (y : A.M.F) :
    norm_from_origin (y ⊞₂ g • y).shift_by_neg_mean ^ 2 = 4 * norm_from_origin y.shift_by_neg_mean ^ 2 - dist y (g • y) ^ 2 := by
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.mass
  have hnm : norm_from_origin (g • y).shift_by_neg_mean = norm_from_origin y.shift_by_neg_mean := partition_degree_bounds.invariant_under_move_energy_approximation_bounds g y
  have h_sieve_weight : (g • y).step_mean = y.step_mean := admissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action A.toadmissible_structure_entropy_decomposition_determinant g y
  have e1 := normed_smul_metric_space.norm_add_sq_x y.shift_by_neg_mean (g • y).shift_by_neg_mean
  have e2 := normed_smul_metric_space.dist_sq_formula_geodesic_square_embedding y.shift_by_neg_mean (g • y).shift_by_neg_mean
  have eval_rename_sum_inr_eq_aeval_map : dist y (g • y) ^ 2 = dist y.shift_by_neg_mean (g • y).shift_by_neg_mean ^ 2 := by
    rw [step_function_structure_entropy_decomposition_determinant.dist_sq_projection_decomposition hm y (g • y), h_sieve_weight]; ring
  rw [← proj2_add_homomorphism]
  rw [hnm] at e1 e2
  linarith

theorem symmetry_extension_under_all_properties (hR : master_conjunction_of_all_properties_sieve_approximation_implications) (hX : independence_transfer_property) (hD : isometric_orbit_distance_equality_axioms_hypotheses_approximation_properties_2) (hF : orbit_displacement_existence_axioms_hypotheses_approximation_properties_2) : iterative_displacement_reduction := by
  classical
  have hT : transcendence_height_bounds := hR.2.2.2.1
  have h_extend_scalars_2 : unit_scalar_preserves_smoothness_and_degree := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro A d n S I y e m h_last_component_9 h_intro_var_22 he sieve_card_bound
  obtain ⟨evaluate_at_onepoint, h_mem_filter_4, h_d_eq_eval⟩ := id h_last_component_9
  have h_main_arith_2 : ∀ g : exists_renaming_subgroup, S.main_arithmetic_geometry_results (g • y) := fun g => by
    obtain ⟨a, b, c⟩ := h_extend_scalars_2 d y S.quadratic_fourier_condition g evaluate_at_onepoint h_mem_filter_4
    exact (show A.finite_step_range_condition (g • y) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g • y) S.quadratic_fourier_condition ∧ d.D (g • y) ≤ S.hensel_lift_main from ⟨a, b, c.le.trans h_d_eq_eval⟩)
  have pred_trace : 0 ≤ S.alg_ev_map := Real.sqrt_nonneg _
  have alg_hom_result : ∀ (P : Nat.Primes) (k : exists_renaming_subgroup), A.res_functorial_map P (k • y) = k • A.res_functorial_map P y := fun P k => A.equivariant_under_to P k y
  obtain ⟨sl2_triple_module_conversion, hB1, h1⟩ := h_intro_var_22
  obtain ⟨N₀, hN₀⟩ := submodule_order_embedding S.W (fun P J => P ∉ sl2_triple_module_conversion → ∃ (Γ : Type) (E : product_finite_type → Γ) (w : (A.res P).M.F),
      DependsOn E (J : Set pair_index_type_entropy_decomposition_determinant) ∧ Indep E (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) ∧ (∀ h : exists_renaming_subgroup, loc_rename h E = E → h • w = w) ∧
      dist (A.res_functorial_map P y) w ≤ e)
    (fun P J J' left_kernel_of_one_minus_eps hq hP => by
      obtain ⟨Γ, E, w, hE, h_prod_bound_2⟩ := hq hP
      exact ⟨Γ, E, w, depends_on_superset_symmetry_extension_2 hE left_kernel_of_one_minus_eps, h_prod_bound_2⟩)
    (fun P hP => by
      by_cases theta_in_nonunits : P ∈ sl2_triple_module_conversion
      · exact ⟨∅, fun h => absurd theta_in_nonunits h⟩
      · obtain ⟨Γ, E, w, h_ae_linear, hfix, hdist⟩ := h1 P hP theta_in_nonunits
        obtain ⟨J, left_kernel_of_one_minus_eps⟩ := h_ae_linear.1
        exact ⟨J, fun _ => ⟨Γ, E, w, left_kernel_of_one_minus_eps, h_ae_linear, hfix, hdist⟩⟩)
  have hN : ∀ P ∈ S.W, P ∉ sl2_triple_module_conversion → ∃ (Γ : Type) (E : product_finite_type → Γ) (w : (A.res P).M.F),
      DependsOn E ((I ∪ N₀ : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) ∧ Indep E (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) ∧
      (∀ h : exists_renaming_subgroup, loc_rename h E = E → h • w = w) ∧ dist (A.res_functorial_map P y) w ≤ e := fun P hP theta_in_nonunits => by
    obtain ⟨Γ, E, w, hE, h_prod_bound_2⟩ := hN₀ P hP theta_in_nonunits
    exact ⟨Γ, E, w, depends_on_superset_symmetry_extension_2 hE Finset.subset_union_right, h_prod_bound_2⟩
  obtain ⟨g, K', hK', h_poly_comb_prop⟩ := probabilistic_independence_bounds.exists_disjoint_renaming ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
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
  obtain ⟨g', N', hNN', h_integrable_4, homogeneous_component_preserved_under_move⟩ := hF y evaluate_at_onepoint (I ∪ N₀)
  obtain ⟨complex_p_adic_instances, p_adic_instances, h3⟩ := hT S y (g' • y) h_last_component_9 (h_main_arith_2 g')
  obtain ⟨P, h_meromorphic_entries, theta_in_nonunits⟩ : ∃ P ∈ S.W, P ∉ sl2_triple_module_conversion ∪ complex_p_adic_instances := by
    by_contra hno
    push_neg at hno
    have hc1 := Finset.card_le_card (show S.W ⊆ sl2_triple_module_conversion ∪ complex_p_adic_instances from fun P hP => hno P hP)
    have norm_inv_two_complex_le_one := Finset.card_union_le sl2_triple_module_conversion complex_p_adic_instances
    have hc : (S.W.card : ℝ) ≤ sl2_triple_module_conversion.card + complex_p_adic_instances.card := by exact_mod_cast hc1.trans norm_inv_two_complex_le_one
    have h0 : (0 : ℝ) ≤ complex_p_adic_instances.card := Nat.cast_nonneg _
    linarith
  rw [Finset.mem_union, not_or] at theta_in_nonunits
  obtain ⟨Γ, E, w, h_nonneg_14, h_ae_linear, hfix, hdist⟩ := hN P h_meromorphic_entries theta_in_nonunits.1
  obtain ⟨-, -, term_jodatb, -⟩ := h3 P h_meromorphic_entries theta_in_nonunits.2
  rw [alg_hom_result P g'] at term_jodatb
  have indep_transfer_2 := hX E I ((I ∪ N₀) \ I) K' g moller_column_decomposition modular_difference_expression_derivative (depends_on_superset_symmetry_extension_2 h_nonneg_14 union_subset_2) h_poly_comb_prop h_ae_linear
  have h_bound_68 : Indep (loc_rename g' E) E := probabilistic_independence_bounds.indep_of_disjoint_supports_probabilistic_independence_bounds (homogeneous_component_preserved_under_move E h_nonneg_14) h_nonneg_14 hNN'.symm
  have heq := hD E w g g' hfix indep_transfer_2.1 h_bound_68
  have hlip : dist (A.res_functorial_map P y) (A.res_functorial_map P (g • y)) ≤ dist y (g • y) := by
    simpa using (A.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul y (g • y)
  rw [alg_hom_result P g] at hlip
  have a1 := dist_triangle4 w (A.res_functorial_map P y) (g • A.res_functorial_map P y) (g • w)
  have a2 := dist_triangle4 (A.res_functorial_map P y) w (g' • w) (g' • A.res_functorial_map P y)
  have exponential_size_bound := _root_.dist_smul g (A.res_functorial_map P y) w
  have product_le_exponential := _root_.dist_smul g' w (A.res_functorial_map P y)
  have card_le_two_pow_threshold := dist_comm w (A.res_functorial_map P y)
  have hd' : Real.sqrt 2 * norm_from_origin y.shift_by_neg_mean ≤ dist y (g' • y) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hB : 0 ≤ Real.sqrt 2 * norm_from_origin y.shift_by_neg_mean := mul_nonneg (Real.sqrt_nonneg _) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_2 _)
    refine (pow_le_pow_iff_left₀ hB dist_nonneg two_ne_zero).1 ?_
    rw [h_integrable_4, mul_pow, hs]
  have hchain : Real.sqrt 2 * norm_from_origin y.shift_by_neg_mean - (4 * e + S.alg_ev_map) ≤ dist y (g • y) := by linarith
  have hnorm : norm_from_origin (y ⊞₂ g • y).shift_by_neg_mean ≤ Real.sqrt 2 * norm_from_origin y.shift_by_neg_mean + (4 * e + S.alg_ev_map) :=
    sqrt_two_r_delta_bound (normed_smul_metric_space.norm_nonneg_normed_cone_structure_2 _) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_2 _) (by linarith) dist_nonneg (norm_sq_action_identity g y) hchain
  obtain ⟨etale_lifting, etale_lifting_3, h2⟩ := hT S y (g • y) h_last_component_9 (h_main_arith_2 g)
  refine ⟨g, eval_linear_fiber_at_infinity, hnorm, ?_⟩
  unfold bounded_by_product_decomp chain_threshold_structure.almost_every_def
  refine ⟨sl2_triple_module_conversion ∪ etale_lifting, ?_, fun Q hQ q_diagonal_mul_b => ?_⟩
  · have hc := Finset.card_union_le sl2_triple_module_conversion etale_lifting
    have hc' : ((sl2_triple_module_conversion ∪ etale_lifting).card : ℝ) ≤ sl2_triple_module_conversion.card + etale_lifting.card := by exact_mod_cast hc
    linarith
  · rw [Finset.mem_union, not_or] at q_diagonal_mul_b
    obtain ⟨Γ, E, w, h_nonneg_14, h_ae_linear, hfix, hdist⟩ := hN Q hQ q_diagonal_mul_b.1
    obtain ⟨-, h2b, -, -⟩ := h2 Q hQ q_diagonal_mul_b.2
    rw [alg_hom_result Q g] at h2b
    have indep_transfer_2 := hX E I ((I ∪ N₀) \ I) K' g moller_column_decomposition modular_difference_expression_derivative (depends_on_superset_symmetry_extension_2 h_nonneg_14 union_subset_2) h_poly_comb_prop h_ae_linear
    refine ⟨Γ × Γ, probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (loc_rename g E) E, w ⊞₂ g • w, indep_transfer_2.2, fun h hh => ?_, ?_⟩
    · have hA : loc_rename h (loc_rename g E) = loc_rename g E := congrArg (fun F : product_finite_type → Γ × Γ => fun ω => (F ω).1) hh
      have hB : loc_rename h E = E := congrArg (fun F : product_finite_type → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have h_approx_bound_9 : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          show loc_rename g⁻¹ (loc_rename h (loc_rename g E)) = E
          rw [hA]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action (A.res Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, h_approx_bound_9]
    · have height_product_bound_height_invariance_and_dependence := normed_smul_metric_space.shift_isometry (A.res_functorial_map Q y) (g • A.res_functorial_map Q y) w (g • w)
      have exponential_size_bound := _root_.dist_smul g (A.res_functorial_map Q y) w
      have triangular_map := dist_triangle (A.res_functorial_map Q (y ⊞₂ g • y)) (A.res_functorial_map Q y ⊞₂ g • A.res_functorial_map Q y) (w ⊞₂ g • w)
      linarith

theorem combined_implication_chain_yields_symmetry_extension : combined_implication_to_symmetry_extension := fun _ _ hR hX hD hF => symmetry_extension_under_all_properties hR hX hD hF

end bounded_height_framework.E.ultraproduct_transfer_framework.approximation_transfer_3.symmetry_extension
