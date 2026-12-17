import Proofs.subset_extension_independence
import Proofs.finite_support_displacement
import Proofs.shift_projection_commutes
import Proofs.color_move_energy_invariance
import Proofs.orthogonal_pair_projection
import Proofs.step_function_copair_integral
import Proofs.sup_convolution_lattice
import Proofs.transposition_swap_involution
import Proofs.lattice_approximation_conjunction

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.group_action_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

private theorem monotone_family_simultaneous_witness {ι : Type} (W : Finset ι) (q : ι → Finset pair_index_type_entropy_decomposition_determinant → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset pair_index_type_entropy_decomposition_determinant, ∀ i ∈ W, q i N := by
  classical
  choose! J left_kernel_of_one_minus_eps using h
  exact ⟨W.sup J, fun i hi => mono i _ _ (Finset.le_sup hi) (left_kernel_of_one_minus_eps i hi)⟩

private theorem circle_geometry_inequality {X r D δ : ℝ} (hX : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) :
    X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  refine (pow_le_pow_iff_left₀ hX (by positivity) two_ne_zero).1 ?_
  rcases le_total δ (Real.sqrt 2 * r) with hc | hc
  · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 hc) hD 2, mul_nonneg (mul_nonneg hs0 hr) hδ]
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr, sq_nonneg D]

private theorem parallelogram_law_for_group_action {A : adelic_structure} (g : exists_renaming_subgroup) (y : A.M.F) :
    norm_from_origin (y ⊞₂ g • y).shift_by_neg_mean ^ 2 = 4 * norm_from_origin y.shift_by_neg_mean ^ 2 - dist y (g • y) ^ 2 := by
  have top_val_eq : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.mass
  have h_red : norm_from_origin (g • y).shift_by_neg_mean = norm_from_origin y.shift_by_neg_mean := partition_degree_bounds.invariant_under_move_energy_approximation_bounds g y
  have h_sieve_weight : (g • y).step_mean = y.step_mean := admissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action A.toadmissible_structure_entropy_decomposition_determinant g y
  have height_product_bound_height_invariance_and_dependence := normed_smul_metric_space.norm_add_sq_x y.shift_by_neg_mean (g • y).shift_by_neg_mean
  have hdist := normed_smul_metric_space.dist_sq_formula_geodesic_square_embedding y.shift_by_neg_mean (g • y).shift_by_neg_mean
  have h_val_ideal : dist y (g • y) ^ 2 = dist y.shift_by_neg_mean (g • y).shift_by_neg_mean ^ 2 := by
    rw [step_function_structure_entropy_decomposition_determinant.dist_sq_projection_decomposition top_val_eq y (g • y), h_sieve_weight]
    ring
  rw [← multivariate_polynomial_homogeneous.step_function_projection.add_op_commutes_with_projection]
  rw [h_red] at height_product_bound_height_invariance_and_dependence hdist
  linarith

theorem main_result_from_hypothesis_instance (hR : lattice_approximation.main_conjunction_of_thirty_three_properties) : step_improvement_prop := by
  classical
  obtain ⟨-, -, -, hT, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, h_main_arith_2, -⟩ := hR
  intro A d n S I y e m h_last_component_2 ⟨B₁, hB₁, box_extension_bound⟩ he sieve_card_bound
  have main_arith_result_2 : ∀ g : exists_renaming_subgroup, S.is_meet_generated (g • y) := fun g => by
    obtain ⟨evaluate_at_onepoint, hInt, hD⟩ := h_last_component_2
    obtain ⟨h₁, h₂, h₃⟩ := h_main_arith_2 d y S.sum_abs_finset g evaluate_at_onepoint hInt
    exact ⟨h₁, h₂, h₃.le.trans hD⟩
  have pred_trace : 0 ≤ S.beta_real_definition := Real.sqrt_nonneg _
  have h_main_bound_2 (P : Nat.Primes) (k : exists_renaming_subgroup) : A.res_functorial_map P (k • y) = k • A.res_functorial_map P y := A.equivariant_under_to P k y
  have hcard (B B' : Finset Nat.Primes) (h : (B.card : ℝ) ≤ m) (h' : (B'.card : ℝ) ≤ S.alpha_real_definition) :
      ((B ∪ B').card : ℝ) ≤ m + S.alpha_real_definition := by
    have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le B B'
    linarith
  obtain ⟨N₀, hN₀⟩ := monotone_family_simultaneous_witness S.prime_count_in_range (fun P J => P ∉ B₁ → ∃ (Γ : Type) (E : product_finite_type → Γ)
      (w : (A.res P).M.F), DependsOn E ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) ∧
        Indep E (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) ∧ (∀ h : exists_renaming_subgroup, loc_rename h E = E → h • w = w) ∧ dist (A.res_functorial_map P y) w ≤ e)
    (fun P J J' left_kernel_of_one_minus_eps hq hP => by
      obtain ⟨Γ, E, w, hE, hw⟩ := hq hP
      exact ⟨Γ, E, w, hE.mono (Finset.coe_subset.2 (Finset.union_subset_union_right left_kernel_of_one_minus_eps)), hw⟩)
    (fun P hP => by
      by_cases theta_in_nonunits : P ∈ B₁
      · exact ⟨∅, fun h => (h theta_in_nonunits).elim⟩
      obtain ⟨Γ, E, w, h_ae_linear, hfix, hdist⟩ := box_extension_bound P hP theta_in_nonunits
      obtain ⟨J, left_kernel_of_one_minus_eps⟩ := h_ae_linear.1
      exact ⟨J, fun _ => ⟨Γ, E, w, left_kernel_of_one_minus_eps.mono (Finset.coe_subset.2 Finset.subset_union_right), h_ae_linear,
        hfix, hdist⟩⟩)
  set K := N₀ \ I
  have hIK : I ∪ K = I ∪ N₀ := Finset.union_sdiff_self_eq_union
  obtain ⟨g, K', hK', h_poly_comb_prop⟩ := probabilistic_independence_bounds.exists_disjoint_renaming K I
  have hKK' : Disjoint K' K := (Finset.disjoint_union_right.1 hK').1
  have w_param : Disjoint I (K ∪ K') := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_sdiff, (Finset.disjoint_union_right.1 hK').2.symm⟩
  have qj_le_kappa_qu {Γ : Type} {E : product_finite_type → Γ} (hE : DependsOn E ((I ∪ N₀ : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant))
      (h_ae_linear : Indep E (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I)) :=
    independence_preserved_under_twisting E I K K' g w_param hKK' (by rwa [hIK]) h_poly_comb_prop h_ae_linear
  obtain ⟨g', N', hNN', h_integrable_3, homogeneous_component_preserved_under_move⟩ := displacement_existence_prop_main y h_last_component_2.1 (I ∪ N₀)
  obtain ⟨B₃, h_b3_exists, h₃⟩ := hT S y (g' • y) h_last_component_2 (main_arith_result_2 g')
  obtain ⟨P, h_meromorphic_entries, theta_in_nonunits⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₃) (t := S.prime_count_in_range) <|
      by
    have : ((B₁ ∪ B₃).card : ℝ) < S.prime_count_in_range.card := by
      linarith [hcard B₁ B₃ hB₁ h_b3_exists, (Nat.cast_nonneg _ : (0 : ℝ) ≤ B₃.card).trans h_b3_exists]
    exact_mod_cast this
  rw [Finset.mem_union, not_or] at theta_in_nonunits
  obtain ⟨Γ, E, w, h_nonneg_8, h_ae_linear, hfix, hdist⟩ := hN₀ P h_meromorphic_entries theta_in_nonunits.1
  obtain ⟨-, -, h_extract, -⟩ := h₃ P h_meromorphic_entries theta_in_nonunits.2
  rw [h_main_bound_2 P g'] at h_extract
  have heq := distance_invariance_under_stabilizer_twists E w g g' hfix (qj_le_kappa_qu h_nonneg_8 h_ae_linear).1
    (probabilistic_independence_bounds.indep_of_disjoint_supports_probabilistic_independence_bounds (homogeneous_component_preserved_under_move E h_nonneg_8) h_nonneg_8 hNN'.symm)
  have hlip : dist (A.res_functorial_map P y) (g • A.res_functorial_map P y) ≤ dist y (g • y) := by
    simpa [h_main_bound_2] using (A.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul y (g • y)
  have a₁ := dist_triangle4 w (A.res_functorial_map P y) (g • A.res_functorial_map P y) (g • w)
  have a₂ := dist_triangle4 (A.res_functorial_map P y) w (g' • w) (g' • A.res_functorial_map P y)
  have b₁ := dist_smul g (A.res_functorial_map P y) w
  have b₂ := dist_smul g' w (A.res_functorial_map P y)
  have b₃ := dist_comm w (A.res_functorial_map P y)
  have weight_lower_bound : Real.sqrt 2 * norm_from_origin y.shift_by_neg_mean ≤ dist y (g' • y) := by
    have h₀ : 0 ≤ Real.sqrt 2 * norm_from_origin y.shift_by_neg_mean := mul_nonneg (Real.sqrt_nonneg _) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_2 _)
    refine (pow_le_pow_iff_left₀ h₀ dist_nonneg two_ne_zero).1 ?_
    rw [h_integrable_3, mul_pow, Real.sq_sqrt (by norm_num)]
  have hnorm : norm_from_origin (y ⊞₂ g • y).shift_by_neg_mean ≤ Real.sqrt 2 * norm_from_origin y.shift_by_neg_mean + (4 * e + S.beta_real_definition) :=
    circle_geometry_inequality (normed_smul_metric_space.norm_nonneg_normed_cone_structure_2 _) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_2 _) (by linarith)
      (parallelogram_law_for_group_action g y) (by linarith)
  obtain ⟨B₂, hB₂, h₂⟩ := hT S y (g • y) h_last_component_2 (main_arith_result_2 g)
  refine ⟨g, ⟨K ∪ K', w_param, (probabilistic_independence_bounds.related_by_perm_on_finset.renaming h_poly_comb_prop).1⟩, hnorm, B₁ ∪ B₂, hcard B₁ B₂ hB₁ hB₂,
    fun Q hQ q_diagonal_mul_b => ?_⟩
  rw [Finset.mem_union, not_or] at q_diagonal_mul_b
  obtain ⟨Γ, E, w, h_nonneg_8, h_ae_linear, hfix, hdist⟩ := hN₀ Q hQ q_diagonal_mul_b.1
  obtain ⟨-, height_product_bound_height_invariance_and_dependence, -, -⟩ := h₂ Q hQ q_diagonal_mul_b.2
  rw [h_main_bound_2 Q g] at height_product_bound_height_invariance_and_dependence
  refine ⟨Γ × Γ, probabilistic_independence_bounds.shifted_pair (loc_rename g E) E, w ⊞₂ g • w, (qj_le_kappa_qu h_nonneg_8 h_ae_linear).2, fun h hh => ?_, ?_⟩
  · have h_witt_in_filter : loc_rename h (loc_rename g E) = loc_rename g E := congrArg (fun F ω => (F ω).1) hh
    have hw : h • w = w := hfix h (congrArg (fun F ω => (F ω).2) hh)
    have h_approx_bound_5 : h • g • w = g • w := by
      have hc := hfix (g⁻¹ * h * g) <| by
        change loc_rename g⁻¹ (loc_rename h (loc_rename g E)) = E
        rw [h_witt_in_filter]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω)
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hc
    exact (admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action (A.res Q) h w (g • w)).trans (congrArg₂ (· ⊞₂ ·) hw h_approx_bound_5)
  · have := normed_smul_metric_space.shift_isometry (A.res_functorial_map Q y) (g • A.res_functorial_map Q y) w (g • w)
    have := dist_smul g (A.res_functorial_map Q y) w
    linarith [dist_triangle (A.res_functorial_map Q (y ⊞₂ g • y)) (A.res_functorial_map Q y ⊞₂ g • A.res_functorial_map Q y) (w ⊞₂ g • w)]

end multivariate_polynomial_homogeneous.group_action_approximation
