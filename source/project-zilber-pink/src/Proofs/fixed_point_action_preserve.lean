import Proofs.analytic_fiber_lifting
import Proofs.diophantine_transfer_bounds_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.F
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers Matrix MvPolynomial
open matrix_quadratic_form_bounds.F (theta_specialization)
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix)
open approximation_growth_bounds.transcendence_degree.K (symplectic_structure)

open approximation_growth_bounds.power_inequality_bounds_2 approximation_growth_bounds.orbit_closure_filter approximation_growth_bounds.transcendence_degree.K in
theorem scaled_matrix_bound (f : symplectic_structure) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (action_preserves_subspace_and_rank : almost_complex_lattice_automorphic.F.axiom_equivariance) (main_bounded_result : approximate_eigenvector_condition) (fintype_index : refined_iterate_covering) (ho : automorphic_function_algebra) (embed_to_r_vector : automorphic_form_invariance_equiv) (fr : analytic_torsor_property) (galois_span : iterative_bound_property_covering_density_bounds) : analytic_homogeneous_polynomial_framework.spec_bounded_covering := by
  intro D M κ _ θ 𝒯 M0 block_matrix_type B ζ b C complex_norm_bound exists_integer_valued_element_sharing_kernel exists_decomposition hX hb hm Γ l g V hV
  classical
  have infimum_related_value := B.model
  have hno := (f.dimension_equals_height _ _ _ _ _ infimum_related_value).1
  have c := block_to_move_alt lv fintype_index ho embed_to_r_vector M0 hno (main_bounded_result D M κ θ 𝒯 M0 block_matrix_type B) l g
  have e : ring_like_structure_on_relation D.L D.y₀ Γ = matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (alternating_form D Γ) := funext fun W => propext (fr D Γ g W)
  have C_times_plus_T_pow : is_irreducible_component_irreducible_component_dimension_3 D.L D.y₀ Γ = matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (alternating_form D Γ) := by unfold is_irreducible_component_irreducible_component_dimension_3; rw [e]; rfl
  have e_maps_into_O : is_maximal_irreducible_in D.L D.y₀ Γ = matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (alternating_form D Γ) (schneider_transcendence_height D.L D.y₀ Γ) := by
    unfold is_maximal_irreducible_in codimension_irreducible_component_dimension_3 dim irreducible_chain_indices; rw [C_times_plus_T_pow]; rfl
  rw [e] at hV
  rw [e_maps_into_O]
  refine ⟨?_, fun δ d e K he hK hζ h_k_g_snd => ?_⟩
  · obtain ⟨δ, d, K, k, 𝒢, a, h⟩ := approximation_growth_bounds.exists_approximation_with_small_disagreement hno ((c.cl V).1 hV).1
    exact ⟨δ, 𝒢, fun P u => ⟨(a P u).1, fun _ => trivial⟩, h⟩
  have hK' : approximation_growth_bounds.transcendence_degree.has_transcendence_degree_transcendence_degree d K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
  obtain ⟨u, -, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, h_snd_bound, h_inv_pow6_lower⟩ := flatten_syntax_tree (M := 1) hb (by omega) hm
  have corollary_Q : 0 < b := by omega
  have hnum := fun e (he : 0 < e) => theta_ratio_finset (C := b * C (δ + 1) (2 * (8 * e * b)) * b) (c := C (δ + 1) (16 * b * e) + 1) corollary_Q he hK'.to_nat_primrec
    one_pos (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul double_submodule_via_product double_submodule_via_product) (Nat.le_succ _)) (by omega) u4 h_snd_bound
  have hO := fun e (he : 0 < e) => galois_span D M κ θ 𝒯 M0 block_matrix_type B b C (δ + 1) (8 * e * b) exists_decomposition (by positivity)
  obtain ⟨d₀, n₀, a1, -, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := hnum e he
  obtain ⟨d₁, -, -, k_leq_R_bound, card_le_two_pow_T, -⟩ := hnum 1 one_pos
  have fiber_count_indexed := cardinality_bound_finite_family_K f infimum_related_value exists_integer_valued_element_sharing_kernel one_pos hζ hK' h_k_g_snd corollary_Q hX (hO e he) a3 a1 a_le_t_minus_invR_times_J_with_Q
  have hfin : {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (theta_specialization θ) (specific_abbreviation D M) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) + 1)
    have := fiber_count_indexed s fun W hW => h1 hW
    omega
  have hq := fun W' => orbit_quotient_minimal_set_correspondence (W' := W') c.cl f.height_bound_implies_2 hno c.act c.box_projection_property (is_toric_image_set := specific_abbreviation D M) (nullstellensatz_hyp := schneider_transcendence_height D.L D.y₀ Γ) (by
      rintro _ ⟨U, a, b, rfl⟩ γ -
      obtain ⟨U', a', e⟩ := exists_image_cover lv (g γ.2) a
      exact ⟨U', a', e ▸ b.image _, (image_measure_invariance (p_adic_norm_formula lv) (g γ.2) _).trans (congrArg _ e)⟩)
    (fun S => by simpa only [group_span_via_action] using dense_set_propagation l S) (f.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ infimum_related_value exists_integer_valued_element_sharing_kernel).1 hV
  have hsub : {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (alternating_form D Γ) (schneider_transcendence_height D.L D.y₀ Γ) V W} ⊆ _ '' {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (theta_specialization θ) (specific_abbreviation D M) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, _, real_kth_root_bound he (ackermann_bound_by_A.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (power_inequality_u16c5 h_inv_pow6_lower (Nat.succ_pos _)) _))), ?_, fun W' hW' => ⟨?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (fiber_count_indexed _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (vec_2 D.n ℝ)), ∀ W, W ∈ s ↔ matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (theta_specialization θ) (specific_abbreviation D M) V W ∧
        matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) W = matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) W' :=
      ⟨hfin.toFinset.filter _, fun W => Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose Q q_bracket_bound pm_identity ev_negation_identity using fun j : Fin (matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) W' + 2) → κ => show ∃ Q, Q ≠ 0 ∧ complex_structure_matrix K.toSubfield
        (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) * ((Fintype.card κ + 1) * (1 * d₀) + 1)) Q ∧ ∀ τ ∈ W', eval (θ τ ∘ j) Q = 0 by
      choose! P p1 p2 two_pow_le_ack_three using fun W hW => (auxiliary_polynomial_and_height_bound f infimum_related_value exists_integer_valued_element_sharing_kernel one_pos hζ hK' h_k_g_snd corollary_Q hX (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
      choose! k matrix_right_inverse matrix_left_inverse using fun W hW => (p2 W hW).1
      refine ⟨∏ W ∈ s, P W, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, (Finset.sum_le_card_nsmul _ _ _ matrix_right_inverse).trans (Nat.mul_le_mul_right _
        (fiber_count_indexed s fun W hW => ((hs W).1 hW).1)), IsHomogeneous.prod s P k matrix_left_inverse⟩,
        approximation_growth_bounds.bounded_lattice_approximation.coeff_prod_in_subfield (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
      obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (two_pow_le_ack_three W ((hs W).2 ⟨h1, h3⟩) τ h2)
    refine ⟨_, ?_, filter_set_subset_of_base hW'.1.1, fun j => ⟨Q j, q_bracket_bound j, pm_identity j, ev_negation_identity j⟩, fun Z integer_matrix_one total_scale => ?_⟩
    · obtain ⟨τ, hτ⟩ := hW'.1.2.1
      obtain ⟨W, h1, -, h3⟩ := (hq W' hW').2 τ hτ
      refine h3.ge.trans (dimension_bound_via_homogeneous_polynomials f infimum_related_value h1.1 fun j => ?_)
      obtain ⟨i, i', n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by rw [Fintype.card_fin]; omega)
      exact ⟨MvPolynomial.X i - MvPolynomial.X i', 1, sub_ne_zero.2 fun z => n (X_injective z),
        (isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ i'), fun τ _ => by simp [e]⟩
    rw [supported_on_finset, C_times_plus_T_pow]
    refine ⟨⟨hW'.1, integer_matrix_one⟩, fun Y' ⟨one_le_y_x, y2⟩ le => by_contra fun z => ?_⟩
    have := strict_subset_increases_dim c.cl f.height_bound_implies_2 hno c.act c.box_projection_property hW'.1 one_le_y_x ⟨le, z⟩
    obtain ⟨Y, y, rfl⟩ := exists_preimage_under_gamma c.cl f.height_bound_implies_2 hno c.act c.box_projection_property one_le_y_x
    have d1 := dim_invariant_under_gamma_closure c.cl f.height_bound_implies_2 hno c.act c.box_projection_property ((c.cl W').1 hW'.1.1).2.le
    have block_extract_lower_right : Y ⊆ matrix_quadratic_form_bounds.F.theta_image_set (fun γ : Γ => multiplicative_action_instance γ.1) ⊤ Y := fun τ h => ⟨1, trivial, τ, h, (bounded_lattice_approximation.gl_rep_one τ).symm⟩
    have d2 := dim_gamma_image_equals_dim c.cl f.height_bound_implies_2 hno c.act c.box_projection_property y
    rw [matrix_quadratic_form_bounds.F.dim, dim_invariant_under_gamma_closure c.cl f.height_bound_implies_2 hno c.act c.box_projection_property ((c.cl _).1 one_le_y_x.1).2.le] at d2
    obtain ⟨ω', power_p_minus_one_in_closure⟩ := total_scale Y (block_extract_lower_right.trans y2) y
    exact ((congrArg sSup d1).trans_lt (this.trans_eq d2)).not_ge (dimension_bound_via_homogeneous_polynomials (w := matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) W') f infimum_related_value y fun j =>
      let ⟨P, p0, ⟨⟨k, _, h⟩, _⟩, p⟩ := power_p_minus_one_in_closure j; ⟨P, k, p0, h, p⟩)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, reduction_coordinate_height_dichotomy⟩ := (auxiliary_polynomial_and_height_bound f infimum_related_value exists_integer_valued_element_sharing_kernel one_pos hζ hK' h_k_g_snd corollary_Q hX (hO 1 one_pos) card_le_two_pow_T h1 rfl).2
    obtain ⟨-, PP, c, -, re, monomial_inverse_map⟩ := exists_decomposition
    refine ⟨_, group_span_via_action Γ _ ▸ h3 _ h4, auxiliary_analytic_bound lv action_preserves_subspace_and_rank l re (fun P h => (monomial_inverse_map P h).1) reduction_coordinate_height_dichotomy ?_⟩
    exact_mod_cast (bound_bN_squared corollary_Q hK'.to_nat_primrec (Nat.succ_pos _) double_submodule_via_product (by omega) k_leq_R_bound h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (power_inequality_u16c5 h_inv_pow6_lower (Nat.succ_pos _))) _)

end fast_growing_bounds_algebraic.F
