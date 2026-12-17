import Proofs.theta_series_equivalence
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical)
open MvPolynomial (eval)
open matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def (shift_indicator_def main_hypotheses_diophantine_bounded_span main_theorem_statement_diophantine_bounded_span)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem continuous_embedding {G : ℕ} : Continuous (restrict_upper : triplet_structure G → upper_triangle_function G) := continuous_pi fun p => continuous_id.matrix_elem p.1.1 p.1.2

set_option maxHeartbeats 1000000 in
theorem main_theorem_many_hypotheses_height_bounds_and_theta_series_approximation (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (le_H_plus_one_times_pi : gram_matrix_determinant) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (fourier_transform_sum_b_identity : pairing_axiom) (block_sign_matrix : good_uniformization_hypotheses.exists_representations_on_product) (ht : kronecker_product_existence)
    (pair_four_eq_neg_2 : good_uniformization_hypotheses.residue_ring_homomorphism) (mon : good_uniformization_hypotheses.analytic_selection_on_convex_set) (lie_subalg_existence : good_uniformization_hypotheses.lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_3) (equiv_preserves_unit_coordinate : group_action_bounds) (ch : arc_relation_property) (combined_theorem_implication_instance : nilpotent_periodic_statement) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms)
    (card_bound_2 : pair_product_compatibility_axioms) (main_existence_under_covering_and_analytic_lift : main_existence_statement_height_bounds_and_theta_series_approximation_4) (rat_span_cond : lie_algebra_rational_span_condition) (combined_gauge_map : main_theorem_statement_diophantine_bounded_span) : main_decomposition_proposition := by
  intro g r c₀ d _
  obtain ⟨c₁, main_existence_under_covering_and_analytic_lift⟩ := main_existence_under_covering_and_analytic_lift
  obtain ⟨c₂, g2⟩ := exists_exponent_bound_for_shifted_element l1 choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed galois_division_valuation g r
  obtain ⟨c₃, eta2_over_eta3_cubed⟩ := exists_exponent_bound_for_shifted_element l1 choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed galois_division_valuation (g + g) (r + r)
  obtain ⟨c₄, combined_gauge_map⟩ := combined_gauge_map (g + g) (r + r) c₀
  obtain ⟨C, hC, make_tuple⟩ := uniform_bound_conjugation choice_q_H_pi_bound equiv_preserves_unit_coordinate (g + r)
  obtain ⟨c, hc⟩ := polynomial_growth_bound_height_bounds_and_theta_series_approximation c₀ c₁ (c₂ + c₃ + 1) c₄ C
  refine ⟨c, fun X e _ h S Γ ρ hX hz matrix_map_subtype => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨⟨π, hF⟩, ⟨π₂, hπ₂, hF₂⟩, h_nat_degree_bound_3⟩ := componentwise_approximation matrix_map_subtype choice_q_H_pi_bound le_H_plus_one_times_pi delta_eq_difference h_main_implication group_action_cocycle fourier_transform_sum_b_identity block_sign_matrix ht pair_four_eq_neg_2 mon lie_subalg_existence double_poly_map ad_J_is_idempotent_cubed card_bound_2 rat_span_cond
  have hW : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
  obtain ⟨lam, is_homogeneous_2⟩ : ∃ lam : ℝ, lam = X * X ^ c₁ := ⟨_, rfl⟩
  have bound_monotone_exponent := fun p (hp : p ∈ S) => scaled_sym_membership matrix_map_subtype ad_J_is_idempotent_cubed card_bound_2 hp hW
  obtain ⟨s, y, n, β, affine_transform, T, A, b, o, σ, a, k, P0, ball_bounded_prop, h_ratio_le, h_theta_param, hc0, hR, h_sigma_beta, has_deriv_at_smul_single, log_height_rational_bound, hgen, hk, hch, hE⟩ :=
    main_existence_under_covering_and_analytic_lift _ _ d e X h S Γ (lmap_domain_finsupp (g := g + g) (r := r + r) (lam + 1)) Γ.subtype hX' matrix_map_subtype.size hz matrix_map_subtype.block_to_move_alt matrix_map_subtype.conn matrix_map_subtype.bounded_cover
      ⟨fun _ _ => analyticAt_id.add analyticAt_const, fun p hp h2 => show sym _ ∈ symm_implies _ by
        rw [sym_imaginary_shift, is_homogeneous_2]; exact up_succ_positive_definite (matrix_map_subtype.fromBlocks_2 p hp).1 (pos_semi_def_of_up_from_positive_definite (bound_monotone_exponent p hp h2).1), fun γ p hp => by
        show _ = restrict_upper (multiplicative_action_instance γ.1.1 (sym (lmap_domain_finsupp (g := g + g) (r := r + r) (lam + 1) p.2.1)))
        rw [sym_imaginary_shift, up, (galois_action_on choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed (gamma_component_satisfies_condition matrix_map_subtype card_bound_2 γ) (matrix_map_subtype.fromBlocks_2 p hp).1).2.2 _ (embed_identity_symmetric _)]
        rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = _ := ⟨_, rfl⟩
  replace hc := hc X Y hX' hY
  rw [← is_homogeneous_2] at bound_monotone_exponent hY
  have p_adic_prime_nonzero : 0 ≤ lam := by rw [is_homogeneous_2]; positivity
  clear is_homogeneous_2
  generalize (X : ℝ) ^ c₁ = W at *
  have v0 : 0 ≤ (X + W) ^ c₀ := by positivity
  obtain ⟨V₀, hV⟩ : ∃ V₀ : ℝ, V₀ = (X + W) ^ c₀ + lam + 1 := ⟨_, rfl⟩
  rw [← hV] at hY
  push_cast at hY
  have v2 : 0 ≤ c₂ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have v3 : 0 ≤ c₃ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have y0_in_domain_X : 0 ≤ Y ^ c₄ := pow_nonneg (by linarith) _
  have k_leq_R_bound : 2 ≤ Real.exp V₀ := by linarith [Real.add_one_le_exp V₀]
  have reindex_family_via_equiv_structure_transfer_via_reindexing : |lam + 1| ≤ Real.exp V₀ := by rw [abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp V₀]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (W + 2 * X + 2) := ⟨_, rfl⟩
  have matrix_right_inverse : 1 ≤ K := hK ▸ Real.one_le_exp (by linarith)
  have kappa_injective : 0 ≤ K := by linarith
  have matrix_left_inverse : 1 ≤ K * K := one_le_mul_of_one_le_of_one_le matrix_right_inverse matrix_right_inverse
  have h_key_result_5 : 1 ≤ K * K * (K * K) := one_le_mul_of_one_le_of_one_le matrix_left_inverse matrix_left_inverse
  have mul_W_is_zero : Real.exp W ≤ K := hK ▸ Real.exp_le_exp.2 (by linarith)
  have fin : C * Real.exp V₀ ^ c₂ * (K * K * (K * K)) ≤ 2 ^ X ^ c := by
    refine le_trans ?_ (exp_le_two_pow (t := C + c₂ * V₀ + 4 * (W + 2 * X + 2)) (by push_cast; linarith))
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, hK, ← Real.exp_add, ← Real.exp_add]
    gcongr
    · linarith [Real.add_one_le_exp C]
    · linarith
  let F : Bool → upper_triangle_function (exists_renaming_subgroup g r) → upper_triangle_function (g + r) := fun j v => sym_submatrix_restrict (fintype_index j) (lmap_domain_finsupp (g := g + g) (r := r + r) (lam + 1) v)
  have sF : ∀ j v, sym (F j v) = up (lam + 1) (coordinate_growth_bound j v) := fun j v => by
    simp only [F]; rw [sym_of_sym_submatrix_restrict, sym_imaginary_shift, up_submatrix_block_diag]; rfl
  have cF : ∀ j v, F j v = restrict_upper (up (lam + 1) (coordinate_growth_bound j v)) := fun j v => by rw [← sF, ((delta_eq_difference _).2.1 _).1]
  have bound_A_by_F : ∀ j v, AnalyticAt ℂ (F j) v := fun j v => (sym_submatrix_restrict_analytic _ _).comp (analyticAt_id.add analyticAt_const)
  have mF : ∀ p ∈ S, ‖p.1‖ ≤ Real.exp W → ∀ j, up (lam + 1) (coordinate_growth_bound j p.2.1) ∈ symm_implies (g + r) := fun p hp h2 j =>
    up_succ_positive_definite (boolean_action_preserves_set matrix_map_subtype card_bound_2 hp j) (pos_semi_def_of_up_from_positive_definite ((bound_monotone_exponent p hp h2).2 j))
  have lift_upper_half_plane : ∀ p ∈ S, ∀ (γ : Γ) j, up (lam + 1) (coordinate_growth_bound j (extend_action γ.1 p.2.1)) = multiplicative_action_instance (ρ j γ).1 (up (lam + 1) (coordinate_growth_bound j p.2.1)) :=
    fun p hp γ j => by
      rw [boolean_action_commutes_with_twist matrix_map_subtype group_action_cocycle card_bound_2 γ hp, up, up, (galois_action_on choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed ((matrix_map_subtype.grp γ).2.2 j) (boolean_action_preserves_set matrix_map_subtype card_bound_2 hp j)).2.2 _ (embed_identity_symmetric _)]
  have analytic_section_result : ∀ i, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, (zero_t s y u, β i u) ∈ S := fun i => (P0.commutator_x i).2
  have hM := fun i j => combined_theorem_implication_instance (g + r) (affine_transform i) (fun u => F j (β i u).1) (ρ j (T i))
    (fun u hu => (bound_A_by_F j _).comp (analytic_fst_projection (P0.commutator_x i).1 u hu))
    (fun u hu => show sym _ ∈ symm_implies _ by rw [sF]; exact mF _ (analytic_section_result i u hu) (ball_bounded_prop u hu) j) (P0.affine_transform i).1 (rho_action_nonvanishing matrix_map_subtype j _)
    fun u hu => by
      rw [(P0.affine_transform i).2.2 u hu, extend_action, sF, cF]
      exact congrArg restrict_upper (lift_upper_half_plane _ (analytic_section_result i u hu) (T i) j)
  obtain ⟨h₀, n₀⟩ := has_deriv_at_smul_single 0 (mem_ball_self h_theta_param.1)
  have r₀ := log_height_rational_bound 0 1 one_pos zero_le_one
  rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at r₀
  choose α hα card_le_g_pow using (matrix_map_subtype.arithmetic_condition_from_level_orbit_closure_and_subspace_codimension W (by linarith) _ h₀ r₀).2
  replace card_le_g_pow : ∀ j, shift_le_out (Real.exp V₀) (to_onnf_abbrev (multiplicative_action_instance (α j).1 (coordinate_growth_bound j (σ 0).1))) := fun j =>
    bound_mono_real (card_le_g_pow j) (Real.exp_le_exp.2 (by linarith))
  have m₀ : ∀ j, coordinate_growth_bound j (σ 0).1 ∈ extended_siegel_domain g r := boolean_action_preserves_set matrix_map_subtype card_bound_2 h₀
  have s₀ : ∀ j, up (lam + 1) (coordinate_growth_bound j (σ 0).1) ∈ symm_implies (g + r) := mF _ h₀ n₀
  have f₀ := fun j => g2 _ (m₀ j) lam _ (α j) (hα j) k_leq_R_bound reindex_family_via_equiv_structure_transfer_via_reindexing ((bound_monotone_exponent _ h₀ n₀).2 j) (card_le_g_pow j)
  have h_truncation_remainder : ∀ i j (κ : multiplicative_submultiplicative (g + r)), Eqv (K * K * (K * K)) (up (lam + 1) (coordinate_growth_bound j (σ 0).1))
      (multiplicative_action_instance κ.1 (up (lam + 1) (coordinate_growth_bound i (σ 0).1))) → shift_le_out (2 ^ X ^ c) (α j * κ * (α i)⁻¹).1 := fun i j κ a =>
    bound_mono_real (make_tuple _ (s₀ i) _ (s₀ j) _ _ κ _ _ h_key_result_5 (f₀ i) (f₀ j) a) fin
  have h_proj_onto_lie : ∀ i j, up (lam + 1) (coordinate_growth_bound j (β i I).1) ∈ symm_implies (g + r) := fun i => mF _ (analytic_section_result i I imaginary_unit_in_upper_half_plane) (ball_bounded_prop I imaginary_unit_in_upper_half_plane)
  have e1 : ∀ i j, Eqv K (up (lam + 1) (coordinate_growth_bound j (σ 0).1)) (up (lam + 1) (coordinate_growth_bound j (β i I).1)) := fun i j => by
    have := hE i _ (sym_submatrix_restrict (fintype_index j)) (fun v _ => sym_submatrix_restrict_analytic _ v) (sym_submatrix_restrict_maps_to (bool_map_injective j))
    rw [h_sigma_beta] at this
    refine eqv_monotone ?_ (s₀ j) (h_proj_onto_lie i j) mul_W_is_zero
    rw [← sF, ← sF]; exact this
  have iterate_f_bound : ∀ i, (affine_transform i : ℝ) ^ 2 + 4 ≤ K := fun i =>
    hK ▸ (exp_dominates_polynomial 0 (affine_transform i) _ (by push_cast; linarith) (by linarith [(P0.affine_transform i).2.1])).2
  have e2 : ∀ i j b, has_limit_in_set (fun u => coordinate_growth_bound j (β i u).1) b → up (lam + 1) b ∈ symm_implies (g + r) ∧
      Eqv (K * K) (up (lam + 1) (coordinate_growth_bound j (σ 0).1)) (up (lam + 1) b) := fun i j b hb => by
    obtain ⟨a1, a2⟩ := shift_membership_and_limit lam hb fun u hu => (bound_monotone_exponent _ (analytic_section_result i u hu) (ball_bounded_prop u hu)).2 j
    have := (hM i j).2.2.2.2.2 (restrict_upper (up (lam + 1) b)) ⟨show sym _ ∈ symm_implies _ by rwa [sym_is_symm_inv a1.1], by
      simpa only [cF] using a2⟩
    rw [sF, sym_is_symm_inv a1.1] at this
    exact ⟨a1, equiv_trans_inner_product_convergence (e1 i j) (eqv_monotone this (h_proj_onto_lie i j) a1
      (le_trans (by nlinarith [sq_nonneg ((affine_transform i : ℝ) - 2)]) (iterate_f_bound i))) kappa_injective kappa_injective⟩
  obtain ⟨δ, hδ, -, delta_pow_ne_zero⟩ := (card_bound_2 g r g r).2.1 _ _ (hα false) (hα true)
  have product_distribution_via_fin : ∀ p ∈ S, multiplicative_action_instance δ.1 (sym p.2.1) = combine_integrals (multiplicative_action_instance (α false).1 (coordinate_growth_bound false p.2.1)) (multiplicative_action_instance (α true).1 (coordinate_growth_bound true p.2.1)) :=
    fun p hp => by rw [← delta_pow_ne_zero _ (boolean_action_preserves_set matrix_map_subtype card_bound_2 hp false) _ (boolean_action_preserves_set matrix_map_subtype card_bound_2 hp true), ← (matrix_map_subtype.fromBlocks_2 p hp).2]
  have sh : ∀ t, shift_indicator_def (lam + 1) (a.β t) = sym (σ t).1 := fun t => by rw [h_sigma_beta, shift_indicator_def, sym_imaginary_shift, lcomap_domain_left_inverse]
  obtain ⟨_, ⟨p, hp, rfl⟩, N, N', n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := combined_gauge_map Γ Γ.subtype π₂ ((fun p => sym p.2.1) '' S) A a (lam + 1) Y δ
    ⟨by linarith, reindex_family_via_equiv_structure_transfer_via_reindexing.trans (Real.exp_le_exp.2 (by linarith)), by rintro _ ⟨p, hp, rfl⟩; exact (matrix_map_subtype.fromBlocks_2 p hp).1,
      fun γ => ⟨gamma_component_satisfies_condition matrix_map_subtype card_bound_2 γ, hπ₂ γ⟩,
      by rintro γ _ ⟨p, hp, rfl⟩; exact ⟨_, matrix_map_subtype.block_to_move_alt.u_range_countable γ.1 γ.2 p hp, sym_commutes_with_action matrix_map_subtype group_action_cocycle γ hp⟩, hF₂, by
        rintro U hU _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ x hx
        obtain ⟨n, c, γ, H⟩ := h_nat_degree_bound_3 p hp q hq
        rw [H x (hU x hx).1]
        exact sum_mem fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, U.sub_mem ((hU x hx).2 (γ i)) hx, rfl⟩),
      hgen, ⟨h_theta_param, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR⟩, ⟨k, by linarith, hch⟩, fun m Q hQ hm hlt => by
        obtain ⟨hξ, -⟩ := has_deriv_at_smul_single ((m : ℂ) / Q) (by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
        have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
        obtain ⟨N, a1, a2⟩ := (matrix_map_subtype.arithmetic_condition_from_level_orbit_closure_and_subspace_codimension _ (by linarith) _ hξ (log_height_rational_bound m Q hQ hm)).1
        rw [sh]
        exact ⟨⟨_, hξ, rfl⟩, N, a1, a2.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩⟩ hδ (by
      have a1 := (galois_action_on choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed hδ (matrix_map_subtype.fromBlocks_2 _ h₀).1).1
      have a2 := eta2_over_eta3_cubed _ (matrix_map_subtype.fromBlocks_2 _ h₀).1 lam _ δ hδ k_leq_R_bound reindex_family_via_equiv_structure_transfer_via_reindexing (bound_monotone_exponent _ h₀ n₀).1 (by
        rw [product_distribution_via_fin _ h₀] at a1 ⊢
        rw [((card_bound_2 g r g r).1 _ _).2.2 a1]
        exact block_diag_norm_bound (Real.exp_pos _).le (card_le_g_pow false) (card_le_g_pow true))
      show shift_le_out _ (cast_to_complex (sym (extend_action δ (a.β 0))))
      rw [sym_commutes_with_projection delta_eq_difference δ _ (h_theta_param.2.2 (by rw [hc0]; exact mem_ball_self h_theta_param.1)), h_sigma_beta, sym_imaginary_shift]
      refine bound_mono_real a2 ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith))
  refine ⟨s, y, n, β, affine_transform, T, π, A, α, ⟨P0.ind, P0.pos, P0.ne, P0.card, P0.commutator_x, P0.all, P0.bounded_iff_threshold, P0.affine_transform,
    fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => ⟨fun ⟨B, hB⟩ => ?_, fun h1 => ?_⟩⟩, hF, hgen,
    fun j => ⟨hα j, fun γ hγ => ?_⟩, fun i κ b hκ h1 h2 => h_truncation_remainder _ _ κ ?_, _, ⟨p, hp, rfl⟩, ?_, ?_, ?_⟩
  · have key := (hM i j).2.2.1 ((hM i j).2.2.2.1 ⟨max B (Real.exp V₀) ^ c₂,
      (hB.and_eventually (eventually_gt_atTop 0)).mono fun t ⟨⟨γ, hγ, a1⟩, ht⟩ => ⟨γ, ?_⟩⟩)
    · obtain ⟨b, bound_iterated, card_le_two_pow_T⟩ := key
      refine ⟨shift_indicator_def (lam + 1) b, add_embed_stays_in_set (implies_height_bounds_and_theta_series_approximation bound_iterated) (embed_identity_symmetric _), ?_⟩
      refine (((sym_continuous.add continuous_const).tendsto b).comp card_le_two_pow_T).congr fun t => ?_
      show sym (F j _) + _ = _
      rw [sF, lcomap_domain_left_inverse]
    · have hu : (t : ℂ) * I ∈ bounded_coefficient_condition_bounded_growth_radical := by simpa [bounded_coefficient_condition_bounded_growth_radical] using ht
      show shift_le_out _ (cast_to_complex (sym (extend_action γ (F j (β i (t * I)).1))))
      rw [sym_commutes_with_projection delta_eq_difference γ _ (show sym _ ∈  symm_implies _ by rw [sF]; exact mF _ (analytic_section_result i _ hu) (ball_bounded_prop _ hu) j), sF]
      exact g2 _ (boolean_action_preserves_set matrix_map_subtype card_bound_2 (analytic_section_result i _ hu) j) lam _ γ hγ (le_max_of_le_right k_leq_R_bound) (le_max_of_le_right reindex_family_via_equiv_structure_transfer_via_reindexing)
        ((bound_monotone_exponent _ (analytic_section_result i _ hu) (ball_bounded_prop _ hu)).2 j) (bound_mono_real a1 (le_max_left _ _))
  · have right_block_submatrix : ∀ v : upper_triangle_function (exists_renaming_subgroup g r), sym (sym_submatrix_restrict (fintype_index j ∘ Fin.castAdd r) v) = delta_i (coordinate_growth_bound j v) := fun v => sym_of_sym_submatrix_restrict _ v
    obtain ⟨b, bound_iterated, card_le_two_pow_T⟩ := (combined_theorem_implication_instance g (affine_transform i) (fun u => sym_submatrix_restrict (fintype_index j ∘ Fin.castAdd r) (β i u).1) 1
      (fun u hu => (sym_submatrix_restrict_analytic _ _).comp (analytic_fst_projection (P0.commutator_x i).1 u hu))
      (fun u hu => show sym _ ∈ symm_implies _ by rw [right_block_submatrix]; exact (boolean_action_preserves_set matrix_map_subtype card_bound_2 (analytic_section_result i u hu) j).2) (P0.affine_transform i).1
      (fun _ _ => by simp) fun u hu => by
        have a1 := congrArg delta_i (boolean_action_commutes_with_twist matrix_map_subtype group_action_cocycle card_bound_2 (T i) (analytic_section_result i u hu) j)
        rw [(galois_action_on choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed ((matrix_map_subtype.grp _).2.2 j) (boolean_action_preserves_set matrix_map_subtype card_bound_2 (analytic_section_result i u hu) j)).2.1, h1] at a1
        rw [(P0.affine_transform i).2.2 u hu, extend_action, right_block_submatrix]
        exact congrArg restrict_upper a1).2.2.1 rfl
    exact ⟨sym b, bound_iterated, ((sym_continuous.tendsto b).comp card_le_two_pow_T).congr fun t => right_block_submatrix _⟩
  · have a1 : Eqv (K * K * (K * K)) (up (lam + 1) (coordinate_growth_bound j (σ 0).1)) (multiplicative_action_instance (ρ j γ).1 (up (lam + 1) (coordinate_growth_bound j (σ 0).1))) := by
      rcases hγ with hγ | ⟨i, rfl⟩
      · obtain ⟨one_le_I_one, one_le_two_pow_nat⟩ := ((ch _ k a h_theta_param).1 _ (hch γ hγ)).2.2 _ (sym_submatrix_restrict (fintype_index j)) (fun v _ => sym_submatrix_restrict_analytic _ v)
          (sym_submatrix_restrict_maps_to (bool_map_injective j))
        have a2 : Eqv (2 ^ k) (sym (sym_submatrix_restrict (fintype_index j) (a.β a.c))) (sym (sym_submatrix_restrict (fintype_index j) (extend_action γ.1 (a.β a.c)))) :=
          ((ch _ k _ one_le_I_one).1 _ one_le_two_pow_nat).2.1
        rw [sym_of_sym_submatrix_restrict, sym_of_sym_submatrix_restrict, sym_commutes_with_projection delta_eq_difference _ _ (h_theta_param.2.2 (mem_ball_self h_theta_param.1)), hc0, h_sigma_beta, sym_imaginary_shift, up_submatrix_block_diag] at a2
        have a3 : multiplicative_action_instance γ.1.1 (up (g := g + g) (r := r + r) (lam + 1) (sym (σ 0).1)) =
            up (g := g + g) (r := r + r) (lam + 1) (sym (extend_action γ.1 (σ 0).1)) := by
          rw [sym_commutes_with_action matrix_map_subtype group_action_cocycle γ h₀]
          exact (galois_action_on choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed (gamma_component_satisfies_condition matrix_map_subtype card_bound_2 γ) (matrix_map_subtype.fromBlocks_2 _ h₀).1).2.2 _ (embed_identity_symmetric _)
        rw [a3, up_submatrix_block_diag] at a2
        have a_le_t_minus_invR_times_J_with_Q := (exp_dominates_polynomial k 0 (W + 2 * X + 2) (by linarith) (by push_cast; linarith)).1
        have ackermann_bound_by_A : (0 : ℝ) ≤ 2 ^ k := by positivity
        refine eqv_monotone (κ := 2 ^ k) ?_ (s₀ j) (group_action_inverse_height_bounds_and_theta_series_approximation_2 choice_q_H_pi_bound _ (s₀ j)).1 (by nlinarith)
        rw [← lift_upper_half_plane _ h₀ γ j]; exact a2
      · have a2 := (hM i j).2.2.2.2.1
        rw [sF] at a2
        exact equiv_trans_inner_product_convergence (equiv_trans_inner_product_convergence (e1 i j) (eqv_monotone a2 (h_proj_onto_lie i j) (group_action_inverse_height_bounds_and_theta_series_approximation_2 choice_q_H_pi_bound _ (h_proj_onto_lie i j)).1 (iterate_f_bound i)) kappa_injective kappa_injective)
          (eqv_group_action equiv_preserves_unit_coordinate (eqv_monotone (equiv_symm_inner_product_convergence (e1 i j)) (h_proj_onto_lie i j) (s₀ j) (by nlinarith)) (h_proj_onto_lie i j) (s₀ j) matrix_left_inverse _)
          (by linarith) (by linarith)
    refine ⟨h_truncation_remainder j j _ a1, h_truncation_remainder j j _ (equiv_symm_inner_product_convergence ?_)⟩
    have a2 := eqv_group_action equiv_preserves_unit_coordinate a1 (s₀ j) (group_action_inverse_height_bounds_and_theta_series_approximation_2 choice_q_H_pi_bound _ (s₀ j)).1 h_key_result_5 (ρ j γ)⁻¹
    rwa [(group_action_inverse_height_bounds_and_theta_series_approximation_2 choice_q_H_pi_bound _ (s₀ j)).2] at a2
  · obtain ⟨a1, a2⟩ := e2 i false b h1
    obtain ⟨-, a3⟩ := e2 i true _ h2
    rw [show up (lam + 1) (multiplicative_action_instance κ.1 b) = multiplicative_action_instance κ.1 (up (lam + 1) b) from
      ((galois_action_on choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed hκ h1.1).2.2 _ (embed_identity_symmetric _)).symm] at a3
    exact equiv_trans_inner_product_convergence a3 (eqv_group_action equiv_preserves_unit_coordinate (equiv_symm_inner_product_convergence a2) a1 (s₀ false) matrix_left_inverse κ) (by linarith) (by linarith)
  · have : N ≤ X ^ c := by exact_mod_cast (show (N : ℝ) ≤ X ^ c by linarith)
    obtain ⟨γ, a1, a2⟩ := degree_triple
    simp only [← (matrix_map_subtype.fromBlocks_2 p hp).2]
    exact ⟨γ, a1, a2.trans (Submodule.span_mono fun _ ⟨a3, B, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ =>
      ⟨a3, B, fun i j => (a_le_t_minus_invR_times_J_with_Q i j).trans (Nat.cast_le.2 this), ackermann_bound_by_A⟩)⟩
  · have : N' ≤ 2 ^ X ^ c := by exact_mod_cast shift_two.trans (exp_le_two_pow (n := X ^ c) (by push_cast; linarith))
    simp only [← product_distribution_via_fin p hp]
    exact le_trans square_cubic_bound (Submodule.span_mono fun _ ⟨a3, B, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ =>
      ⟨a3, B, fun i j => (a_le_t_minus_invR_times_J_with_Q i j).trans (Nat.cast_le.2 this), ackermann_bound_by_A⟩)
  · rintro _ ⟨q, hq, rfl⟩
    simp only [← (matrix_map_subtype.fromBlocks_2 p hp).2, ← (matrix_map_subtype.fromBlocks_2 q hq).2]
    exact triple_product_cubic_bound _ ⟨q, hq, rfl⟩

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
