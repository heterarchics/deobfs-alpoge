import Proofs.level_six_conjunction
import Proofs.cartan_subalgebra_variety

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open matrix_quadratic_form_bounds Matrix MvPolynomial good_triples_height good_triples_height.siegel_parabolic_covering
open theta_series_lie_algebra.lie_ideal_dimension_bounds (level9_witness_bound secondary_implication_prop good_pair_relation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem opaque_composition_yields_congruence_subgroup_bound (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (main_bounded_result : main_conjecture_unfolded) (go : main_prop_statement_good_triples_height) (sp : sl2_decomposition_existence) (z : level9_witness_bound) : congruence_subgroup_finiteness_bound := by
  intro g r M hM hd Γ h1 hN V base_exp_two_b_pow_b δ 𝒢 matrix_left_inverse eval_at_point_derivation_wronskian_galois_invariance
  classical
  have H : derivation_basis_structure := ⟨G.f.gram_det_bounds, G.f.diff_order_2, l.seminorm_axioms_2, l.symplectic_embedding_axioms_2, l.orbit_decomposition_axioms_2, l.complex_conjugation_axioms_2⟩
  have lv := congruence_subset hM hd
  have choice_H_plus_one_le_2_b : OpSubgroupStructure 6 g M := lv.mono (by norm_num) le_rfl
  have h_mu_property := (go g M choice_H_plus_one_le_2_b).good
  have graded_alg_hom_iterated := b.ps_val_galois g r M _ _ h_mu_property
  obtain ⟨⟨hl_bound, md'⟩, -⟩ := b.exists_reduction_family_2 g r M _ _ h_mu_property
  obtain ⟨D, -⟩ := diagonalization_with_degree_one l.orbit_stabilizer_axioms_2 graded_alg_hom_iterated md'
  obtain ⟨-, col_dot_symm⟩ := opaque_diophantine_approximation_result G.f l.seminorm_axioms_2 l.symplectic_embedding_axioms_2 l.orbit_decomposition_axioms_2 l.complex_conjugation_axioms_2 l.orbit_stabilizer_axioms_2 l.h_symplectic_axioms l.rational_pullback_bounds k.transfer_theta b.hB1 b.ps_val_galois b.exists_reduction_family_2 b.transc_rank_props main_bounded_result h_mu_property hM
    dvd_rfl D (sp g M choice_H_plus_one_le_2_b r ⊥ D) h1 hN
  obtain ⟨-, col_dot_symm⟩ := col_dot_symm V base_exp_two_b_pow_b
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨ω, shift_two, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := z g M lv r δ (up (extended_siegel_domain g r) (co M) (scaled_matrix (M : ℚ)⁻¹) V)
    ⟨𝒢, fun P x => ⟨matrix_left_inverse P x, fun _ => trivial⟩, Set.ext fun T => and_congr_right fun t => by
      rw [eval_at_point_derivation_wronskian_galois_invariance]
      refine ⟨fun ⟨p, hp, twisted_eval_hom⟩ P x => ?_, fun h => ⟨scaled_matrix (M : ℚ) T, ⟨(H.scaling_preserves_structure_properties _ t).1, ?_⟩, ?_⟩⟩
      · obtain ⟨j, -, y⟩ := matrix_left_inverse P x
        exact homogeneous_eval_invariant_under_equivalence y twisted_eval_hom (coordinate_recovery M p ▸ hp.2 P x)
      · rwa [coordinate_recovery, graded_scaling_inverse (inv_mul_cancel₀ n)]
      · rw [graded_scaling_inverse (inv_mul_cancel₀ n)]; exact frac_ring_poly_reflexive _⟩
  have sub : {W | theta_series_lie_algebra.is_maximal_irreducible_in (extended_siegel_domain g r) (forms_eq_reference Γ) (is_congruent_subgroup_image Γ) V W} ⊆ (fun W' => relation_image_theta_series_lie_algebra (gamma_equivalence Γ)
      {p ∈ extended_siegel_domain g r | scaled_matrix (M : ℚ)⁻¹ p ∈ W'}) '' {W | good_pair_relation M _ W} := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := col_dot_symm W o; ⟨W', x, y.symm⟩
  refine ⟨(w_of_EE_identity.image _).subset sub, ((Set.ncard_le_ncard sub (w_of_EE_identity.image _)).trans (Set.ncard_image_le w_of_EE_identity)).trans
    (w_of_WEx_identity.trans ((Nat.le_mul_self ω).trans shift_two)), fun W o c => ?_⟩
  obtain ⟨-, delta_le_v0_times_two_pow_T⟩ := col_dot_symm W o
  obtain ⟨j, P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := exists_homogeneous_vanishing_poly (x := fun T => co M T ∘ c) (w_of_EE_identity.subset (Set.sep_subset _ fun W' =>
    F.dim (extended_siegel_domain g r) (F.theta_specialization (co M)) W' = theta_series_lie_algebra.dim (extended_siegel_domain g r) (forms_eq_reference Γ) W))
    ((Set.ncard_le_ncard (Set.sep_subset _ _) w_of_EE_identity).trans w_of_WEx_identity) fun W' h => by
      have := W_cubed_zero W' h.1
      rw [lie_ideal_dimension_bounds.good_dim, h.2] at this
      exact this c
  refine ⟨j, P, by exact_mod_cast p1.trans shift_two, p2, two_pow_le_ack_three, fun T t => ?_⟩
  obtain ⟨W', one_le_y_x, y2, h_zero_set_cover⟩ := delta_le_v0_times_two_pow_T T t
  rw [coordinate_recovery]; exact pow_four_le_two_pow _ ⟨W', ⟨one_le_y_x, h_zero_set_cover⟩, y2⟩

theorem unit_from_element_power (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (main_bounded_result : main_conjecture_unfolded) (go : main_prop_statement_good_triples_height) (sp : sl2_decomposition_existence) (mu' : symmetric_nonempty_conjecture) (z : level9_witness_bound) :
    congruence_subgroup_finiteness_bound_variant := by
  intro g n M hM hd Γ hN V base_exp_two_b_pow_b δ 𝒢 matrix_left_inverse eval_at_point_derivation_wronskian_galois_invariance
  have H : derivation_basis_structure := ⟨G.f.gram_det_bounds, G.f.diff_order_2, l.seminorm_axioms_2, l.symplectic_embedding_axioms_2, l.orbit_decomposition_axioms_2, l.complex_conjugation_axioms_2⟩
  have decomposition_preserved_under_polynomial_op := automorphic_form_characterization_under_h2 G.f.gram_det_bounds
  have us := main_result_conclusion_3 G.f l.seminorm_axioms_2 l.symplectic_embedding_axioms_2 l.orbit_decomposition_axioms_2 l.complex_conjugation_axioms_2 l.orbit_stabilizer_axioms_2 l.h_symplectic_axioms l.stabilizer_axioms_2 l.chart_existence l.analytic_range_containment_2 b.hB1 b.ps_val_galois
  have lv := congruence_subset hM hd
  have choice_H_plus_one_le_2_b : OpSubgroupStructure 6 g M := lv.mono (by norm_num) le_rfl
  have h_mu_property := (go g M choice_H_plus_one_le_2_b).good
  have graded_alg_hom_iterated := b.ps_val_galois g (n + 1) M _ _ h_mu_property
  obtain ⟨⟨hl_bound, md'⟩, -⟩ := b.exists_reduction_family_2 g (n + 1) M _ _ h_mu_property
  obtain ⟨D₀, -⟩ := diagonalization_with_degree_one l.orbit_stabilizer_axioms_2 graded_alg_hom_iterated md'
  obtain ⟨D⟩ := mu' g M choice_H_plus_one_le_2_b (n + 1) (sub_zero_one n) elements_symmetric
  have s1 := sp g M choice_H_plus_one_le_2_b _ _ D
  obtain ⟨P, hP⟩ := (l.symplectic_embedding_axioms_2 g (n + 1)).2.1
  obtain ⟨e_map_i_idempotent, -⟩ := opaque_diophantine_approximation_result G.f l.seminorm_axioms_2 l.symplectic_embedding_axioms_2 l.orbit_decomposition_axioms_2 l.complex_conjugation_axioms_2 l.orbit_stabilizer_axioms_2 l.h_symplectic_axioms l.rational_pullback_bounds k.transfer_theta b.hB1 b.ps_val_galois b.exists_reduction_family_2 b.transc_rank_props main_bounded_result h_mu_property hM
    dvd_rfl D₀ (sp g M choice_H_plus_one_le_2_b _ _ D₀) (Γ := P) (fun γ => (hP γ).1) fun γ h _ => (hP γ).2 h
  have group_span_via_action := (dimension_invariance_under_equal_closure e_map_i_idempotent D₀.is_toric_image_set).2.1 (G.f.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ D₀.model (sp g M choice_H_plus_one_le_2_b _ _ D₀)).1
  obtain ⟨c1, col_dot_symm⟩ := congruence_subgroup_spec_bound H decomposition_preserved_under_polynomial_op l.orbit_stabilizer_axioms_2 G.f l.h_symplectic_axioms k.transfer_theta b.hB1 b.ps_val_galois b.transc_rank_props main_bounded_result us
    (opaque_main_result_zero_set H G.f.power_existence_subgroups G.f.quad_norm_bound l.orbit_stabilizer_axioms_2 b.hB1 b.ps_val_galois decomposition_preserved_under_polynomial_op) h_mu_property hM dvd_rfl D s1 hN V base_exp_two_b_pow_b
  obtain ⟨-, 𝔶, weight_decomposition_data, v1, v2, v3, -⟩ := us g n M _ _ h_mu_property D
  have sY : D.is_toric_image_set (up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function (convex_set_univ g n)) := ⟨𝔶, weight_decomposition_data, v1, v2, v3⟩
  have submatrix_2 := fun p (h : p ∈ convex_set_univ g n) => (projection_reconstruction_property H decomposition_preserved_under_polynomial_op h).1
  have c2 := separation_pushforward_via_up (s1.sub _ sY).1.1 c1
  have st : ∀ W, F.ring_like_structure_on_relation (extended_siegel_domain g (n + 1)) D.theta_specialization W → ∀ p ∈ convex_set_univ g n, ∀ t, reindexed_product_function p + e_is g n t ∈ W ↔ reindexed_product_function p ∈ W :=
    fun W c p hp t => F_equivalence_transfer c (submatrix_2 p hp) (shift_preserves_siegel_parabolic_covering H (submatrix_2 p hp) t)
      ((theta_equivalence_via_translation H l.orbit_stabilizer_axioms_2 D (submatrix_2 p hp) (shift_preserves_siegel_parabolic_covering H (submatrix_2 p hp) t)).2 ⟨1, one_mem _, t, (gl_rep_one _).symm⟩)
  simp only [low_degree_vanishing_condition_good_triples_height, decomposition_siegel_parabolic_covering] at eval_at_point_derivation_wronskian_galois_invariance ⊢
  have am : ∀ (x : coefficient_sum_type g (n + 1) M → ℂ) β β', eval x (monomial β (1 : ℂ) - monomial β' 1) = 0 ↔ basis_product x β = basis_product x β' :=
    fun x β β' => by simp only [map_sub, eval_monomial, one_mul, sub_eq_zero, basis_product]
  have unit_shift_lemma : ∀ Q ∈ 𝒢 ∪ {Q | ∃ β β', degree_n_plus_one_eval_agreement g n M β β' ∧ Q = monomial β 1 - monomial β' 1},
      ∃ j ≤ δ + n + 1, Q.IsHomogeneous j := by
    rintro Q (h | ⟨β, β', x, rfl⟩)
    · exact (matrix_left_inverse Q h).imp fun j y => ⟨by omega, y.2⟩
    · exact ⟨n + 1, by omega, (isHomogeneous_monomial _ x.1).sub (isHomogeneous_monomial _ x.2.1)⟩
  obtain ⟨ω, shift_two, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := z g M lv (n + 1) (δ + n + 1) (up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function V)
   ⟨_, fun Q x => ⟨unit_shift_lemma Q x, fun _ => trivial⟩, by
    rw [up_computation_formula H decomposition_preserved_under_polynomial_op l.orbit_stabilizer_axioms_2 graded_alg_hom_iterated D (v_subset_x base_exp_two_b_pow_b)]
    refine Set.Subset.antisymm ?_ fun T h => ?_
    · rintro _ ⟨γ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
      have m := shift_preserves_siegel_parabolic_covering H (submatrix_2 p (v_subset_x base_exp_two_b_pow_b hp)) t
      refine ⟨H.action_preserves_parabolic ((graded_alg_hom_iterated.mem γ).1 a).1 m, fun Q h => ?_⟩
      obtain ⟨j, -, y⟩ := unit_shift_lemma Q h
      refine homogeneous_eval_invariant_under_equivalence y (((graded_alg_hom_iterated.mem γ).1 a).2 _ m) ?_
      rcases h with h | ⟨β, β', x, rfl⟩
      exacts [(eval_at_point_derivation_wronskian_galois_invariance p (v_subset_x base_exp_two_b_pow_b hp) t).1 hp Q h, (am _ _ _).2 (x.2.2 p (v_subset_x base_exp_two_b_pow_b hp) t)]
    · obtain ⟨p, hp, t, x⟩ := co_decomposition_existence H decomposition_preserved_under_polynomial_op b.hB1 h.1 (graded_alg_hom_iterated.off T h.1).2 fun β β' x => (am _ _ _).1 (h.2 _ (Or.inr ⟨β, β', x, rfl⟩))
      obtain ⟨γ, a, y⟩ := graded_alg_hom_iterated.sep _ (shift_preserves_siegel_parabolic_covering H (submatrix_2 p hp) t) T h.1 (x ▸ frac_ring_poly_reflexive _)
      exact ⟨γ, a, _, ⟨p, (eval_at_point_derivation_wronskian_galois_invariance p hp t).2 fun Q q => x ▸ h.2 Q (Or.inl q), t, rfl⟩, y⟩⟩
  rw [show δ + n + 1 + M + (n + 1) = δ + M + 2 * n + 2 by omega] at shift_two
  have of := fun W => spectrum_equality G l k b h_mu_property s1 group_span_via_action c2 (W := W)
  have sub : {W | theta_series_lie_algebra.is_maximal_irreducible_in (convex_set_univ g n) (jacobi_forms_set Γ n) (shioda_mori_condition Γ) V W} ⊆ (fun W' => relation_image_theta_series_lie_algebra (group_orbit_relation Γ)
      {p ∈ convex_set_univ g n | reindexed_product_function p ∈ W'}) '' {W | good_pair_relation M _ W} := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := col_dot_symm W o; ⟨W', (of W' x).1, y.symm⟩
  refine ⟨(w_of_EE_identity.image _).subset sub, ((Set.ncard_le_ncard sub (w_of_EE_identity.image _)).trans (Set.ncard_image_le w_of_EE_identity)).trans
    (w_of_WEx_identity.trans ((Nat.le_mul_self ω).trans shift_two)), fun W o c => ?_⟩
  obtain ⟨-, delta_le_v0_times_two_pow_T⟩ := col_dot_symm W o
  obtain ⟨j, Q, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := exists_homogeneous_vanishing_poly (x := fun T => co M T ∘ c) (w_of_EE_identity.subset (Set.sep_subset _ fun W' =>
    F.dim (extended_siegel_domain g (n + 1)) (F.theta_specialization (co M)) W' = theta_series_lie_algebra.dim (convex_set_univ g n) (jacobi_forms_set Γ n) W + 1))
    ((Set.ncard_le_ncard (Set.sep_subset _ _) w_of_EE_identity).trans w_of_WEx_identity) fun W' h => by
      have := W_cubed_zero W' h.1
      rw [lie_ideal_dimension_bounds.good_dim, h.2] at this
      exact this c
  refine ⟨j, Q, by exact_mod_cast p1.trans shift_two, p2, two_pow_le_ack_three, fun p hp t => ?_⟩
  obtain ⟨W', one_le_y_x, y2, h_zero_set_cover⟩ := delta_le_v0_times_two_pow_T p hp
  exact pow_four_le_two_pow _ ⟨W', ⟨(of W' one_le_y_x).1, (dimension_increases_by_one G l k b h_mu_property one_le_y_x.1).2.trans (congrArg (· + 1) h_zero_set_cover)⟩,
    (st W' one_le_y_x.1.1 p (v_subset_x o.1.1 hp) t).2 y2⟩

theorem pass (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) : secondary_implication_prop := fun main_bounded_result go al mu' z =>
  have sp : sl2_decomposition_existence := fun g M h r 𝔲 D => (al g M h r 𝔲 D).1
  ⟨opaque_composition_yields_congruence_subgroup_bound G l k b main_bounded_result go sp z, unit_from_element_power G l k b main_bounded_result go sp mu' z⟩
end theta_series_lie_algebra.siegel_parabolic_covering
