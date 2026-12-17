import Proofs.ackermann_growth_bounds_3

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open matrix_quadratic_form_bounds Matrix MvPolynomial good_triples_height good_triples_height.siegel_parabolic_covering
open approximation_growth_bounds (growth_param_conditions E iterated_power_tower_bounded_height_finiteness Le E_add_cancel E_monotone E_mono_left E_geq_R_monotone_lower_bound le_R_implies_le_E le_one_of_le_enum)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem main_result_under_opaque_hypotheses_siegel_parabolic_covering (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (main_bounded_result : main_conjecture_unfolded) (go : main_prop_statement_good_triples_height) (sp : sl2_decomposition_existence) (z : instantiated_finiteness_property) : main_theorem_matrix_variety := by
  intro g r M hM hd Γ h1 hN V base_exp_two_b_pow_b
  classical
  have H : derivation_basis_structure := ⟨G.f.gram_det_bounds, G.f.diff_order_2, l.seminorm_axioms_2, l.symplectic_embedding_axioms_2, l.orbit_decomposition_axioms_2, l.complex_conjugation_axioms_2⟩
  have lv := congruence_subset hM hd
  have choice_H_plus_one_le_2_b : OpSubgroupStructure 6 g M := lv.mono (by norm_num) le_rfl
  have h_mu_property := (go g M choice_H_plus_one_le_2_b).good
  have graded_alg_hom_iterated := b.ps_val_galois g r M _ _ h_mu_property
  obtain ⟨⟨hl_bound, md'⟩, -⟩ := b.exists_reduction_family_2 g r M _ _ h_mu_property
  obtain ⟨D, e, d1, d2⟩ := diagonalization_with_degree_one l.orbit_stabilizer_axioms_2 graded_alg_hom_iterated md'
  obtain ⟨e_map_i_idempotent, col_dot_symm⟩ := opaque_diophantine_approximation_result G.f l.seminorm_axioms_2 l.symplectic_embedding_axioms_2 l.orbit_decomposition_axioms_2 l.complex_conjugation_axioms_2 l.orbit_stabilizer_axioms_2 l.h_symplectic_axioms l.rational_pullback_bounds k.transfer_theta b.hB1 b.ps_val_galois b.exists_reduction_family_2 b.transc_rank_props main_bounded_result h_mu_property hM
    dvd_rfl D (sp g M choice_H_plus_one_le_2_b r ⊥ D) h1 hN
  obtain ⟨⟨𝒮, s1, s2⟩, col_dot_symm⟩ := col_dot_symm V base_exp_two_b_pow_b
  obtain ⟨e1, e2⟩ := dim_and_rank_invariant_under_eq e_map_i_idempotent D.is_toric_image_set
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨⟨{P | (∃ k, P.IsHomogeneous k) ∧ (fun T => eval (good_triples_height.evaluated_family_in_kernel M T) P) ∈ 𝒮}, fun P h => h.1, s2.trans (Set.ext fun T =>
    and_congr_right fun _ => ⟨fun h P x => h _ x.2, fun h f x => ?_⟩)⟩, ?_⟩
  · obtain ⟨j, P, p1, -, rfl⟩ := s1 x
    simpa only [coordinate_recovery] using h P ⟨⟨j, p1⟩, by simpa only [coordinate_recovery] using x⟩
  rintro δ Dg rational_bounded_by h0 ⟨K, _, 𝒢, matrix_right_inverse, matrix_left_inverse, eval_at_point_derivation_wronskian_galois_invariance⟩
  obtain ⟨ω, ⟨n1, shift_two, degree_triple⟩, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := main_bounded_degree_covering z lv D e d1 d2 h0 matrix_right_inverse matrix_left_inverse
    (Z := up (extended_siegel_domain g r) (co M) (scaled_matrix (M : ℚ)⁻¹) V) (Set.ext fun T => and_congr_right fun t => by
      rw [eval_at_point_derivation_wronskian_galois_invariance]
      refine ⟨fun ⟨p, hp, twisted_eval_hom⟩ P x => ?_, fun h => ⟨scaled_matrix (M : ℚ) T, ⟨(H.scaling_preserves_structure_properties _ t).1, ?_⟩, ?_⟩⟩
      · obtain ⟨j, -, y⟩ := (matrix_left_inverse P x).1
        exact homogeneous_eval_invariant_under_equivalence y twisted_eval_hom (coordinate_recovery M p ▸ hp.2 P x)
      · rwa [coordinate_recovery, graded_scaling_inverse (inv_mul_cancel₀ n)]
      · rw [graded_scaling_inverse (inv_mul_cancel₀ n)]; exact frac_ring_poly_reflexive _)
  rw [e2] at w_of_EE_identity w_of_WEx_identity W_cubed_zero
  have sub : {W | theta_series_lie_algebra.is_maximal_irreducible_in (extended_siegel_domain g r) (forms_eq_reference Γ) (is_congruent_subgroup_image Γ) V W} ⊆ (fun W' => relation_image_theta_series_lie_algebra (gamma_equivalence Γ)
      {p ∈ extended_siegel_domain g r | scaled_matrix (M : ℚ)⁻¹ p ∈ W'}) '' _ := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := col_dot_symm W o; ⟨W', x, y.symm⟩
  refine ⟨(w_of_EE_identity.image _).subset sub, le_trans (by
    exact_mod_cast ((Set.ncard_le_ncard sub (w_of_EE_identity.image _)).trans (Set.ncard_image_le w_of_EE_identity)).trans w_of_WEx_identity) n1, fun W o => ?_⟩
  obtain ⟨⟨W', x1, -, n0_times_c0_cubed_bound⟩, delta_le_v0_times_two_pow_T⟩ := col_dot_symm W o
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨j, P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := exists_homogeneous_vanishing_poly (x := fun T => co M T ∘ c) (w_of_EE_identity.subset (Set.sep_subset _ fun W' =>
      F.dim (extended_siegel_domain g r) (F.theta_specialization (co M)) W' = theta_series_lie_algebra.dim (extended_siegel_domain g r) (forms_eq_reference Γ) W))
      ((Set.ncard_le_ncard (Set.sep_subset _ _) w_of_EE_identity).trans w_of_WEx_identity) fun W' h => by
        have := (W_cubed_zero W' h.1).1
        rw [e1, h.2] at this
        exact this c
    refine ⟨j, P, le_trans (by exact_mod_cast p1) shift_two, p2, two_pow_le_ack_three, fun T t => ?_⟩
    obtain ⟨W', one_le_y_x, y2, h_zero_set_cover⟩ := delta_le_v0_times_two_pow_T T t
    rw [coordinate_recovery]; exact pow_four_le_two_pow _ ⟨W', ⟨one_le_y_x, h_zero_set_cover⟩, y2⟩
  · obtain ⟨_, one_le_y_x, 𝔥, T, y2, h_zero_set_cover, rfl⟩ := (W_cubed_zero W' x1).2
    obtain ⟨witness_lie, def_delta_weighted_term, h_self_of_nhds_2⟩ := scaling_preserves_lie_structure H l.orbit_stabilizer_axioms_2 l.rational_pullback_bounds M y2
    refine ⟨_, n0_times_c0_cubed_bound _ ⟨witness_lie, _, def_delta_weighted_term, h_self_of_nhds_2⟩ ?_, main_bound G l hM Γ y2 h_zero_set_cover degree_triple⟩
    rw [up_image_equals_image_set H graded_alg_hom_iterated (by rintro _ ⟨T, t, rfl⟩; rw [graded_scaling_inverse (inv_mul_cancel₀ n)]; exact t.1), Set.image_image]
    simpa only [graded_scaling_inverse (inv_mul_cancel₀ n), Set.image_id'] using one_le_y_x
end theta_series_lie_algebra.siegel_parabolic_covering
