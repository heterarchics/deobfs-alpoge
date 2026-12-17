import Proofs.diophantine_join_analytic_bounds
import Proofs.ackermann_growth_bound_2
import Proofs.coroot_subspace_invariance
import Proofs.bounded_point_height
import Proofs.diophantine_approx_bound

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.submodule_join_and_sequence
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Module automorphic_transfer_framework theta_series_lie_algebra matrix_quadratic_form_bounds theta_series_lie_algebra.pade_approximation_main
open approximation_growth_bounds (E)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem join_preserves_submodule_property {G X Y : ℕ} {𝔫 𝔨 : Lie G} (h : bounded_rational_submodule 𝔫.toSubmodule X) (h' : bounded_rational_submodule 𝔨.toSubmodule Y) (n : 𝔨 ≤ 𝔫.normalizer) :
    bounded_rational_submodule (𝔫 ⊔ 𝔨).toSubmodule (X + Y) := by
  let 𝔰 : Lie G := { 𝔫.toSubmodule ⊔ 𝔨.toSubmodule with
    lie_mem' := fun {x y} p q => by
      obtain ⟨a, a1, b, bound_iterated, rfl⟩ := Submodule.mem_sup.1 p
      obtain ⟨a', a2, b', k_leq_R_bound, rfl⟩ := Submodule.mem_sup.1 q
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (𝔫.add_mem (𝔫.add_mem (𝔫.lie_mem a1 a2) ((𝔫.mem_normalizer_iff' _).1 (n k_leq_R_bound) a a1))
        ((𝔫.mem_normalizer_iff _).1 (n bound_iterated) a' a2)) (𝔨.lie_mem bound_iterated k_leq_R_bound) }
  have e : 𝔫 ⊔ 𝔨 ≤ 𝔰 := sup_le (fun _ p => Submodule.mem_sup_left p) fun _ p => Submodule.mem_sup_right p
  refine le_trans (show _ ≤ 𝔫.toSubmodule ⊔ 𝔨.toSubmodule from e) (sup_le (h.trans (Submodule.span_mono fun _ k => ?_))
    (h'.trans (Submodule.span_mono fun _ k => ?_)))
  · exact ⟨(le_sup_left : 𝔫 ≤ 𝔫 ⊔ 𝔨) k.1, bounded_rational_matrix_lie_algebra_height_and_submodule.mono k.2 (Nat.le_add_right _ _)⟩
  · exact ⟨(le_sup_right : 𝔨 ≤ 𝔫 ⊔ 𝔨) k.1, bounded_rational_matrix_lie_algebra_height_and_submodule.mono k.2 (Nat.le_add_left _ _)⟩
theorem sequence_property_under_conditions_submodule_join_and_sequence (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (le_H_plus_one_times_pi : matrix_quadratic_form_bounds.gram_matrix_determinant) (integer_matrix_one : matrix_quadratic_form_bounds.zero_block_matrix) (power_p_minus_one_in_closure : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) {F : ℕ → ℕ} (to_onnf_abbrev : fast_growing_bounds_algebraic.fast_growing_structure F) : lie_algebra_submodule_bound F := by
  rintro g r N hB hg 𝔮 𝔫 h_lie_subalgebra 𝔲 theta_series_sub T T' witt_trunc_lift cross_term_hyp_2 s u val_in_ring_of_int n w ex_witness_2 h_mu_property sz ⟨𝔨, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩
  replace hB : approximation_growth_bounds.growth_param_conditions N := hB
  have n0 : 65536 ≤ N := hB
  obtain ⟨c₀, c1, c0, red⟩ := derivation_eval_structure.rational_approximation_bound_bounded_integer_lifts_and_rational_submodules g N hB (by omega)
  obtain ⟨d1, -, -, -, complex_sum_bounded_by, derivation_six_is_zero⟩ : local_chart_structure_nonvanishing_interpolation g r (E 10 N) := fintype_card_bound_from_params hB (by omega) (by omega) (approximation_growth_bounds.E_mono_left (by decide) _)
  obtain ⟨f, pf, hN⟩ := existence_of_maximal_subalgebra_with_bound choice_q_H_pi_bound a.l.seminorm_axioms_2 a.l.symplectic_embedding_axioms_2 a.l.complex_conjugation_axioms_2 a.l.h_symplectic_axioms a.l.stabilizer_axioms_2 g r _ d1 (existence_of_exponent_for_approximation_property l1 choice_q_H_pi_bound le_H_plus_one_times_pi integer_matrix_one power_p_minus_one_in_closure a.l.seminorm_axioms_2 a.l.symplectic_embedding_axioms_2 a.l.orbit_decomposition_axioms_2 a.l.complex_conjugation_axioms_2
    a.l.orbit_stabilizer_axioms_2 a.l.h_symplectic_axioms a.l.stabilizer_axioms_2 g r c0 _ (hB.E 1) (approximation_growth_bounds.le_R_implies_le_E 1 (by omega)) (approximation_growth_bounds.le_R_implies_le_E 1 (by omega)) c1 (E 10 N) (approximation_growth_bounds.E_add_cancel 9 1 N).le)
  obtain ⟨fn, sum_of_coefficients, hn⟩ := normalizer_bound_for_lie_subalgebra (fin_g_coproduct (g + r)) _ complex_sum_bounded_by derivation_six_is_zero
  have K := poly_growth_bound_fintype_card_alt _ _ derivation_six_is_zero
  have b := (approximation_growth_bounds.approximate_function hB ((transcendental_witness.mono (j := 90) (pf.add (K.comp ((K.comp pf).add (sum_of_coefficients.comp pf))))).val (.le_of_le_R (approximation_growth_bounds.E_geq_R_monotone_lower_bound 10 N))).mono).trans
    ((ekR_bound_by_ackermann6 (by omega) (by omega)).trans ((ackermann_level_ordering (m := 1) (by omega) N).trans (to_onnf_abbrev.le N)))
  have galois_gl_finite_fiber := a.l.orbit_topology g r
  have gram_matrix_determinant := (a.l.orbit_stabilizer_axioms_2 g r).2.2
  obtain ⟨n', w_of_EE_identity, w_of_WEx_identity⟩ := (galois_gl_finite_fiber 𝔫 T n).2.1 T' w
  obtain ⟨γ, i, hr⟩ := (a.l.orbit_decomposition_axioms_2 g r).2.2.2.2.2.2 c₀ red T' w.1
  have i' := units_inv a.l i
  have back : ∀ 𝔩, theta_series_lie_algebra.compatible_tau_lie 𝔩 T' → spectral_gap_data 𝔩 N → ∃ subalgebra_normalizer : Lie (g + r), bounded_rational_submodule subalgebra_normalizer.toSubmodule (f N) ∧ ∃ h_main_5, compatible_data (omega_is_good γ⁻¹.1) subalgebra_normalizer h_main_5 ∧ theta_series_lie_algebra.compatible_tau_lie subalgebra_normalizer (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T') ∧
      theta_series_lie_algebra.shifted_set subalgebra_normalizer (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T') = matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 '' theta_series_lie_algebra.shifted_set 𝔩 T' ∧ ∀ 𝔲, pair_well_formed g 𝔲 ≤ 𝔩 → pair_well_formed g 𝔲 ≤ subalgebra_normalizer := fun 𝔩 h z => by
    obtain ⟨coset_elem, c1⟩ := exists_equivariant_conjugate a.G γ 𝔩
    obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := approx_trace_zero a.G a.l i c1
    obtain ⟨subalgebra_normalizer, m, -, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := (hN _ _ _ hr (t1 _ z) ((sum_bounded_by_next_growth T' w.1).1 h)).2
    exact ⟨subalgebra_normalizer, m, _, (exists_equivariant_conjugate a.G γ⁻¹ subalgebra_normalizer).choose_spec, x1, c0_prime_bound.trans (sum_bounded_by_next_growth T' w.1).2.2.1.symm, fun 𝔲 e => n0_times_c0_cubed_bound 𝔲 (t2 𝔲 e)⟩
  obtain ⟨h_weight_result, m1, -, -, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := back 𝔫 n' sz
  obtain ⟨h_poly_map, double_poly_map, -, -, one_le_y_x, y2, -⟩ := back 𝔨 matrix_right_inverse pair_four_eq_neg_2
  have u1 : pair_well_formed g theta_series_sub ≤ 𝔫 := s.le.2.2.2.trans inf_le_right
  have am := (gram_matrix_determinant T n.1).2.2.2.2.2 𝔲 witt_trunc_lift |>.1
  have am' := am.kernel_membership_iff_stability.1 (h_mu_property w)
  have equiv_gamma_in_lie_algebra := ((galois_gl_finite_fiber _ T (am.top_divides_y0 a.l)).2.1 T' (h_mu_property w)).2.1
  have km : theta_series_lie_algebra.shifted_set 𝔨 T' ⊆ theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 T) T' := matrix_left_inverse.trans (by
    rw [combined_lie_algebra, sup_comm]
    exact centralizer_join_subset a ((gram_matrix_determinant T' w.1).2.2.2.2.2 theta_series_sub cross_term_hyp_2).2.1 ((gram_matrix_determinant T' w.1).1.top_divides_y0 a.l) (lie_subalgebra_in_normalizer a.l theta_series_sub (gram_matrix_determinant T' w.1).1.2.1) (am'.top_divides_y0 a.l)
      ((lie_ideal_kernel_subset u1 _).trans (by rw [w_of_EE_identity, equiv_gamma_in_lie_algebra]; exact h_mu_property)) (lie_ideal_kernel_subset (am'.point_stabilizer_le_submodule a.l) _))
  have noetherian_implies_factorization_opaque : theta_series_lie_algebra.compatible_tau_lie (h_poly_map ⊓ h_weight_result.normalizer) (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T') ∧ theta_series_lie_algebra.shifted_set h_poly_map (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T') ⊆ theta_series_lie_algebra.shifted_set (h_poly_map ⊓ h_weight_result.normalizer) (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T') := by
    obtain ⟨𝔭, p1, p2⟩ := (a.l.orbit_stabilizer_axioms_2 g r).2.1
    have ap := (p2 _ x1.1).1.weight_meets_normalizer a.l x1
    obtain ⟨e1, e2, -⟩ := (galois_gl_finite_fiber h_poly_map _ one_le_y_x).2.2.2.1 _ (ap.top_divides_y0 a.l)
    rw [← inf_assoc, inf_eq_left.2 (show h_poly_map ≤ 𝔭 from fun A h => (p1 A).2 (one_le_y_x.2.1 A h))] at e1 e2
    refine ⟨e1, e2.ge.trans' (Set.subset_inter subset_rfl ?_)⟩
    rw [y2]
    refine (Set.image_mono matrix_left_inverse).trans (((approx_trace_zero a.G a.l i (subalgebra_action_compatibility a.G a.l i theta_series_sub w.1)).2.2 T' w.1).2.2.1.le.trans (lie_ideal_kernel_subset (sup_le (ap.point_stabilizer_le_submodule a.l) ?_) _))
    exact le_inf (fun A h => (p1 A).2 (x1.2.1 A (n0_times_c0_cubed_bound _ u1 h))) ((n0_times_c0_cubed_bound _ u1).trans h_weight_result.le_normalizer)
  have subgroup_finiteness_property_base := (((galois_gl_finite_fiber h_weight_result _ x1).2.2.2.1 _ noetherian_implies_factorization_opaque.1).2.2.2.2 inf_le_right).1
  obtain ⟨𝔪, c1⟩ := exists_equivariant_conjugate a.G γ⁻¹ (h_weight_result ⊔ h_poly_map ⊓ h_weight_result.normalizer)
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := approx_trace_zero a.G a.l i' c1
  obtain ⟨opaque_implication_3, -, implies_four_properties, -⟩ := sum_bounded_by_next_growth _ x1.1
  rw [action_inv_right a.G a.l i w.1] at opaque_implication_3 implies_four_properties
  have up : ∀ 𝔩, matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 '' theta_series_lie_algebra.shifted_set 𝔩 T' ⊆ theta_series_lie_algebra.shifted_set (h_weight_result ⊔ h_poly_map ⊓ h_weight_result.normalizer) (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T') → theta_series_lie_algebra.shifted_set 𝔩 T' ⊆ theta_series_lie_algebra.shifted_set 𝔪 T' :=
    fun 𝔩 h Z z => implies_four_properties.le ⟨_, h ⟨Z, z, rfl⟩, action_inv_right a.G a.l i z.1⟩
  have s1 := up 𝔫 (c0_prime_bound.ge.trans (lie_ideal_kernel_subset le_sup_left _))
  have s2 := up 𝔨 (y2.ge.trans (noetherian_implies_factorization_opaque.2.trans (lie_ideal_kernel_subset le_sup_right _)))
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩ := (galois_gl_finite_fiber 𝔪 T' (opaque_implication_3 subgroup_finiteness_property_base)).2.1 T (s1 (w_of_EE_identity.ge (y_in _ n.1)))
  refine ⟨𝔪, q_bracket_bound, t2 _ ((n0_times_c0_cubed_bound _ u).trans le_sup_left), ?_, not_le.1 fun le => unit_shift_lemma ?_, counting_function_monotone_in_k (t1 _ (lie_submodule_nilpotent_transfer
    (join_preserves_submodule_property m1 (bounded_dual_implies_rational_submodule ((rational_submodule_has_bounded_dual double_poly_map).good_map_inter (hn _ _ m1))) inf_le_right))) b⟩
  · obtain ⟨h_move_result, c2⟩ := exists_equivariant_conjugate a.G γ (combined_lie_algebra 𝔲 T)
    obtain ⟨r1, -, r2, -⟩ := (approx_trace_zero a.G a.l i c2).2.2 T' w.1
    have := centralizer_join_subset a x1 noetherian_implies_factorization_opaque.1 inf_le_right (r1 (am'.top_divides_y0 a.l)) (by rw [c0_prime_bound, ← r2, w_of_EE_identity, equiv_gamma_in_lie_algebra]; exact Set.image_mono h_mu_property)
      ((lie_ideal_kernel_subset inf_le_left _).trans (by rw [y2, ← r2]; exact Set.image_mono km))
    rw [pm_identity, ← equiv_gamma_in_lie_algebra, ← implies_four_properties]
    rintro _ ⟨Z, integer_matrix_one, rfl⟩
    obtain ⟨Z', total_scale, rfl⟩ := r2.ge (this integer_matrix_one)
    rwa [action_inv_right a.G a.l i total_scale.1]
  · have e1 := weight_meet_inequality a.l n' (opaque_implication_3 subgroup_finiteness_property_base) s1
    have e2 := ((galois_gl_finite_fiber 𝔪 T' (opaque_implication_3 subgroup_finiteness_property_base)).2.2.2.1 𝔫 n').2.2.2.1.2 (by rw [inf_comm]; omega)
    rw [← (a.l.rank_exchange g r _ _ _ 𝔲 theta_series_sub T T' s u val_in_ring_of_int w ex_witness_2).2.2]
    exact Set.subset_inter ((s2.trans e2).trans w_of_EE_identity.le) (matrix_left_inverse.trans (lie_ideal_kernel_subset (sup_le (ex_witness_2.point_stabilizer_le_submodule a.l) (s.le.2.2.2.trans inf_le_left)) _))

end diophantine_approximation_bounds_7.submodule_join_and_sequence
