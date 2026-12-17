import Proofs.valuation_integrality_spectral
import Proofs.diophantine_convergence_bounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.galois_sum_bound_prop
open Matrix NumberField Module L weight_decomposition_proximity.padic_centralizer_bound B Filter Topology
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure matrix_reduction_relation)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map transfer_relation_at_N discriminant_log_bound_frobenius_height_conjectures hypotheses_implies_contradiction)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open lie_adjugation_intertwining.R (condition_k_monotone_in_k abs_le_mul_height_one triangle_inequality_gsm span_le_iff map_le_map_mulVecLin bracket_span_closure set_Q_membership rational_matrix_complexification_compat col_mulVec_multiplicative rational_matrix_fixed_by_sigma)
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness p_adic_val)
open almost_complex_lattice_automorphic.LT (rational_to_complex_matrix_embedding ad_rational_lift ad_product_commutes_with_embedding)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open scoped IntermediateField
theorem combined_diophantine_approximation_bound {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {S : zeta_measure_structure} (galois_discriminant_cond : galois_discriminant_condition) (mk : galois_representation_existence) (one_point_to_k : weight_decomposition_proximity.uniform_bounded_prime_existence) (diophantine_property_transfer : form_preservation_diophantine.N.spectral_character_approximation S) {mm : ℕ} {D U₀ D' h_u0_property} (auxiliary_complex_matrix_G_result : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.discriminant_log_bound_witness_extraction S D c)
    (mf' : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.discriminant_log_bound_witness_extraction S D' c) (auxiliary_result_B : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.uniform_bounded_prime_from_conjunction S D D' c) (hypothesis_extension_implies_conclusion : ∃ N ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, ∃ ζ, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry normalized_valuation_ratio_diophantine_approximation_and_valuation ζ ∧ ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.good_subspace_norm_power_decay S D U₀ c N ζ)
    (vanishing_ideal_bound : ∃ N ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, ∃ ζ, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry normalized_valuation_ratio_diophantine_approximation_and_valuation ζ ∧ ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.good_subspace_norm_power_decay S D' h_u0_property c N ζ) {f n₀ : ℕ} (_ : n₀ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (fixed_point_transfer : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.extract_field_extension S D U₀ mm c n₀) (gcd_in_span_bound : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.specialize_number_field S D mm f c) (out : fast_growing_bounds_algebraic.gl_scaling_invariance.specialize_transfer S D D' mm 1) : ∃ c ≤ fast_growing_bounds_algebraic.A 70 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.four_tuple_approximation S D D' U₀ h_u0_property f c := by
  obtain ⟨a, _, n0, span_of_algebra_map_image⟩ := fixed_point_transfer
  obtain ⟨N₀, triangular_action_conditions, dvd_map, c, _, h⟩ := opaque_simultaneous_approximation f_preserves_bound galois_discriminant_cond mk one_point_to_k auxiliary_complex_matrix_G_result mf' auxiliary_result_B hypothesis_extension_implies_conclusion vanishing_ideal_bound (a := 1 * a + (1 + 1 + 1) + 1) (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound) ‹_› n0
  obtain ⟨_, st⟩ := diophantine_property_transfer D
  obtain ⟨b, _, col_dot_symm⟩ := gcd_in_span_bound
  obtain ⟨o, _, main_composite_vanishing_transfer⟩ : ∃ o ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.specialize_transfer S D D' mm o := ⟨1, le_trans (by decide) f_preserves_bound, out⟩
  obtain ⟨g, hg⟩ : ∃ g, g = c + (1 + c + 1) * a + 1 := ⟨_, rfl⟩
  have : g ≤ fast_growing_bounds_algebraic.A 46 normalized_valuation_ratio_diophantine_approximation_and_valuation := hg.trans_le (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  obtain ⟨e₀, _, de⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.shifted_value (i := 60) (E.exists_bound_for_property_c (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound (j := 51) f_preserves_bound) (c := (1 + (g + 1) + 1) * b) (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound))
  constructor
  constructor
  swap
  intro y hy y' hy' k η U U' t B β e e' ψ i q i' q' gp ex _ iterated_power_tower_bounded_height_finiteness lo F _ r main_upper_bound_expression height_zero_real
  obtain ⟨r₁, k₁, r1, commutator_x, f1, derive_transcendence_axioms_from_chain, u, pl⟩ := span_of_algebra_map_image y hy k η U t B i q gp
  obtain ⟨k', R, R', l, j, upper_triangular_forces_zero_column⟩ := h y hy y' hy' k η k₁ r₁ i q i' q' f1 u
  have eta_pos := q.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e_base_sequence : (0 : ℝ) ≤ B := B.cast_nonneg
  have l1 := Real.log_natCast_nonneg r
  have choice_q_H_pi_bound : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hY : finrank ℚ k + η + B + 2 + Real.log |(discr F : ℝ)| + Real.log r = Y
  have homogeneous_valuation_norm_bounds : 2 ≤ Y := by linarith
  have construct_submodule_family : ∀ N, ∀ τ ∈ K R N₀ ⊓ K R' N₀, form_preservation_diophantine.N.local_data_structure_local_embedding_approximation_2 R U t e F N τ → ∃ (p : ℕ) (v : rule_entry p) (d E : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ∃ x w 𝔱 δ₀,
      v.σ = σ ∧ ¬ p ∣ r ∧ main_hypothesis_valuation_integrality_spectral mm (S.C D) y U t v E x w 𝔱 δ₀ ∧ good_eta_pair D.L e (etale_and_subring e 𝔱) F ∧ R'.equidistribution_structure σ p d ∧
        (p + (E + d) : ℝ) ≤ (Y + N) ^ g := fun N τ m cl => by
    have n : (0 : ℝ) ≤ N := N.cast_nonneg
    have Z : 2 ≤ Y + N := by linarith
    have X : finrank ℚ k + η + B + 2 ≤ (Y + N) ^ 1 := poly_q_is (by linarith)
    obtain ⟨p, v, d, d', σ, G, cp, e, p_is_nonunit, cn, n1, shift_two, bp⟩ := upper_triangular_forces_zero_column N (r₁ * (r * N)) (Y + N) τ m cl.1 (mul_pos r1 (mul_pos height_zero_real cl.1))
      (dvd_mul_right _ _) (by linarith) ((le_trans (by exact_mod_cast derive_transcendence_axioms_from_chain) (big_O_mul Z (nat_cast_le_X_pow Z a) (poly_q_is (a := finrank ℚ k) (by linarith)))).trans
        (pow_le_pow_right₀ (one_le_two.trans Z) (by omega))) (by linarith) (limit_commutator_implies_centralization Z r1 (mul_pos height_zero_real cl.1) (commutator_x.trans (big_O_pow X a))
          (limit_commutator_implies_centralization Z height_zero_real cl.1 (poly_q_is (by linarith)) (poly_q_is ((Real.log_le_self n).trans (by linarith)))))
    obtain ⟨E, x, w, 𝔱, δ₀, conditional_select, factorial_bound_le⟩ := pl k' R p v σ d l cp e (mt (·.mul_right _) p_is_nonunit) (lower_monotone_in_level dvd_map G.1) n1
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    exact ⟨p, v, d', E, σ, G, x, w, 𝔱, δ₀, e, fun a => p_is_nonunit ((a.mul_right _).mul_left _), conditional_select,
      cl.2 p v σ E x w 𝔱 δ₀ e (fun a => p_is_nonunit ((a.mul_left _).mul_left _)) cn conditional_select.exists_witness_bounded_search_witness, shift_two, le_trans (by linarith)
        (hg ▸ big_O_add Z bp (factorial_bound_le.trans (big_O_pow (big_O_add Z X ((le_add_of_nonneg_right (by positivity)).trans bp)) a)))⟩
  obtain ⟨N, ⟨τ, m, cl⟩, bN⟩ := de (fun N => ∃ τ ∈ K R N₀ ⊓ K R' N₀, form_preservation_diophantine.N.local_data_structure_local_embedding_approximation_2 R U t e F N τ) Y homogeneous_valuation_norm_bounds (st k' y R U t B j gp e F _ iterated_power_tower_bounded_height_finiteness.fac.1
    inferInstance (Subgroup.index_inf_ne_zero (K_R_index_bound R triangular_action_conditions).1 (K_R_index_bound R' triangular_action_conditions).1)) fun N ⟨τ, m, cl⟩ => by
    obtain ⟨p, v, d, E, σ, G, x, w, 𝔱, δ₀, ev, -, conditional_select, triple_y_one_one_y_inv, -, bp⟩ := construct_submodule_family N τ m cl
    obtain ⟨N', h_in_closure_2, bN⟩ := col_dot_symm k' y R U t B j gp e F p v σ E x w 𝔱 δ₀ iterated_power_tower_bounded_height_finiteness.fac.1 main_upper_bound_expression ev conditional_select triple_y_one_one_y_inv
    have n : (1 : ℝ) ≤ N := by exact_mod_cast cl.1
    have m_divisible_by_three := Real.log_natCast_nonneg N
    have choice_cp_log_q_bound := Nat.cast_add (R := ℝ) p E ▸ Real.log_natCast_nonneg (p + E)
    have Z : 2 ≤ Y + Real.log N := by linarith
    have p0 := v.hp.1.pos
    have le_H_plus_one_times_pi : Real.log (Y + N) ≤ Y + Real.log N := (Real.log_le_log (by linarith) (by nlinarith : _ ≤ (Y + 1) * N)).trans (by
      rw [Real.log_mul (by linarith) (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Y + 1)])
    have choice_H_plus_one_le_2_b := (Real.log_le_log (by positivity) ((add_le_add_right (le_add_of_nonneg_right d.cast_nonneg) _).trans bp)).trans_eq (Real.log_pow _ _)
    exact ⟨N', ⟨σ, G, h_in_closure_2⟩, bN.trans (big_O_pow (le_trans (by linarith) (big_O_add Z (poly_q_is le_rfl)
      (choice_H_plus_one_le_2_b.trans (big_O_mul Z (nat_cast_le_X_pow Z g) (poly_q_is le_H_plus_one_times_pi) (Real.log_nonneg (by linarith)))))) b)⟩
  obtain ⟨p, v, d, E, σ, -, x, w, 𝔱, δ₀, ev, p_is_nonunit, conditional_select, triple_y_one_one_y_inv, shift_two, bp⟩ := construct_submodule_family N τ m cl
  have := i.2.1
  have := product_sum_eval k
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ((galois_discriminant_cond k).1.trans_ne finrank_pos.ne') σ.1
  replace bp := bp.trans (big_O_pow (big_O_add homogeneous_valuation_norm_bounds (poly_q_is le_rfl) bN) g)
  refine ⟨p, v, (E + d) ^ o, minpoly ℚ δ₀, p_is_nonunit, ?_, main_composite_vanishing_transfer k' y R U t B j gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ₀ ex iterated_power_tower_bounded_height_finiteness ev conditional_select triple_y_one_one_y_inv shift_two m0
    fun l _ z => ?_⟩
  · push_cast
    exact big_O_add homogeneous_valuation_norm_bounds ((le_add_of_nonneg_right (by positivity)).trans bp) (big_O_pow ((le_add_of_nonneg_left p.cast_nonneg).trans bp) o)
  obtain ⟨⟨γ, a⟩, γ', a'⟩ := And.intro (R.ex (σ ^ (m * z))) (R'.ex (σ ^ (m * z)))
  rw [← map_pow, ← map_pow]
  exact p_module_equiv_scalar_compat (abs_bound R a) (abs_bound R' a') (lo _ γ γ' (fixing_subgroup_membership.1 (by rw [pow_mul]; exact pow_mem hm z)) a a')
  exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
end almost_complex_lattice_automorphic.valuation_integrality_spectral.galois_sum_bound_prop
