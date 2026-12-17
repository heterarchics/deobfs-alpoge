import Proofs.frobenius_lift_transfer
import Proofs.bounded_field_degree_2
import Proofs.p_adic_frobenius_lift
import Proofs.sieve_level_bounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
open Matrix data_bundle_almost_complex_lattice_automorphic K filtration_structure_filtration_weight_decomposition IsLocalRing
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data Over)
open algebraic_group_decomposition.special_vectors_and_weights (group_map_ring_hom_preserves_membership)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L L' M d : ℕ} {a : refined_local_solution_data e.w 𝒞 e.s L}
  {a' : refined_local_solution_data e.w 𝒞 e.s L'} {η : a'.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : sq_matrix D.n ℚ} {P P' Q : triplet_structure e} {b h h' : sq_matrix e.s.N e.K}
  {G G₀ k : sq_matrix e.s.N e.W} {x : a.R →+* e.W}
theorem base_case_level_3 (w : loc_global_hypotheses) (n : level_two_local_ring_property_p_adic_valuation_galois_2) : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 3)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) local_ring_group_membership_condition := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X.sieve_level_predicate.up ( (sieve_bound_30k n).mono fun _ ⟨_, l, u⟩ A _ _ j => u A (factorial_invertible_in_subring_bounded w l j fun _ => trivial))
def prop_at_level_sieve_and_relation_foundation {n_dim_2 : ℕ} {s_t_type : fast_growing_bounds_algebraic.Y.bound_predicate} {X : Prop} {S : prime_property_type} (_ : X = sieve_level_predicate (term_lkhxgh := n_dim_2) (Sₜ := s_t_type) S) (e : p_adic_data_structure D 𝒞 p) : Prop := S e
namespace hensel_lift_structure
variable (κ : hensel_lift_structure e)
include κ
variable (red : prop_at_level_sieve_and_relation_foundation (rfl : equivalence_relation_and_approximation = sieve_level_predicate (term_lkhxgh := _) (Sₜ := _) _) e) (coherence_axiom_holds : prop_at_level_sieve_and_relation_foundation (rfl : strong_equivalence_and_integral_property = sieve_level_predicate (term_lkhxgh := _) (Sₜ := _) _) e)
include coherence_axiom_holds
theorem membership_in_top (f : period_domain_seminorm_axiom_bundle P h b) : b ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ := by
  obtain ⟨k, -, -, m⟩ := f
  obtain ⟨k', u, t⟩ := (coherence_axiom_holds.2 P _ b m).2.1
  have := mul_mem (mul_mem m.1 (t ▸ mul_mem (seq_q_param_toM u) (algebraic_group_decomposition.torus_in_group_G (algebraic_group_decomposition.unit_action_in_T _ trivial trivial)))) (κ.unit_inverse_in_group (G_set_map_sigma_closed m.1)).2.2
  rwa [mul_assoc, mul_assoc _ _ _⁻¹, (κ.unit_inverse_in_group (G_set_map_sigma_closed m.1)).1, mul_one, ← mul_assoc, (κ.unit_inverse_in_group m.1).1, one_mul] at this
include red
theorem relation_preserved_under_theta (f : period_domain_seminorm_axiom_bundle P h b) {θ} (m : θ ∈ e.good_p_adic_elements) : period_domain_seminorm_axiom_bundle (P.mul_preservation θ) h b := by
  obtain ⟨k, mk, derive_transcendence_axioms_from_chain, w⟩ := f
  obtain ⟨_, w', k', mk', rfl⟩ := (coherence_axiom_holds.2 P _ b w).2.2.1 θ m
  obtain ⟨mul_height_exp_bound_algebraic_dependence_transfer_3, c, x, t, -⟩ := w
  obtain ⟨-, c', x', t', -⟩ := id w'
  obtain ⟨k₁, -, f₁, s⟩ := (red.2.2 P c _ _ t).2.2.2.2 θ m c' _ _ t'
  have s : e.C k' * k₁ = 1 := ((IsUnit.of_mul_eq_one _ (κ.unit_inverse_in_group mul_height_exp_bound_algebraic_dependence_transfer_3).1).map e.K.subtype.mapMatrix).mul_left_cancel
    (((mul_assoc _ _ _).symm.trans (congrArg (· * k₁) (degree_bound_smul _ _ _).symm)).trans (s.symm.trans (mul_one _).symm))
  exact ⟨k * k', mul_mem mk mk', relation_mul_limit_integral_valuation derive_transcendence_axioms_from_chain fun i j l => Subtype.ext
    (cancel_2 f₁ (isUnit_det_of_left_inverse s).isRegular (s ▸ modulus_exponent_shifted.one_satisfies_congruence) i j l), mul_assoc h k k' ▸ w'⟩
omit coherence_axiom_holds
theorem exists_intermediate_relation (local_ring_membership_result : local_ring_group_membership_condition e) (m : structure_special_element_closure_congruence P h b) (s : e.equivalence_mod_G h h') (w : e.unit_congruence_pair ⊤ b h' G) : ∃ Q, approx_pair_polynomial_approximation_bounds_2 P Q ∧ period_domain_seminorm_axiom_bundle Q h' b := by
  obtain ⟨mul_height_exp_bound_algebraic_dependence_transfer_3, c, x, t, φ, G₁, l, fb, z⟩ := m
  obtain ⟨k, mk, rfl⟩ := s
  obtain ⟨mk', k, rfl, ack_monotone_add⟩ := κ.inverse_and_lift_in_subring mk
  have cm := phi_galois_inverse (κ.auxiliary_scalar_multiplication_condition mul_height_exp_bound_algebraic_dependence_transfer_3 z w.2.2) (bounded_det_F ack_monotone_add)
  obtain ⟨g, component_x, rfl⟩ := w.2.1
  obtain ⟨g₁, h_group_congruence, s⟩ := κ.implies_group_congruence_and_maximal_ideal_3 t.1 κ.w_is κ.lift_p_exists ⟨φ, l, fb⟩
  have gl_int_to_matrix_R := κ.k.gl_int_to_matrix_R _ _ _ (modulus_exponent_shifted.lift_trivial_congruence e t.1 l) _ _ _ x (κ.prime_span_is_prime κ.w_is)
  obtain ⟨Z, ⟨lo, f⟩, -⟩ := gl_int_to_matrix_R.2 _ (action_inverse_id ack_monotone_add) fun i j q => filtration_structure_filtration_weight_decomposition.truncated_composition_in_kernel κ.lift_p_exists (fun a h => Ideal.mem_span_singleton.1
    ((κ.maximal_ideal_eq_span_p_group_congruence_and_maximal_ideal ▸ maximalIdeal.isMaximal e.W).isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) (by
      have : k⁻¹.map e.sigma_on_W * weight_condition_commute_frobenius p e.H e.μ e.W = weight_condition_commute_frobenius p e.H e.μ e.W * (g * k⁻¹ * g₁⁻¹) := by
        rw [← mul_assoc, ← mul_assoc, cm, s, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (bounded_det_F h_group_congruence)]
      have := congrFun₂ this i j
      obtain ⟨n, hn⟩ : ∃ n, (1 - e.H.wt i ⬝ᵥ e.μ).toNat = (1 - e.H.wt j ⬝ᵥ e.μ).toNat + (1 + n) :=
        ⟨(e.H.wt j ⬝ᵥ e.μ - e.H.wt i ⬝ᵥ e.μ - 1).toNat, by have := abs_le.1 (wt_mu_dot_product_bound e.toapprox_condition_A j); omega⟩
      rw [weight_condition_commute_frobenius, mul_diagonal, diagonal_mul, hn, mul_comm, pow_add, mul_assoc, pow_add, pow_one, mul_assoc] at this
      exact ⟨_, (κ.w_is.1.pow _).left this⟩)
  obtain ⟨x', ⟨m, Y, ty, f'⟩, -⟩ := gl_int_to_matrix_R.1 Z lo
  obtain ⟨coefficient_inl, discriminant_coeff⟩ := κ.implies_conditions t.1 (κ.prime_span_is_prime κ.w_is) m (good_matrix_ideal_congruence ty)
  have ae := (κ.h_mu_property κ.w_is).ex_mul_vec_eq_id (Z := (p : e.W) • Z) fun i q => lo i (right_ne_zero_of_mul q)
  have f := relation_mul_limit_integral_valuation f (product_inverse_in_S f' (bounded_det_F (bounded_mul_F coefficient_inl ae)))
  rw [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det_F ae)] at f
  have def_height_bounds_and_constructions_5 : Y⁻¹.map e.W.subtype ∈ _ := inv_map_ring_hom (bounded_det_F coefficient_inl) e.W.subtype ▸ (κ.inverse_and_lift_in_subring (group_map_ring_hom_preserves_membership e.W.subtype (isUnit_of_mul_isUnit_left (y := 3)
    (by norm_num; exact (κ.h_mu_property κ.w_is).scaled_matrix_entry_expansion)) (fun w _ => w.2) (local_ring_membership_result _ (.id _) Y coefficient_inl (κ.maximal_ideal_eq_span_p_group_congruence_and_maximal_ideal ▸ discriminant_coeff)))).1
  obtain ⟨Q, gamma_existence_2, t'⟩ := (red.2.2 P c _ _ t).2.2.1 (e.ι.comp x') (fun r => (max_bound_bounded_arithmetic_instances_3_2 _ _).1 (relation_respects_ideal_map m _ κ.swap_sum_components.ge r))
    (e.C (h * Y⁻¹.map e.W.subtype))
  obtain ⟨G', φ', l', h_eq_8⟩ := κ.exists_for_ring_hom t.1 κ.w_is κ.lift_p_exists x'
  refine ⟨Q, ⟨gamma_existence_2, c, _, _, _, φ, p, _, ?_, t', ?_, ideal_relation_map ty e.ι (span_natCast_le_comap _)⟩, _, mul_mem mk' def_height_bounds_and_constructions_5, ?_, ?_⟩
  · rwa [← C_map_subtype_commutes, ← degree_bound_smul, mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (bounded_det_F coefficient_inl), Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  · have := κ.p_gt_three
    rw [show e.v.ν (p : e.w.V).1 = _ from e.v.hp.2]
    exact pow_lt_self_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hasDerivAt_product_scaled.one_lt)) (by omega)
  · rw [← inv_map_ring_hom (bounded_det_F ack_monotone_add), ← Matrix.map_mul]; exact quotient_ker_map_first f _
  · rw [mul_assoc, ← mul_assoc (k.map _), (κ.unit_inverse_in_group (seq_q_param_toM mk)).1, one_mul]
    exact ⟨mul_mem mul_height_exp_bound_algebraic_dependence_transfer_3 (seq_q_param_toM def_height_bounds_and_constructions_5), c, x', t', φ', G', l', h_eq_8, scalar_mul_sigma_identity z
      (phi_galois_inverse (κ.uniqueness_mod_p_group_congruence_and_maximal_ideal t.1 κ.w_is κ.lift_p_exists ⟨φ, l, fb⟩ ⟨φ', l', h_eq_8⟩ (good_matrix_ideal_congruence ty)) (bounded_det_F coefficient_inl))⟩
end hensel_lift_structure
theorem main_inductive_step_sieve_and_relation_foundation (k : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 4)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) hensel_lift_structure) (local_ring_membership_result : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 3)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) local_ring_group_membership_condition) (red : equivalence_relation_and_approximation) (coherence_axiom_holds : strong_equivalence_and_integral_property) : galois_property_of_relation := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( (k.tower_le_prod (local_ring_membership_result.tower_le_prod (sieve_level_predicate.tower_le_prod red coherence_axiom_holds))).mono
  fun _ ⟨κ, n, r, s⟩ _ _ _ => ⟨fun f => ⟨κ.existence_of_G f, fun _ t => eq_integer_lift t f, fun _ => κ.relation_preserved_under_theta r s f,
    fun N _ _ w => Galois_action_preserves_structure (κ.membership_in_top s f) w N⟩, fun _ _ => κ.exists_intermediate_relation r n⟩)
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
