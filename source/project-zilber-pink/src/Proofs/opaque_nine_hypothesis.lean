import Proofs.sigma_frobenius_lift
import Proofs.bounded_field_degree_2
import Proofs.uniform_property_levels
import Proofs.hensel_lift_consistency
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
open Matrix K A MvPowerSeries
open filtration_structure_filtration_weight_decomposition (map_weight_support_and_adic_conditions_3 action_inverse_id bounded_det_F bounded_mul_F one_weight_support_and_adic_conditions quotient_ker_map_first inv_map_ring_hom map_weight_support_and_adic_conditions_4)
open modulus_exponent_shifted (hensel_lift_structure ideal_relation_map taylor_eval_irrelevant_extra_data ideal_pp_map teichmuller_lift_p_odd_prime lift_trivial_congruence lift_existence_hensel_lift_isometry_admissibility_2)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p M N L L' : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {y y' z z' : vec_2 D.n ℝ} {α β : sq_matrix D.n ℚ}
  {u u' v v' κ : sq_matrix D.n (contraction_like_map p)} {τ' : e.w.V →+* e.w.V} {a a' b b' : refined_local_solution_data e.w 𝒞 e.s L} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  {A : Type} [CommRing A]
section
variable (K : hensel_lift_structure p e.H e.μ ⊤) (T : structure_equiv_lift u τ' ι)
include T
include K
end
variable (h3 : 3 < p) (G : hypothesis_structure_nonzero_weights e e.v.σ τ')
include G
include h3
variable (fn : homomorphism_compatibility) (mk_indexed_function : ring_homomorphism_properties) (c : M.Coprime p) {a a' b b' : refined_local_solution_data e.w 𝒞 e.s (3 * M)} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  (T : structure_equiv_lift u τ' ι) (T' : structure_equiv_lift u' τ' ι') (h_m_prime_bound : κ ∈ unit_approximation_set D p 3)
include fn mk_indexed_function
include c T T' h_m_prime_bound
omit h3 G fn mk_indexed_function c T T' h_m_prime_bound
theorem opaque_nine_hypothesis_conclusion (fn : homomorphism_compatibility) (mk_indexed_function : ring_homomorphism_properties) (leaf_2 : loc_global_hypotheses) (embed_to_r_vector : power_series_ring_properties) (ty : hensel_lift_step2) (nat : hensel_lift_step1) (gl_int_to_matrix_R : matrix_factorization_step2) (grp : unit_group_and_sato_tate_property_p_adic_valuation_galois_2) (property_one_from_group_and_function : frobenius_power_compatibility) :
    sigma_map_compatibility := fun D 𝒞 g ite_choice => by
  obtain ⟨c1, -, K⟩ := modulus_exponent_shifted.tale_main_theorem ty nat gl_int_to_matrix_R _ _ g.H g.hH.1
  obtain ⟨c2, -, grp⟩ := grp D 𝒞 g ite_choice
  obtain ⟨abs_le_one_cases, -, property_one_from_group_and_function⟩ := property_one_from_group_and_function D 𝒞 g ite_choice
  refine ⟨c1 + c2 + abs_le_one_cases + 1, by omega, fun p _ e he hc r N 𝔞 P Q P' Q' ⟨⟨k, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩, ⟨k', pair_four_eq_neg_2, K_difference_in_span, bounded_isotropic_set_cardinality⟩, st⟩ countable_polynomial box_theta_transform => ?_⟩
  replace grp := (grp p e he (by omega)).2.2.2.1
  replace property_one_from_group_and_function := fun P => (property_one_from_group_and_function p e he (by omega) 1 P).2
  subst he
  replace K := K ⊤ p e.μ hasDerivAt_product_scaled (by omega) (modulus_exponent_shifted.power_bounds e.toapprox_condition_A)
  have h3 := K.hp.2
  simp only [pow_one] at property_one_from_group_and_function
  obtain ⟨τ', G⟩ := (sigma_iterate_existence h3 fn grp).1
  have bij := (leaf_2.2 p e.toLoc).2.2.2.2.1
  refine ⟨⟨_, _, _, _, _, _, map_sigma_preserved_p_adic_approximation_main_3 embed_to_r_vector bij 𝔞.ok⟩, rfl, rfl, ⟨_, G_set_map_sigma_closed (.inr rfl) matrix_right_inverse, quotient_ker_map_first matrix_left_inverse e.σ.toRingHom,
    ?_⟩, ⟨_, G_set_map_sigma_closed (.inr rfl) pair_four_eq_neg_2, quotient_ker_map_first K_difference_in_span e.σ.toRingHom, ?_⟩, fun M c => ?_⟩
  · have := (property_one_from_group_and_function P P' countable_polynomial).2.2.2.2 _ _ unit_shift_lemma
    rwa [Matrix.map_mul] at this
  · have := (property_one_from_group_and_function Q Q' box_theta_transform).2.2.2.2 _ _ bounded_isotropic_set_cardinality
    rwa [Matrix.map_mul, map_sigma_commute] at this
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, admissible_from_relation, ma', bound_upper_root_height_bounds_3, h_frame_k_eq, f, k, f', k', rfl, rfl, t, t', x, Y, ty, ψ⟩ := st M c
  obtain ⟨y, u, m⟩ := G.ex (t.2.elim fun _ o => convergence_implies_membership_idempotent_eigenvalue_bounds (convergence_from o.1))
  obtain ⟨y', u', m'⟩ := G.ex (t'.2.elim fun _ o => convergence_implies_membership_idempotent_eigenvalue_bounds (convergence_from o.1))
  obtain ⟨b, ι, T⟩ := exists_equiv h3 G (c.pow_left 2) admissible_from_relation m
  obtain ⟨b', ι', T'⟩ := exists_equiv h3 G (c.pow_left 2) ma' m'
  obtain ⟨P₂, a1, delta_x_expansion_sum, t1⟩ := map_sigma_lift G embed_to_r_vector K T m bound_upper_root_height_bounds_3 t
  obtain ⟨Q₂, a2, delta_eq_difference, t2⟩ := map_sigma_lift G embed_to_r_vector K T' m' h_frame_k_eq t'
  obtain ⟨s, s1, -⟩ := r.sg
  have q := cons_bit embed_to_r_vector hasDerivAt_product_scaled r.nat_poly_bound_growth_bound_predicates.1
  rw [map_sigma_commute, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds _ (iterate_ring_hom_compatibility q N)] at t2
  have ψ' := transport_relation_under_ring_hom h3 G fn mk_indexed_function (c.pow_left 2) T T' (modular_set_mul_closed h_frame_k_eq (inverse_in_level_set h3 bound_upper_root_height_bounds_3)) bij (s := s) (by
    rw [← RingHom.comp_assoc, s1]; exact RingHom.ext fun w => congrArg r.ι (map_C _ _)) ψ
  have ty' := T'.transfer_relation_c K r.local_ring_lift_condition.1 fun φ => ideal_relation_map s (ty φ) (ideal_pp_map s)
  obtain ⟨_, -, z, -⟩ := t'.1
  rw [← RingHom.comp_assoc _ r.ι, s1] at ψ' ty'
  rw [Matrix.map_mul, factorial_power_bound_inductive_growth_and_conjugacy_bounds _ s1, Matrix.map_mul (f := MvPowerSeries.map e.sigma_on_W), Matrix.map_mul (f := MvPowerSeries.map e.sigma_on_W),
    inv_map_ring_hom (bounded_det_F z), matrix_construction_map_ring_hom q] at ψ'
  refine ⟨P₂, Q₂, b, b', _, _, ((property_one_from_group_and_function P P' countable_polynomial).1 _ _ delta_x_expansion_sum).1 e1, ((property_one_from_group_and_function Q Q' box_theta_transform).1 _ _ delta_eq_difference).1 e2, T.m.2, T'.m.2, a1 ▸ modular_set_mul_closed m.1 bound_upper_root_height_bounds_3,
    a2 ▸ modular_set_mul_closed m'.1 h_frame_k_eq, _, _, _, _, rfl, rfl, t1, t2, _, _, ty', ?_⟩
  rw [a1, a2, Matrix.mul_inv_rev, ← mul_assoc, mul_assoc u']
  exact ψ'
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
