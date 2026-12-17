import Proofs.local_existence_main
import Proofs.bounded_field_degree_2
import Proofs.diophantine_lift_condition
import Proofs.teichmuller_derivation_property
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
open Matrix K A
open filtration_structure_filtration_weight_decomposition (map_weight_support_and_adic_conditions_3 bounded_det_F one_weight_support_and_adic_conditions quotient_ker_map_first relation_mul_limit_integral_valuation product_inverse_in_S)
open modulus_exponent_shifted hiding constraint_relaxation
open matrix_degree_bounded (le_pow_base_bound)
theorem main_result_p_adic_approximation_main (ty : hensel_lift_step2) (nat : hensel_lift_step1) (gl_int_to_matrix_R : matrix_factorization_step2) (fb : teichmuller_lift_step2) (property_N : algebraic_group_decomposition.integral_lattice_basis_property) (leaf_2 : loc_global_hypotheses) (red : equivalence_relation_and_approximation) : diophantine_approximation_lift_condition := fun D 𝒞 g ite_choice => by
  obtain ⟨c1, -, E⟩ := hensel_lift_consequence_under_seven_hypotheses ty nat gl_int_to_matrix_R fb property_N leaf_2 red D 𝒞 g ite_choice
  obtain ⟨c2, -, fiber_norm_scaling⟩ := strong_equivalence_integral_property ty nat gl_int_to_matrix_R fb property_N leaf_2 red D 𝒞 g ite_choice
  refine ⟨c1 + c2 + 1, by omega, ?_⟩
  rintro p _ e rfl l M q a admissible_from_relation P P' b x h k x' h' k' Y bound_upper_root_height_bounds_3 ⟨F₀, o, w⟩ n ⟨k₁, matrix_right_inverse, matrix_left_inverse, i, c₁, x₁, u₁, -⟩ t a' f' z
  replace E := E p e rfl (by omega)
  replace fiber_norm_scaling := (fiber_norm_scaling p e rfl (by omega)).1
  have h3 := E.p_gt_three
  obtain ⟨-, c, m, j, s, matrix_compatibility_under_map⟩ := e.full_system_cond.tag_of _ a admissible_from_relation
  have bounded_of_succ : ∀ {x y F}, a.is_pull_family x y F → c.is_pull_family (x.comp j.toRingHom) y F := fun o => by
    have := composition_map_relation_preservation h3 (Dvd.intro _ rfl) matrix_compatibility_under_map o
    rwa [Units.val_one, identity_map_ofReal, identity_map_ofReal, Matrix.one_mul] at this
  have t' := pull (E.K ⊤) (integral_at_top admissible_from_relation) (E.K ⊤) (integral_at_top m) (η := j.toRingHom) one_weight_support_and_adic_conditions (fun i => by
    rw [derivation_compatibility_condition_p_adic_valuation_galois_2, inv_one, Matrix.one_mul, Matrix.mul_one, show (1 : sq_matrix _ a.R).map ((prod_pow_units a).d i) = 0 from Matrix.ext fun k l => by
      rw [map_apply, one_apply]; split_ifs <;> simp, zero_add]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg₂ (a.d i · • ·) (s j).1.symm (funext fun c => ((s j).2 c).symm)))
    E.prime_span_is_prime (t (.id _)).1 (t _)
  rw [identity_map_ofReal, identity_map_ofReal, inv_one, Matrix.one_mul, Matrix.mul_one] at t'
  have T := E.t t'
  have u : shift_le_x P c _ (e.C (h * k.map e.W.subtype)) := relation_forward_direction m (by rw [← w]; exact eq_refl_idempotent_eigenvalue_bounds) bound_upper_root_height_bounds_3 (bounded_of_succ o)
  obtain ⟨U, r, v⟩ := relation_closeness_transfer h3 u (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 T.lower_tail_sup) (matrix_map_K_to_C e (h' * matrix_to_complex e k'))
  have n' : approx_pair_polynomial_approximation_bounds_2 P U := relation_construction r (by
    rw [show matrix_map_subtype e (Y.map e.ι) = matrix_map_K_to_C e (matrix_to_complex e Y) from rfl, ← map_mul (matrix_map_K_to_C e), Matrix.mul_assoc, ← map_mul (matrix_to_complex e)]
    exact (congrArg (fun z => shift_le_x P c _ (e.C z)) z).mpr u) v T
  have i_two_ge_one := unit_determinant_in_group (membership_relaxation matrix_right_inverse)
  have inv_gamma_mul_eq_one : IsUnit h'.det := isUnit_of_mul_isUnit_left (det_mul h' k₁ ▸ unit_determinant_in_group i)
  have e1 := (fiber_norm_scaling _ _ (E.trans (fiber_norm_scaling _ _ n).1 n')).2.2.2.2 _ _ _ _ _ _ u₁ v (((isUnit_iff_isUnit_det _).2 (unit_determinant_in_group i)).map (matrix_map_K_to_C e)) (by
    rw [← filtration_structure_filtration_weight_decomposition.inv_map_ring_hom (unit_determinant_in_group i)]
    refine (Matrix.map_mul (f := e.K.subtype) (L := (h' * k₁)⁻¹) (M := h' * matrix_to_complex e k')) ▸ quotient_ker_map_first ?_ _
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ inv_gamma_mul_eq_one]
    exact relation_mul_limit_integral_valuation (product_inverse_in_S matrix_left_inverse i_two_ge_one) (quotient_ker_map_first f' _))
  obtain ⟨y, β, F, e2, alg_struct, o'⟩ := relation_backward_direction v
  have pm_identity := q.pow_left 2
  obtain ⟨γ, g1, sp, cg⟩ := equiv_witness_relation h3 (equiv_symmetric_idempotent_eigenvalue_bounds h3 (rel_implies r e2)) good_homomorphism_data.identity_2 good_homomorphism_data.identity_2 alg_struct bound_upper_root_height_bounds_3 _
    (Nat.pos_of_ne_zero fun z => (hasDerivAt_product_scaled (p := p)).ne_one (by simpa [z] using pm_identity)) pm_identity
  obtain ⟨x'', F', o₂, iterate_99⟩ := existence_of_close_ring_hom o (approximation_symm sp)
  have tolerance_epsilon := congruence_inverse_group_action_mul g1 o'
  have g_inverse_lipschitz := eq_scaled_up (bounded_of_succ o₂) tolerance_epsilon (bounded_integer_matrix_independent_structure.close_rings_symm (fun f => iterate_99 (j f)) (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 T.lower_tail_sup))
  obtain rfl : x'' = e.ι.comp x' := RingHom.ext fun f => by simpa using RingHom.congr_fun g_inverse_lipschitz (j.symm f)
  refine ⟨⟨multiplicative_action_instance γ y, semiconj_map p (int_vec_to_rat γ) * β, _⟩, eq_trans_idempotent_eigenvalue_bounds e1 (eq_trans_idempotent_eigenvalue_bounds e2 (eq_from_gamma_data g1 rfl rfl ?_)), modular_set_mul_closed (unit_in_level_set h3 (gamma_construction_in_special_set g1)) alg_struct,
    relation_M_symmetric cg, F', o₂, rfl⟩
  rw [unique_idempotent_eigenvalue_bounds h3 dvd_rfl (bounded_of_succ o₂) tolerance_epsilon, Matrix.mul_assoc, Matrix.mul_assoc, ← is_unit_inverse, norm_of_unit_mul_inv_eq_one (unit_for g1), Matrix.mul_one]
  rfl
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
