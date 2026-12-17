import Proofs.lagrange_eq_equivalence
import Proofs.bounded_field_degree_2
import Proofs.idempotent_eigenvalue_prop
import Proofs.frobenius_lift_compatibility
import Proofs.hensel_teichmuller_lift_steps
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
open Matrix data_bundle_almost_complex_lattice_automorphic K
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound multiplicative_submultiplicative has_good_index refined_local_solution_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p d : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p} {P Q T : triplet_structure e} {y y' : vec_2 D.n ℝ} {α : sq_matrix D.n ℚ}
  {a a' η : sq_matrix D.n (contraction_like_map p)} {c c' : refined_local_solution_data e.w C e.s 3} {h h' : sq_matrix e.s.N ℂ}
variable (h3 : 3 < p)
include h3
omit h3
theorem unit_group_sato_tate_lift_consistency (grp : unit_group_and_sato_tate_property_p_adic_valuation_galois_2) (main_result_group_scaling : main_prop_definition_idempotent_eigenvalue_bounds) (leaf_2 : loc_global_hypotheses) (fixed_point_neighborhood_convergence : hensel_lifting_etale) (typeclass_composition : lift_consistency_property) (fb : teichmuller_lift_step2) (Iwasawa_decomposition : algebraic_group_decomposition.group_decomposition_property_algebraic_group_decomposition) : equivalence_relation_and_approximation := fun D C g ite_choice => by
  obtain ⟨c1, -, grp⟩ := grp D C g ite_choice
  obtain ⟨c2, -, main_result_group_scaling⟩ := main_result_group_scaling D C g ite_choice
  obtain ⟨abs_le_one_cases, -, typeclass_composition⟩ := typeclass_composition D C g ite_choice
  obtain ⟨main_result_step_three, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨linear_bound_coefficient, -, Iwasawa_decomposition⟩ := Iwasawa_decomposition _ _ g.H g.hH.1
  refine ⟨c1 + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + 3, by omega, fun p _ e he hc => ?_⟩
  obtain ⟨h_main_conjunction, G2, ad_cubed_eq_ad, -⟩ := grp p e he (by omega)
  replace main_result_group_scaling := main_result_group_scaling p e he (by omega)
  replace typeclass_composition := typeclass_composition p e he (by omega)
  subst he
  have h3 : 3 < p := by omega
  have n := lifting_property_sufficient_condition ad_cubed_eq_ad
  refine ⟨fun P o => ?_, fun P Q => ⟨eq_symm_idempotent_eigenvalue_bounds, fun r => ⟨equiv_symmetric_idempotent_eigenvalue_bounds h3 r, fun T t => t.elim (equiv_transitive_idempotent_eigenvalue_bounds h3 r) fun t => ?_,
    fun η => equiv_preserved_under_transform h3 n r⟩⟩, fun P c x h u => ⟨fun η g => ?_, fun Q c' x' h' r v => ?_, fun x' t => relation_closeness_transfer h3 u (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 t),
      fun Q => relation_eq_uniqueness h3 u, fun η g c' x' h' v => ?_⟩⟩
  · obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
    obtain ⟨c, m, x, E, w⟩ := block_to_move_alt (u.pair_relation_preserves_integrality o.1)
    obtain ⟨F, v⟩ := eq_exists_left (P := (⟨y, a, (1 : sq_matrix e.s.N ℂ) * E⟩ : triplet_structure e)) u
    have t := relation_forward_direction m v k w
    refine ⟨equiv_transfer u u k (pair_relation_def.identity_2 (u.pair_relation_preserves_integrality o.1)), ⟨F, c, x, t⟩, ?_, fun η => eta_equals_one_under_conditions h3 n o⟩
    obtain ⟨x', iterate_99⟩ := exists_lift_etale_ring_hom leaf_2 fixed_point_neighborhood_convergence e.toLoc c.t ⟨c.list_to_fin_function, c.exists_compl_x⟩ c.etale_and_subring x
    obtain ⟨Q, ⟨_, _, s, s', j, r⟩, t'⟩ := relation_closeness_transfer h3 t iterate_99 ((1 : sq_matrix e.s.N e.K).map e.K.subtype)
    obtain ⟨⟨φ, l⟩, ok⟩ := typeclass_composition 3 c m
    obtain ⟨-, nat_poly_bound_growth_bound_predicates, -, p_lifts_to_ring, -⟩ := leaf_2.2 p e.toLoc
    obtain ⟨⟨G, f, -⟩, wn⟩ := fb ⊤ p e.μ hasDerivAt_product_scaled (by omega) (power_bounds _) _ _ _ (ok φ l).1 _ e.sigma_on_W x' nat_poly_bound_growth_bound_predicates p_lifts_to_ring
    obtain ⟨g, ⟨⟨i, -⟩, -⟩, rfl⟩ := (wn G f).1
    refine ⟨Q, (p : e.K) • ((weight_condition_commute_frobenius p e.H e.μ e.W * g).map e.W.subtype)⁻¹, equiv_transfer (eq_component_extraction s :) (eq_component_extraction s') j r, one_mem _, c, x', t', φ, _, l,
      f, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, smul_mul_assoc, nonsing_inv_mul]
    rw [← isUnit_iff_isUnit_det, Matrix.map_mul, weight_condition_commute_frobenius, diagonal_map (map_zero _)]
    refine .mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => ?_)) (i.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast, ← e.hϖ]
    exact e.ϖ.isUnit.pow _
  · obtain ⟨_, _, s, s', j, r⟩ := r
    exact ⟨_, _, s, eq_trans_idempotent_eigenvalue_bounds (eq_symm_idempotent_eigenvalue_bounds t) s', j, r⟩
  · obtain ⟨y, a, E, w, k, o⟩ := relation_backward_direction u
    exact existence_of_valid_Q_relation_factorization_and_transfer_2 h3 n u.1 (eq_respects_sieve_and_relation_foundation w η) (target_set_mul_closed k.1 (G2 g)) o
  · obtain ⟨x'', h'', s, t⟩ := relation_compatibility_with_equivalence h3 u r v
    exact ⟨x'', h'', s, valuation_lt_one_iff_idempotent_eigenvalue_bounds.2 t⟩
  obtain ⟨y, a, E, w, k, o⟩ := relation_backward_direction u
  obtain ⟨y', a', E', w', k', o'⟩ := relation_backward_direction v
  obtain ⟨d, cd, α, hk, (rfl : y' = transpose_2 α y), (rfl : a' = semiconj_map p α * (a * η)), f⟩ := eq_trans_idempotent_eigenvalue_bounds (eq_symm_idempotent_eigenvalue_bounds (eq_respects_sieve_and_relation_foundation w η)) w'
  obtain ⟨j, -, fl, t⟩ := coprime_over_relation h3 u.1 v.1 cd hk o o'
  have inverse_mul_self_eq_one_conjugate_transpose_eigenvalue : ∀ k ∈ unit_approximation_set D p 3, k ∈ e.good_p_adic_elements := fun k u => ⟨1, 1, k, u, positive_d, by rw [map_preserves_one_p_adic_valuation_galois_2, one_mul],
    fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [one_integral_extension_automorphism, Matrix.mul_one, Matrix.one_mul]⟩⟩
  have I := (h_main_conjunction e.good_p_adic_elements (.inl (.inr rfl))).2
  have s := (I _ (inverse_mul_self_eq_one_conjugate_transpose_eigenvalue a k)).2.2 η g
  obtain ⟨d₀, α₀, κ, k₀, hk₀, f₀, property_downward⟩ := (I _ (inverse_mul_self_eq_one_conjugate_transpose_eigenvalue _ k')).2.2 _ (I _ s).2.1
  rw [mul_assoc, right_inverse_in_units_set h3 (G2 s), mul_one] at f₀
  obtain ⟨g₁, m₁, e₁⟩ := property_downward c u.1 x y E o
  obtain ⟨g₂, m₂, e₂⟩ := main_result_group_scaling _ _ (mul_integral_extension_automorphism_3 (inv_integral_extension_automorphism hk₀) hk) (by rwa [map_preserves_multiplication_p_adic_valuation_galois_2, f₀, ← mul_assoc, inv_det_mul_det_eq_one hk₀, one_mul]) c u.1 x y E o
  obtain ⟨g₃, m₃, rfl⟩ := e.full_system_cond.property_downward 3 3 c u.1 c' v.1 _ _ _ _ _ _ o o'
  refine ⟨j.map e.w.V.subtype, (Iwasawa_decomposition ⊤ ℂ e.w.V (subring_membership_below_p e.toLoc (by omega)) _ ?_).1 fun i i' => (j i i').2, fun i i' l => ?_,
    matrix_congruence_left_cancellation o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [t, Matrix.mul_assoc])))⟩
  · rw [matrix_congruence_left_cancellation o (t.symm.trans (show _ = g₃ * (g₁ * g₂) * E by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← e₂, ← Matrix.mul_assoc g₁, ← e₁, Matrix.mul_assoc, ← mul_integral_extension_automorphism_4,
        ← mul_assoc, right_inv_2 hk₀, one_mul]))]
    exact mul_mem m₃ (mul_mem m₁ m₂)
  · have := e.hH.2.2 i
    have := e.hH.2.2 i'
    exact (congrArg e.w.V.subtype (fl i i' (Fin.lt_def.2 (by omega)))).trans (map_zero _)
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
