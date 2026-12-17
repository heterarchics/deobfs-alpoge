import Proofs.isometry_lattice_bounds
import Proofs.bounded_field_degree_2
import Proofs.sato_tate_lift
import Proofs.commutator_conjugation_properties
import Proofs.hensel_lift_transcendence
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
open Matrix filtration_structure_filtration_weight_decomposition K A MvPowerSeries
open matrix_degree_bounded (refined_local_solution_data)
section
variable {n l p : ℕ} {H : frobenius_lift_framework.graded_structure n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {G G' G'' k k' : sq_matrix n A}
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p} {P Q : triplet_structure e} {η : sq_matrix D.n (contraction_like_map p)} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l}
  {c c' : refined_local_solution_data e.w C e.s 3} {h h' b b' g : sq_matrix e.s.N e.K} {k k' : sq_matrix e.s.N ℂ} {G G' j : sq_matrix e.s.N e.W} {Y : sq_matrix e.s.N e.w.V}
variable (E : comprehensive_algebraic_structure e)
include E
omit E
variable (ty : hensel_lift_step2) (nat : hensel_lift_step1) (gl_int_to_matrix_R : matrix_factorization_step2) (fb : teichmuller_lift_step2) (property_N : algebraic_group_decomposition.integral_lattice_basis_property) (leaf_2 : loc_global_hypotheses) (red : equivalence_relation_and_approximation)
include ty nat gl_int_to_matrix_R fb property_N leaf_2 red
theorem strong_equivalence_integral_property : strong_equivalence_and_integral_property := fun D C g s => (hensel_lift_consequence_under_seven_hypotheses ty nat gl_int_to_matrix_R fb property_N leaf_2 red D C g s).compose_bounded_search_witness fun _ h => ⟨h.1, fun p _ e q l => by
  have E := h.2 p e q l
  have K := E.K ⊤
  refine ⟨fun P Q n => ?_, fun P h b m => ?_⟩
  · obtain ⟨c, x, x', k, Y, u, v, t⟩ := relation_decomposition_hensel_lift_isometry_admissibility n
    refine ⟨relation_construction (equiv_symmetric_idempotent_eigenvalue_bounds E.p_gt_three n.1) ((E.unit_inverse_product (integral_at_top u.1) t).2.symm ▸ v) u (t.symm E.v K (integral_at_top u.1)), fun S w => w.elim (E.trans n) (eq_substitution n),
      fun η i => ?_, fun g => relation_construction (theta_scaling_by_root_of_unity n.1 g).2 (by rw [mul_assoc]; exact equivariant_scaling u g) (equivariant_scaling v g) t, fun c x h c' x' h' a a' i f => ?_⟩
    · obtain ⟨c', z, k', w⟩ := (E.hk Q c _ _ v η i).1
      obtain ⟨z', Z, w', t'⟩ := E.map_submodule_by_linear n w
      exact relation_construction (E.basis_matrices P Q n.1 η (approximation_subgroup_in_zmod_pow_poly i)) w' w t'
    obtain ⟨z, Z, w, t'⟩ := E.local_transfer n a'
    obtain ⟨j, delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := (E.hk P c _ _ a 1 one_mem_units).2 _ _ _ ((from_membership P).symm ▸ w)
    have r : h⁻¹ * h' * (matrix_map_subtype e Z * j) = 1 := by
      rw [mul_assoc, ← mul_assoc h', ← h_main_implication, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 i)]
    have := cancel_2 delta_eq_difference (bounded_det_F (E.gamma_in_level3_implies_L_property (e.K.subtype.comp e.W.subtype) (membership_relaxation delta_x_expansion_sum)).1).isRegular
      (inv_eq_right_inv r ▸ product_inverse_in_S f (isUnit_det_of_right_inverse r))
    obtain ⟨rfl, rfl⟩ := t'.semitriviality_mod_p E.v K (integral_at_top w.1) fun i j o => Subtype.ext (this i j o)
    rw [map_one, mul_one] at w
    exact relation_eq_uniqueness E.p_gt_three w n.1 a'
  obtain ⟨c, G, x, m⟩ := E.complement_wrt_subalgebra_sup m
  have u := m.2.1
  have o := integral_at_top u.1
  have d := fun {g} (m : g ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring e.K)) => bounded_det_F (E.gamma_in_level3_implies_L_property e.W.subtype m).1
  refine ⟨relation_construction ?_ (by rwa [map_one, mul_one]) u (.identity_2 E.v K o _), (E.holds_for_small_eta m).elim fun j w => ⟨_, E.eqv_scaling.2 ⟨j, w.1, rfl⟩, w.2⟩,
    fun η i => ?_, fun g i => admissibility_condition_hensel_lift_isometry_admissibility.mk (G := G) (x := x) ⟨mul_mem i m.1, by rw [map_mul]; exact equivariant_scaling u g, m.2.2.1, ?_⟩,
    fun Q h' b' m' => ?_, fun Z z n => ?_⟩
  · obtain ⟨y, a, F, w, k, o⟩ := relation_backward_direction u
    exact equiv_transfer (eq_component_extraction w) (eq_component_extraction w) k (pair_relation_def.identity_2 (convergence_from o))
  · obtain ⟨c', z, k', w⟩ := (E.hk P c _ _ u η i).1
    obtain ⟨z, j, F, -, delta_x_expansion_sum, w⟩ := E.admissibility_local_extension m i w
    exact ⟨_, w.mk, _, E.eqv_scaling.2 ⟨j, delta_x_expansion_sum, rfl⟩, rfl⟩
  · rw [map_mul, ← mul_assoc, show g.map e.σ = sc_from_ack e g from rfl, nonsing_inv_mul_cancel_right _ _ (d ((E.gamma_in_level3_implies_L_property e.W.subtype i).2.2 _)),
      mul_assoc g, mul_assoc g, m.2.2.2, mul_smul_comm]
  · obtain ⟨c', G', x', m'⟩ := E.complement_wrt_subalgebra_sup m'
    refine ⟨fun n => ?_, fun r => ?_⟩
    · obtain ⟨z, j, delta_x_expansion_sum, F, Y, one_le_y_x, w, t, q⟩ := E.mapped_G_satisfies_condition m m' n.1
      obtain rfl : h = h' * matrix_to_complex e j * matrix_to_complex e Y := map_injective_matrix ((E.main_result_Q n u w.2.1 t).trans (map_mul (matrix_map_K_to_C e) _ (matrix_to_complex e Y)).symm)
      have s := epsilon_ratio_multiplicative w.2.2.2 q
      rw [mul_assoc b'] at s
      have i := E.gamma_in_level3_implies_L_property (.id _) (mul_mem delta_x_expansion_sum one_le_y_x)
      exact ⟨(E.lift_factorization_existence m.1 s).2.mul_right_cancel ((mul_assoc _ _ _).symm.trans (m.2.2.2.trans s.symm)), _, E.eqv_scaling.2 ⟨_, i.2.1, rfl⟩, by
        rw [mul_assoc h', ← map_mul, mul_assoc, ← map_mul, mul_nonsing_inv _ (bounded_det_F i.1), map_one, mul_one]⟩
    obtain ⟨z, j, delta_x_expansion_sum, F, Y, one_le_y_x, w, t, -⟩ := E.mapped_G_satisfies_condition m m' r
    have i := mul_mem w.1 ((E.gamma_in_level3_implies_L_property (.id _) one_le_y_x).2.2 e.W.subtype)
    have s : ∀ g, matrix_map_K_to_C e g * matrix_map_K_to_C e (h' * matrix_to_complex e j) * matrix_map_subtype e (Y.map e.ι) = matrix_map_K_to_C e (g * (h' * matrix_to_complex e j * matrix_to_complex e Y)) := fun g => by
      rw [map_mul _ g, map_mul _ _ (matrix_to_complex e Y), mul_assoc]; rfl
    exact ⟨_, ⟨mul_mem m.1 (E.gamma_in_level3_implies_L_property e.W.subtype i).2.1, relation_construction (theta_scaling_by_root_of_unity r _).1 (by
      rwa [s, nonsing_inv_mul_cancel_right _ _ (d i)]) (equivariant_scaling w.2.1 _) t⟩, fun g n => by
        rw [map_injective_matrix ((E.main_result_Q n.2 u (equivariant_scaling w.2.1 g) t).trans (s g)), mul_nonsing_inv_cancel_right _ _ (d i)]⟩
  obtain ⟨x', Y, -, -, -, -, -, t, f⟩ := T.gl_int_to_matrix_R E.v K o (e.ι.comp x) z n
  obtain ⟨Q, r, v⟩ := relation_closeness_transfer E.p_gt_three u (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 t.lower_tail_sup) (matrix_map_K_to_C e h * matrix_map_subtype e Y⁻¹)
  refine ⟨Q, c, x', _, relation_construction r ((E.unit_inverse_product o t).1.symm ▸ u) v t, v, ?_⟩
  rwa [show e.C h = matrix_map_K_to_C e h * matrix_map_subtype e Y⁻¹ * matrix_map_subtype e Y from (E.unit_inverse_product o t).1.symm, mul_assoc _ (matrix_map_subtype e Y), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 (((E.gamma_in_level3_implies_L_property e.W.subtype m.1).1.1.1.map (matrix_map_K_to_C e)).mul ((action_inverse_id (t.gamma_in_level3_implies_L_property E.v K o).1).1.1.map (matrix_map_subtype e))))]⟩
theorem delta_existence_from_teichmuller_lift (p_adic_lift_to_power_series_holds : teichmuller_realization_step2_p_adic_valuation_galois_2) (combined_p_adic_implicit_function_existence : power_series_lift_step4) : delta_existence_property_p_adic_valuation_galois_2 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := hensel_lift_consequence_under_seven_hypotheses ty nat gl_int_to_matrix_R fb property_N leaf_2 red D C g s
  obtain ⟨c2, -, h2⟩ := p_adic_lift_to_power_series_holds _ _ g.H g.hH.1
  obtain ⟨abs_le_one_cases, -, h3⟩ := combined_p_adic_implicit_function_existence _ _ g.H g.hH.1
  refine ⟨c1 + c2 + abs_le_one_cases, by omega, ?_⟩
  rintro p _ e rfl l Λ P h b _ m ⟨k, kappa_injective, rfl⟩ i ⟨j, ring_int_embedding, q⟩
  have E := h1 p e rfl (by omega)
  obtain ⟨c, G, x, m1, u, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := E.complement_wrt_subalgebra_sup m
  obtain ⟨k, matrix_right_inverse, rfl⟩ := E.eqv_scaling.1 kappa_injective
  obtain ⟨j, delta_x_expansion_sum, rfl⟩ := E.eqv_scaling.1 ring_int_embedding
  have w := leaf_2.2 p e.toLoc
  have ack_monotone_add := (E.gamma_in_level3_implies_L_property (.id _) matrix_right_inverse).1
  have transition_matrix_e7_padic_matrix_and_dense_action := (E.gamma_in_level3_implies_L_property (.id _) delta_x_expansion_sum).1
  obtain ⟨n, a, o, nat_poly_bound_growth_bound_predicates, approx_of_leq_R, g_at_base⟩ := h2 Λ p _ hasDerivAt_product_scaled (by omega) (power_bounds e.toapprox_condition_A) _ e.sigma_on_W _ w.2.1 w.2.2.2.1 w.2.2.2.2.1 ⟨_, action_inverse_id transition_matrix_e7_padic_matrix_and_dense_action, rfl⟩
  have cm : commutes_with_all_tovs e.sigma_on_W (a.G.map constantCoeff) G k := Matrix.map_injective (f := e.W.subtype) Subtype.val_injective
    ((E.lift_factorization_existence m1 galois_division_valuation).1.mul_left_cancel (show _ * matrix_to_complex e _ = _ * matrix_to_complex e _ by
      rw [g_at_base, map_mul, ← mul_assoc, galois_division_valuation, map_mul, show matrix_to_complex e (k.map e.sigma_on_W) = sc_from_ack e (matrix_to_complex e k) from rfl, ← mul_assoc, mul_assoc b, ← map_mul,
        ← mul_nonsing_inv_cancel_left _ b (bounded_det_F (E.gamma_in_level3_implies_L_property e.W.subtype i).1), mul_assoc (h * matrix_to_complex e k),
        show (h * matrix_to_complex e k)⁻¹ * b * sc_from_ack e (h * matrix_to_complex e k) = _ from q, map_mul, show matrix_to_complex e (weight_condition_commute_frobenius p e.H e.μ e.W) = _ from map_weight_support_and_adic_conditions_4 _,
        mul_assoc (h * matrix_to_complex e k), mul_assoc (matrix_to_complex e j), ← mul_assoc (e.H.nat_poly_bound_growth_bound_predicates _ _), (adjoint_mul_scalar (power_bounds e.toapprox_condition_A) e.hϖ).1, smul_one_mul, mul_smul_comm,
        ← map_mul, mul_nonsing_inv _ (bounded_det_F transition_matrix_e7_padic_matrix_and_dense_action), map_one, mul_smul_one, smul_mul_assoc]))
  obtain ⟨⟨F, κ⟩, ⟨f1, f2, ⟨G₁, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩, Y, y, bracket_c_a_zero⟩, -⟩ := h3 ⊤ p _ hasDerivAt_product_scaled (by omega) (power_bounds e.toapprox_condition_A) _ _ _ (integral_at_top u.1) _ n e.sigma_on_W a.φ x G a.G k⁻¹ nat_poly_bound_growth_bound_predicates
    (E.max_bound_bounded_arithmetic_instances_3_2 ▸ inferInstance) ad_J_is_idempotent_cubed (o.wn.imp fun _ t => ⟨constraint_relaxation t.1, t.2⟩) (action_inverse_id ack_monotone_add) (isometry_inverse cm (bounded_det_F ack_monotone_add))
  obtain ⟨Q, r, v⟩ := relation_closeness_transfer E.p_gt_three u (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 (E.t y).lower_tail_sup) (matrix_map_K_to_C e (h * matrix_to_complex e k) * matrix_map_K_to_C e (matrix_to_complex e (κ.map constantCoeff)))
  exact ⟨⟨n, a, ⟨o, fun i => ⟨(approx_of_leq_R i).1, nat_poly_bound_growth_bound_predicates.2.2.1 i⟩, nat_poly_bound_growth_bound_predicates.2.2.2⟩, c, F, κ, ⟨f1.1, f2, _, G₁, p_lifts_to_ring u.1, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩, _, i, Q, relation_construction r (by
    rwa [show matrix_map_subtype e (Y.map e.ι) = matrix_map_K_to_C e (matrix_to_complex e Y) from rfl, mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      show κ.map constantCoeff * Y = k⁻¹ from bracket_c_a_zero, mul_assoc, ← map_mul, mul_nonsing_inv _ (bounded_det_F ack_monotone_add), map_one, mul_one]) v (E.t y), v⟩, rfl⟩
theorem derivation_extension_implies_main_property (modified_derivative_sequence : derivation_extension_step3) : property_p13_main := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := hensel_lift_consequence_under_seven_hypotheses ty nat gl_int_to_matrix_R fb property_N leaf_2 red D C g s
  obtain ⟨c2, -, h2⟩ := modified_derivative_sequence _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ Q ⟨n, a, ⟨o, approx_of_leq_R, pc⟩, c, F, κ, ⟨f1, f2, φ, G, f, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩, h, i, P, fiber_norm_scaling, u⟩ Z ρ z int_to_real_matrix_map r1 r2
  have E := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := leaf_2.2 p e.toLoc
  have ack_monotone_add : weight_condition_and_lattice_diff e.H ⊤ κ := ⟨f1, fun _ _ _ => trivial⟩
  obtain ⟨ev, Y, π, I, st, perm_cond_apply, product_height, t, fl⟩ := T.gl_int_to_matrix_R E.v K o (e.ι.comp constantCoeff) z fun i =>
    (pow_le_pow_left₀ (e.v.ν.nonneg _) (int_to_real_matrix_map i) _).trans_lt r2
  obtain ⟨Y', t', q⟩ := t.teichmuller_downward E.v (E.K ⊤) (integral_at_top u.1) (η := F) (Γ := κ⁻¹) fun A _ => K.nat _ _ a o A _ _ _ ⊤ F _ (integral_at_top u.1) fun i =>
    h2 Λ p _ hasDerivAt_product_scaled (by omega) (power_bounds e.toapprox_condition_A) _ _ a o _ _ _ _ ⊤ n e.sigma_on_W a.φ (.id _) F a.G G _ (lift_trivial_congruence e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (approx_of_leq_R i).2, pc⟩ ⟨1, K.one_2 o (teichmuller_lift_p_odd_prime hasDerivAt_product_scaled E.p_gt_three o.pad.1) a.φ, (one_mul _).symm⟩ l_fixes_vector_c
      (isometry_inverse bracket_mul_vec_commute_phi (bounded_det_F ack_monotone_add)) _ (col_dot_symm o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 _ (a.d i))
  obtain ⟨U, r, v⟩ := relation_closeness_transfer E.p_gt_three u (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 t'.lower_tail_sup) (matrix_map_K_to_C e h * matrix_map_subtype e Y⁻¹ * matrix_map_subtype e (κ.map ev))
  have n' : approx_pair_polynomial_approximation_bounds_2 Q U := E.trans fiber_norm_scaling (relation_construction r (by
    rw [inv_map_ring_hom (bounded_det_F ack_monotone_add), inv_map_ring_hom (bounded_det_F ack_monotone_add)] at q
    rwa [mul_assoc, ← map_mul, ← nonsing_inv_mul_cancel_right _ Y' (bounded_det_F (map_weight_support_and_adic_conditions_3 ack_monotone_add (e.ι.comp constantCoeff))), q, ← mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 ack_monotone_add ev)), map_mul, ← mul_assoc, (E.unit_inverse_product o t).1]) v t')
  obtain ⟨y, b, F', s, bound_composed, -⟩ := relation_backward_direction v
  obtain ⟨_, main_prop_holds_for_std_structure, monic_polynomial_eval⟩ := E.G
  have ay := t.gamma_in_level3_implies_L_property E.v K o
  have gi := mul_mem ((E.gamma_in_level3_implies_L_property e.W.subtype i).2.2 e.K.subtype) ((E.gamma_in_level3_implies_L_property e.ι (E.gamma_in_level3_implies_L_property e.ι (main_prop_holds_for_std_structure.Z_satisfies_relation (map_natCast e.ι _ ▸ monic_polynomial_eval.map e.ι) ay.1
    ay.2)).2.1).2.2 e.w.V.subtype)
  have mem_span_singleton_iff_dvd : cell_lifting_data I _ ev := fun f => (Ideal.span_singleton_le_iff_mem I).2 st.2.1.2.2.2.2.1 (product_height f)
  refine ⟨_, ev, _, bound_composed, eq_substitution n' s, ⟨(eq_substitution n' s).1, fun x => ?_, fun j => ?_, not_le.1 fun u =>
    (r2.trans (poly_q_is (e := e.toLoc))).not_ge (one_le_pow₀ u), gi, unique_representation_of_bounded_integer_structure v s⟩, ?_⟩
  · simpa using DFunLike.congr_fun ((o.etale_and_subring _ I st.2.1.2.2.1 st.2.1.2.2.2.1 (e.ι.comp constantCoeff) _ fun j => reflexivity_of_relation _ _).unique
      (y₁ := (ev.comp MvPowerSeries.C).comp constantCoeff) ⟨fun f => by simpa using mem_span_singleton_iff_dvd (.C (constantCoeff f)), fun j => by
        simp [(approx_of_leq_R j).1]⟩ ⟨reflexivity_of_relation _, fun _ => rfl⟩) (.C x)
  · refine (divisibility_iff_padic_norm_bound.1 (by simpa using Ideal.mem_span_singleton.1 (product_height (X j)))).trans (perm_cond_apply.elim (fun u => ?_) fun ⟨i, u⟩ => u ▸ int_to_real_matrix_map i)
    rw [u, units_map_uniformizer]
    exact r1
  rwa [show e.C h = matrix_map_K_to_C e h * matrix_map_subtype e Y⁻¹ * matrix_map_subtype e Y from (E.unit_inverse_product o t).1.symm, mul_assoc _ (matrix_map_subtype e Y),
    nonsing_inv_mul_cancel_left _ _ (bounded_det_F (E.gamma_in_level3_implies_L_property (e.K.subtype.comp e.W.subtype) gi).1)]
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
