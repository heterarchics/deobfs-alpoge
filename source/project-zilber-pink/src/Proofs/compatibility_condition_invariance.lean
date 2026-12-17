import Proofs.monotone_in_bound
import Proofs.matrix_inequality_persistence
import Proofs.orbit_lie_algebra
import Proofs.scalar_mul_congruence

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.jacobian_nonvanishing_height_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Filter Topology
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds p_adic_condition)
variable {D : data_bundle_almost_complex_lattice_automorphic} {P γ : gl_int D.n} {c c' : ℝ} {y : vec_2 D.n ℝ} {n a b k : ℕ} {F : ℕ → ℕ}

theorem commutes_with_action_lattice_configuration_box_element (a : preserves_structure D.L D.y₀ γ) (h : D.approximable_by_witness P c y) : D.approximable_by_witness (γ * P) c (multiplicative_action_instance γ y) := ⟨bounded_lattice_approximation.action_preserves_parabolic a h.1, h.2.imp fun χ w => by
  have i := (gl_int_to_matrix_R_inv (R := ℝ) γ).1
  have k := (R.ad_intertwining_map a.1).transpose_relation i
  have t := (R.ad_intertwining_map a.1).left_mult_conjugation (y := y) i
  convert w using 1
  change (gl_int_to_matrix_R ℝ (γ * P))ᵀ * -(transpose_relation D.L ℝ * left_mult_conjugation D.L (int_matrix_to_real_matrix_quadratic_form_bounds _ *ᵥ y)) * gl_int_to_matrix_R ℝ (γ * P) = (gl_int_to_matrix_R ℝ _)ᵀ * -(transpose_relation D.L ℝ * left_mult_conjugation D.L y) * gl_int_to_matrix_R ℝ _
  rw [t, gl_int_to_matrix_R_mul]
  nth_rewrite 2 [← k]
  simp only [transpose_mul, mul_neg, neg_mul, mul_assoc, int_matrix_to_real_matrix_quadratic_form_bounds]
  rw [← mul_assoc (gl_int_to_matrix_R ℝ _⁻¹), (gl_int_to_matrix_R_inv _).2, one_mul]⟩
theorem eight_times_le_E1 (h : D.approximable_by_witness P c y) (l : c' ≤ c) : D.approximable_by_witness P c' y := ⟨h.1, h.2.imp fun _ w => ⟨w.1, w.2.1, fun i j =>
  (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (w.2.2.1 i j), fun m => (mul_le_mul_of_nonneg_right l
    (Finset.sum_nonneg fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))).trans (w.2.2.2 m)⟩⟩
theorem locally_eventually (h : D.approximable_by_witness P c y) (c0 : 0 < c') (l : 2 * c' ≤ c) : ∀ᶠ y' in 𝓝[D.X] y, D.approximable_by_witness P c' y' := by
  obtain ⟨χ, -, p, a, b⟩ := h.2
  have action_preserves_C : Continuous (ad D.L ℝ) := (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ).continuous_of_finiteDimensional
  have t : Continuous fun y => (gl_int_to_matrix_R ℝ P)ᵀ * D.real_quadratic_operator y * gl_int_to_matrix_R ℝ P := (continuous_const.matrix_mul (continuous_const.matrix_mul
    (continuous_const.add ((action_preserves_C.pow 2).const_smul (2 : ℝ)))).neg).matrix_mul continuous_const
  filter_upwards [self_mem_nhdsWithin,
    Z_satisfies_relation (fun i j => ((t.matrix_elem i j).tendsto y).mono_left nhdsWithin_le_nhds) c0 l p a b] with x m u
  have s : (D.real_quadratic_operator x).IsSymm := (bounded_lattice_approximation.posDef_bounded_lattice_approximation m).1
  exact ⟨m, χ, by rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, s.eq, Matrix.mul_assoc], p, u⟩
theorem inv_N_mem_subring_gen {P : gl_int n} (h : pure_shimura_bounds_composite_structure a P) : pure_shimura_bounds_composite_structure a P⁻¹ := fun i j => (h i j).symm
theorem approx_mul_approximation_data_main {P Q : gl_int n} (h : pure_shimura_bounds_composite_structure a P) (h' : pure_shimura_bounds_composite_structure b Q) (l : n * (a * b) ≤ k) : pure_shimura_bounds_composite_structure k (P * Q) := fun i j =>
  ⟨matrix_eq_entrywise (by rwa [Fintype.card_fin]) (fun i j => (h i j).1) (fun i j => (h' i j).1) i j,
    matrix_eq_entrywise (by rwa [Fintype.card_fin, mul_comm b]) (fun i j => (h' i j).2) (fun i j => (h i j).2) i j⟩
theorem one_compatibility_condition_invariance (h : 1 ≤ a) : pure_shimura_bounds_composite_structure a (1 : gl_int n) := fun i j => by
  rw [inv_one, and_self, Units.val_one, one_apply]
  split_ifs <;> simp [h]

theorem truncated_composition_in_kernel (g : fast_growing_structure F) (implies_delta_to_real_matrix_properties : determinant_action_invariance F) (monomial_inverse_map : finite_rel_sublattice F) : self_referential_property (iterate_99 F) := fun D R s => by
  obtain ⟨e1, e2, -⟩ := uniform_property_wrapper.at implies_delta_to_real_matrix_properties g s 0 1
  obtain ⟨-, -, g_inverse_lipschitz, eventually_property_c_at_top⟩ := uniform_property_wrapper.at implies_delta_to_real_matrix_properties g s 2 3
  have germ_valuation_axioms := (iterate_preserves_domain g s 1).1
  have l : 2 * F^[1] R ≤ F^[2] R := (gl_scaling_invariance.filter_mul_step germ_valuation_axioms (j := 0) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements germ_valuation_axioms (by decide)) le_rfl).trans (A_9i_le_iterated_F g R)
  have p_adic_prime_nonzero : R ≤ F^[2] R := J.iterated_ack5_le_ack6 g (a := 0) (by decide) R
  have choice_q_H_pi_bound : F^[2] R ≤ iterate_99 F R := iterate_bound_by_threshold g le_rfl
  have choice_cp_log_q_bound : A 4 (F^[3] R) ≤ iterate_99 F R := (A_9i_le_iterated_F (k := 4) g R).trans (iterate_bound_by_threshold g le_rfl)
  obtain ⟨B, ⟨nb, -⟩, -⟩ := iterate_preserves_domain g s 3
  have monomial_inverse_map := monomial_inverse_map D R _ s (J.operator_increases_value g R)
  generalize F^[1] R = r at e1 e2 germ_valuation_axioms l
  generalize F^[2] R = r' at g_inverse_lipschitz eventually_property_c_at_top l p_adic_prime_nonzero choice_q_H_pi_bound
  generalize F^[3] R = b at g_inverse_lipschitz eventually_property_c_at_top choice_cp_log_q_bound B nb
  generalize iterate_99 F R = x at choice_q_H_pi_bound choice_cp_log_q_bound monomial_inverse_map ⊢
  have height_zero_real : (0 : ℝ) < r := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) germ_valuation_axioms)
  have r1 : (2 : ℝ) * r ≤ r' := by exact_mod_cast l
  have r2 : (0 : ℝ) < r' := by linarith
  have index_three : 0 < b := lt_of_lt_of_le (by decide) B
  have q_bracket_bound := gl_scaling_invariance.filter_mul_step B (j := 0) le_rfl le_rfl
  have pm_identity := gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B q_bracket_bound (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)
  have ev_negation_identity : D.n * ((b * b) ^ (b + 1) * (b * b) ^ b) ≤ x :=
    (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer nb) (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B q_bracket_bound (gl_scaling_invariance.ad B (j := 0) le_rfl index_three)) pm_identity)).trans choice_cp_log_q_bound
  have four_arg_typed_product : (b * b) ^ b ≤ x := (gl_scaling_invariance.up pm_identity).trans choice_cp_log_q_bound
  have property_N : ∀ {M γ}, γ ∈ D.tag_of M → preserves_structure D.L D.y₀ γ := fun h => (((field_property_instance D _).1 _).1 h).1
  have h_finrank_sum_eq := fun y m => (e1 y m).imp fun P u => locally_eventually (c' := 1 / r') u (by positivity) (by
    rw [mul_one_div, div_le_div_iff₀ r2 height_zero_real]; linarith)
  have finrank_dual_sum := eight_times_le_E1 e2 (one_div_le_one_div_of_le height_zero_real (by linarith : (r : ℝ) ≤ r'))
  have key := fun M m0 m => (eventually_property_c_at_top M m0 m).elim fun f u => iterate_mem_iff_path (Γ := D.tag_of M) isPreconnected_connectedComponentIn (fun _ _ h => h.1)
    h_finrank_sum_eq finrank_dual_sum (fun γ h y => ⟨_, fun _ => commutes_with_action_lattice_configuration_box_element (property_N h)⟩) f u (Z := fun k => pure_shimura_bounds_composite_structure ((b * b) ^ k))
    (fun _ => one_compatibility_condition_invariance (Nat.pow_pos (Nat.mul_pos index_three index_three))) fun k Q P P' y w u v => approx_mul_approximation_data_main w (g_inverse_lipschitz P P' y u v)
      ((Nat.mul_le_mul_right _ nb).trans_eq (by ring))
  refine ⟨fun y m => ?_, monomial_inverse_map, fun M m0 m => ⟨(key M m0 (m.trans p_adic_prime_nonzero)).2.trans (Subgroup.closure_mono
    fun γ ⟨h, Q, Q', u, v, w⟩ => ⟨h, w ▸ approx_mul_approximation_data_main u (inv_N_mem_subring_gen v) ev_negation_identity⟩), fun γ h => ?_⟩⟩
  · obtain ⟨P, u⟩ := h_finrank_sum_eq y m
    obtain ⟨γ, h, w⟩ := (key 3 three_pos ((le_trans (by decide) s.1).trans p_adic_prime_nonzero)).1 P y (u.self_of_nhdsWithin m)
    exact ⟨_, inv_mem h, _, integer_poly_predicate_monotone w four_arg_typed_product, eight_times_le_E1 (commutes_with_action_lattice_configuration_box_element (property_N (inv_mem h)) (u.self_of_nhdsWithin m))
      (one_div_le_one_div_of_le r2 (Nat.cast_le.2 choice_q_H_pi_bound))⟩
  · obtain ⟨δ, d, w⟩ := (key M m0 (m.trans p_adic_prime_nonzero)).1 _ _ (commutes_with_action_lattice_configuration_box_element (property_N (inv_mem h)) finrank_dual_sum)
    exact ⟨_, integer_poly_predicate_monotone (inv_N_mem_subring_gen w) four_arg_typed_product, inv_mem (mul_mem (inv_mem (Subgroup.subset_closure ⟨property_N d, fun _ _ => one_dvd _⟩))
      (mul_mem (inv_mem h) (one_mem _))), by simpa using d⟩

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.jacobian_nonvanishing_height_bounds
