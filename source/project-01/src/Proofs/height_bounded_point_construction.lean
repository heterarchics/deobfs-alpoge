import Proofs.height_bound_galois_lift
import Proofs.house_bound_scaling_estimates
set_option autoImplicit false

open ring_automorphism_lifting.K matrix_quadratic_forms_2 matrix_quadratic_forms_2.field_jacobian_criterion_main in
theorem theta_abelian_variety_heights.P.height_bounded_point_from_polynomial_construction (growack_function_properties_holds : theta_abelian_variety_heights.growack_function_properties) (tr : matrix_quadratic_forms_2.height_bounded_proportional_point) (add : matrix_quadratic_forms_2.field_jacobian_criterion_main.period_matrix_algebraicity_bound) (clear : matrix_quadratic_forms_2.field_jacobian_criterion_main.generic_point_condition_nash_blowing_up_tower)
    (least : matrix_quadratic_forms_2.field_jacobian_criterion_main.polynomial_construction_with_height_bound) (monic : matrix_quadratic_forms_2.field_jacobian_criterion_main.leading_coefficient_divisibility) : theta_abelian_variety_heights.bounded_log_height_existence := by
  intro _ G M L _ z hi M0 hM f fr
  have h0 := Height.logHeight_nonneg z.y
  obtain ⟨x, complex_projection_composed_with_inclusion, hx⟩ := tr G 4 M L z M0 (Dvd.dvd.trans (dvd_mul_right _ _) hM) 0
  have t0 : main_result_degree_four M (0 : (Fin G → ℤ) × (Fin G → ℤ)) = 0 := by
    unfold main_result_degree_four
    rw [show lattice_span (0 : (Fin G → ℤ) × (Fin G → ℤ)) = 0 from Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero), smul_zero]
  rw [t0, hi] at complex_projection_composed_with_inclusion
  obtain ⟨d, d0, hd⟩ := theta_abelian_variety_heights.P.factorial_house_bound_scaling.house_bound_upgrade x hx (clear L _ x).1
  obtain ⟨m, m0, hm, half_rank⟩ := (clear L _ fun b => d * x b).2 _ (mul_nonneg zero_le_two h0) hd
  obtain ⟨S, T, algebra_map_to_quotient, t_injective, hA⟩ := add G z.Ω (fun b => ((d * x b : L) : theta_abelian_variety_heights.Q)) m z.symm_implies (theta_abelian_variety_heights.P.factorial_house_bound_scaling.rep _ d0 complex_projection_composed_with_inclusion)
    fun b => ⟨(hd b).1.map (algebraMap L theta_abelian_variety_heights.Q).toIntAlgHom, fun e => half_rank b fun e' => e (congrArg Subtype.val e')⟩
  choose v transition_matrix_entry ratio_le_sum_cross ev using fun i => least G M L z hi M0 hM f i fr
  choose c c0 hc using fun i => theta_abelian_variety_heights.P.factorial_house_bound_scaling.house_bound_upgrade (v i) (ratio_le_sum_cross i) (clear L _ (v i)).1
  have e : ∀ i, constraint_vector (fun w => c i * v i w) = Polynomial.C (MvPolynomial.C (c i : theta_abelian_variety_heights.Q)) * constraint_vector (v i) := fun i =>
    theta_abelian_variety_heights.P.factorial_house_bound_scaling.rel (algebraMap L theta_abelian_variety_heights.Q) (c i) (v i) _
  have s := fun i => theta_abelian_variety_heights.P.factorial_house_bound_scaling.adjoin_separable (d := MvPolynomial.C (c i : theta_abelian_variety_heights.Q)) (MvPolynomial.C_ne_zero.2 fun q => c0 i (Subtype.ext q)) (transition_matrix_entry i)
  obtain ⟨u, n, n0, hn, hE⟩ := monic L _ G _ _ _ (fun i w => c i * v i w) le_rfl (by positivity) fun i => ⟨(e i).symm ▸ s i, hc i⟩
  have cd : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin G) 4) = 4 ^ G * 4 ^ G := by simp
  have hT := (theta_abelian_variety_heights.P.factorial_house_bound_scaling.padic_alg_cl_nat_cast (G := G) le_rfl).trans (growack_function_properties_holds.2.2.1 0 G (G + 16) (le_trans (Nat.add_le_add_left (by norm_num) G) (growack_function_properties_holds.2.1 0 G)))
  rw [← cd, zero_add] at hT
  generalize theta_abelian_variety_heights.iterated_power_tower_bounded_height_finiteness 1 G = τ at hT ⊢
  refine ⟨4 ^ G * m ^ 2 * n, mul_ne_zero (mul_ne_zero (pow_ne_zero _ four_ne_zero) (pow_ne_zero _ m0)) n0, theta_abelian_variety_heights.P.factorial_house_bound_scaling.linear_fraction_bounds Module.finrank_pos h0 m0 n0 hT hm hn,
    ⟨S, fun t a => n * T t a, algebra_map_to_quotient, fun t a => (isIntegral_natCast n).mul (t_injective t a), fun b b' => (hA b b').imp fun y hy => ⟨hy.1, fun t => theta_abelian_variety_heights.P.factorial_house_bound_scaling.ad_equiv_t_scalar_action n (hy.2 t)⟩⟩,
    u, _, _, fun i => ⟨⟨(hE i).monic, (hE i).degree, (hE i).rational_linear_map_integrality, theta_abelian_variety_heights.P.factorial_house_bound_scaling.adjugate_times_eval _ (hE i).leading, ?_⟩, fun b hb => ?_⟩⟩
  · obtain ⟨a, b, r, h1, h2, h3⟩ := (hE i).simple
    exact ⟨a, b, r, h1, h2, theta_abelian_variety_heights.P.factorial_house_bound_scaling.adjugate_times_eval _ h3⟩
  · have := theta_abelian_variety_heights.P.factorial_house_bound_scaling.exists_root_extending_independent_tuple (s i).1 _ (ev i b hb)
    rw [← e i] at this
    exact this
