import Proofs.dual_theta_function_lattice

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual

open ring_automorphism_lifting.K galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T vanishing_ideal_cone_geometry sigma_decomposition_and_lattice lattice_reindexing_linear_maps Matrix matrix_quadratic_forms dual_theta_function_lattice

theorem dual_admissible_theta_matrix_result : dual_matrix_condition := by
  intro _ g Ω c ε θ half_dim_intersection
  refine ⟨half_dim_intersection.sg, fun M q hM => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a : pair_of_rational_vectors (Fin g), Sum.elim a.1 a.2 = q :=
    ⟨(q ∘ Sum.inl, q ∘ Sum.inr), Sum.elim_comp_inl_inr q⟩
  obtain ⟨κ, -, hκ⟩ := theta_function_proportional_to_lattice_sum (M := M) half_dim_intersection.sg (replace_form a)
  have val (b) : one_point_coords M Ω (replace_form ((M : ℚ)⁻¹ • a)) b = c * algebraMap dual_algebraic_closure_Q ℂ (theta_term_vanishing_ideal_cone_geometry M ε θ ((M : ℚ)⁻¹ • a) b) := by
    rw [← polarization_lattice_membership.evaluation_identity_theta_term, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, map_mul, half_dim_intersection.ex, half_dim_intersection.sc_nnreal, mul_left_comm]
  have sc : (M : ℝ) • replace_form ((M : ℚ)⁻¹ • a) = replace_form a := by
    have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [replace_form] <;> field_simp
  choose r hr using fun b : connected_decomposition_group_action (Fin g) M => bilinear_form_as_root_power b
  refine ⟨fun b => ε (r b) * theta_term_vanishing_ideal_cone_geometry M ε θ ((M : ℚ)⁻¹ • a) b, κ * c, funext fun b => ?_⟩
  have option_elim_selector : lift_to_away_den M Ω (replace_form a) b = one_point_coords M Ω (replace_form ((M : ℚ)⁻¹ • a)) b := by
    rw [theta_shift_identity_matrix_quadratic_forms_2 half_dim_intersection.sg, ← sc]
    rfl
  rw [← dual_action_eq_mulVec_add, hκ, option_elim_selector, val, hr, ← half_dim_intersection.ex]
  simp only [Function.comp, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

end bounded_height_framework.gaussian_theta_transformations.Dual
