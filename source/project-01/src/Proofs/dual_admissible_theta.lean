import Proofs.dual_theta_function_lattice

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual

open ring_automorphism_lifting.K galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps Matrix matrix_quadratic_forms_2 dual_theta_function_lattice

theorem dual_admissible_theta_matrix_result : dual_matrix_condition := by
  intro _ g Ω c ε θ ex_mem_degree_sum
  refine ⟨ex_mem_degree_sum.sg, fun M q hM => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a : pair_of_rational_vectors (Fin g), Sum.elim a.1 a.2 = q :=
    ⟨(q ∘ Sum.inl, q ∘ Sum.inr), Sum.elim_comp_inl_inr q⟩
  obtain ⟨κ, -, hκ⟩ := theta_function_proportional_to_lattice_sum (M := M) ex_mem_degree_sum.sg (replace_form a)
  have val (b) : to_int_finsupp M Ω (replace_form ((M : ℚ)⁻¹ • a)) b = c * algebraMap dual_algebraic_closure_Q ℂ (theta_term_vanishing_ideal_cone_geometry M ε θ ((M : ℚ)⁻¹ • a) b) := by
    rw [← polarization_lattice_membership.evaluation_identity_theta_term, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, map_mul, ex_mem_degree_sum.ex, ex_mem_degree_sum.coefficient_true_branch, mul_left_comm]
  have sc : (M : ℝ) • replace_form ((M : ℚ)⁻¹ • a) = replace_form a := by
    have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [replace_form] <;> field_simp
  choose r hr using fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M => gauss_sum_formula b
  refine ⟨fun b => ε (r b) * theta_term_vanishing_ideal_cone_geometry M ε θ ((M : ℚ)⁻¹ • a) b, κ * c, funext fun b => ?_⟩
  have option_elim_selector : evaluation_2 M Ω (replace_form a) b = to_int_finsupp M Ω (replace_form ((M : ℚ)⁻¹ • a)) b := by
    rw [theta_shift_identity_matrix_quadratic_forms_2 ex_mem_degree_sum.sg, ← sc]
    rfl
  rw [← dual_action_eq_mulVec_add, hκ, option_elim_selector, val, hr, ← ex_mem_degree_sum.ex]
  simp only [Function.comp, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

end bounded_height_framework_2.gaussian_theta_transformations.Dual
