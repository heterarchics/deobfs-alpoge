module
public import Proofs.integral_element_approximation
public import Proofs.mixed_embedding_span

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

theorem two_d_times_d_plus_one_le_error_bound (d : ℕ) : kappa32_eq_reference d ≤ roth_subspace_kappa3_eq d := by
  unfold kappa32_eq_reference roth_subspace_kappa3_eq
  nlinarith

theorem uniform_approximation_bound_by_degree_height_and_lattice_definitions : approximation_by_integral_element_height_and_lattice_definitions_2 := by
  intro d F _ _ hd x
  obtain ⟨a, ha, h_approx_bound_7⟩ := approximation_degree_bound_2d_d_plus_1 d F hd
    (fun w => w.embedding x) (fun w hw => by
      rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_im])
  refine ⟨⟨a, ha⟩, fun w => ?_⟩
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have nonvanishing_log_representation : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have := Real.log_nonneg hD
    linarith
  have hC : (kappa32_eq_reference d : ℝ) ≤ roth_subspace_kappa3_eq d := by exact_mod_cast two_d_times_d_plus_one_le_error_bound d
  calc w (x - ((⟨a, ha⟩ : 𝓞 F) : F))
      = ‖w.embedding x - w.embedding a‖ := by
        rw [← InfinitePlace.norm_embedding_eq, map_sub]
    _ ≤ Real.exp (kappa32_eq_reference d * (1 + Real.log |(discr F : ℝ)|)) := h_approx_bound_7 w
    _ ≤ Real.exp (exponential_error_bound_height_and_lattice_definitions F d) := by
        rw [Real.exp_le_exp, exponential_error_bound_height_and_lattice_definitions]
        exact mul_le_mul_of_nonneg_right hC nonvanishing_log_representation

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
