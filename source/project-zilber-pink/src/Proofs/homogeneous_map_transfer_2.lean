import Proofs.homogeneous_poly_substitution
import Proofs.analytic_local_section

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework.matrix_product_vector
open almost_complex_lattice_automorphic MvPolynomial Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
theorem theorem_homogeneous_map_transfer_and_scaling (monomial_to_poly : group_action_analytic_solution.m_property) (p_lifts_to_ring : almost_complex_lattice_automorphic.Z.strong_lift_property) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) : chart_analyticity_property := fun D M κ _ θ 𝒯 M0 block_matrix_type b c => by
  have q := c.bij.1
  refine ⟨fun v m => (q v m).2 ▸ irreducible_triple_structure.polynomial_function_degree_bounds.analytic monomial_to_poly c b (q v m).1, fun v m q₀ r => ?_, fun v m v' m' r => ?_⟩
  · obtain ⟨S, Ψ, e, k⟩ := irreducible_triple_structure.polynomial_function_degree_bounds.action_preserves_membership monomial_to_poly p_lifts_to_ring c M0 block_matrix_type b (q v m).1
    obtain ⟨a1, a2, a3, -, a_le_t_minus_invR_times_J_with_Q⟩ := k q₀ r
    rw [(q v m).2] at e
    refine ⟨Ψ, a2, ?_, ((continuousAt_fst (p := (v, q₀))).eventually e).mono fun z h ⟨s, s0, u⟩ => u ▸ (h s s0).2⟩
    filter_upwards [a_le_t_minus_invR_times_J_with_Q, a1.continuousAt.eventually_ne a3] with p h n ⟨y, one_le_y_x, s, _, u⟩
    exact ⟨_, n, h fun j P i o => by rw [u, has_transition i, o _ (q y one_le_y_x).1, mul_zero]⟩
  obtain ⟨γ, g, e⟩ := (b.sep _ (q v m).1 _ (q v' m').1).1 r
  have a := ((lv D M).1 γ).1 g
  refine ⟨_, c.jet_implies γ a.1, by rw [← e]; exact (q v' m').2, fun w u => ?_⟩
  have n : multiplicative_action_instance γ (c.pt w) ∈ D.X := a.1.2.subset ⟨_, (q w u).1, rfl⟩
  exact ⟨(c.bij.2 _ n).1, (b.sep _ (q w u).1 _ (q _ (c.bij.2 _ n).1).1).2 ⟨γ, g, (c.bij.2 _ n).2.1⟩⟩

end fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework.matrix_product_vector
