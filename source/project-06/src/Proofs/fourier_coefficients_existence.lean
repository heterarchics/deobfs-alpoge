module
public import Proofs.determinant_parity_finsupp
public import Proofs.special_linear_group
public import Proofs.modular_construction_holds

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace modular_forms_core.weighted_finsupp_sum_def
noncomputable section

theorem existence_of_fourier_coefficients_result : modular_forms_core.reduction_step_mod_p := fun p _ i y hp hy _ => by
  by_cases hi : i ≤ 4
  swap
  · exact ⟨1, p ^ 2, 0, 0, one_pos, le_rfl, fun U hU => by rcases hU.2 with h | h <;> omega⟩
  obtain ⟨a, ha0, ha⟩ := exists_integer_sequence_property
  obtain ⟨-, hW, hE, hG, hR, hS, -⟩ := seven_theta_modular_properties_conjunction
  obtain ⟨h_gen_membership, hO, -, left_kernel_of_one_minus_eps, -⟩ := j_invariant_six_properties_conjunction
  have : FiniteDimensional ℚ (quotient_space p) := finite_dimensional_alg_closure hW hE hG hS left_kernel_of_one_minus_eps h_gen_membership ha ha0
  obtain ⟨M, α, β, hM, h1, h2, h3, h4, h5⟩ := decomposition_via_indicator_shift (p := p) fourier_analytic_identities_hold rational_weighted_sum_divisibility_main
    (exists_G_under_linear_functional fourier_analytic_identities_hold hW hE hG hS left_kernel_of_one_minus_eps hR h_gen_membership hO hp ha ha0) hi hy
  obtain ⟨d, F, z, hd, h⟩ := loc_finite_support h3 h5
  exact ⟨_, M, _, _, by have := Fintype.card_pos (α := matroid_isomorphism p); positivity, hM,
    fun U hU => sum_over_orbit_modular_form_bound h1 h2 h4 hd h hU.1⟩

end
end modular_forms_core.weighted_finsupp_sum_def
