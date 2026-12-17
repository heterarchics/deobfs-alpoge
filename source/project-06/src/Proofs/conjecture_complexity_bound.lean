import Proofs.tower_growth_inequalities_2
import Proofs.tower_growth_height_ineq
import Proofs.height_tower_growth_bounds

namespace bounded_height_framework.number_field_height
open bounded_height_framework.V bounded_height_framework.V.four_distinct_indices tower_growth_height_inequalities

theorem conjecture_E_complexity_bound : conjecture_E := by
  intro sl_condition h_norm_bound_3 hsum h_factorization_9 hsum_intro_var h_intro_var_21 h_intro_15 h_intro_63 h_intro_53 h_extra_hyp h_g h_intro_param_3 g P T m k N f 𝒞 p s h_matrix_identity_2 theta_in_nonunits h𝒞 _ hps
    F _ _ y hy
  obtain ⟨h_growth_axioms, -, h_closed_bound⟩ := h_norm_bound_3 (g + 1)
  obtain ⟨-, -, -, reduce_polynomial_identity_to_S⟩ := h_closed_bound (tower_growth_function_number_field_approximation_and_witt_vectors (g + 1)) h_growth_axioms
  have hKM := h_intro_var_21 (g + 1) _ _ (reduce_polynomial_identity_to_S 0 _ fun _ => le_rfl)
  have h12 := reduce_polynomial_identity_to_S 1 _ fun _ => le_rfl
  have h_transpose_commute := hsum_intro_var (g + 1) _ _ h12
  have h23 := reduce_polynomial_identity_to_S 2 _ fun _ => le_rfl
  have hm : m ≤ g := by have := h𝒞.1; omega
  obtain ⟨h_g_dominates, h_iso, e_le_c, hC⟩ := tower_two_x_lower_bound h_norm_bound_3 hm
  exact auxiliary_height_bound_tower_growth_height_inequalities hsum h_factorization_9 (h_intro_63 (g + 1) _ _ h23 h_transpose_commute (h_intro_15 (g + 1) _ _ h12 hKM))
    (h_intro_53 (g + 1) _ _ h23 h_transpose_commute) (h_extra_hyp _ (g + 1) _ _ h23 h_transpose_commute (h_g sl_condition _ h_intro_param_3)) h_matrix_identity_2 theta_in_nonunits h𝒞 hps F hy
    (by have := theta_in_nonunits.1; omega) h_g_dominates h_iso e_le_c (nonneg_tower_growth_height_inequalities sl_condition F _) fun R hR => linear_bound_tower_growth_height_inequalities sl_condition F (hC R hR)

end bounded_height_framework.number_field_height
