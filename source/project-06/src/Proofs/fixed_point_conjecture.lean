module
public import Proofs.isogenous_curve_matrix
public import Proofs.weierstrass_automorphism_invariance
public import Proofs.weierstrass_embedding

@[expose] public section

namespace valuation_height_bounds_3

open Module

theorem conjecture_chain_from_fixed_point_integrality (abs_fp_eq_fp : fixed_point_integrality_valuation_height_bounds_5_2) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) :
    conjecture_chain := by
  intro hU hF hS F _ _ W₁ W₂ p hΔ₁ delta_ne_zero hp h_vanishing_graded hcong h_special_eigenvector_2 h_det_norm_lower_bound
  simp only [no_nontrivial_lattice_scaling, not_forall] at h_special_eigenvector_2
  obtain ⟨σ, L₁, L₂, hL₁, hL₂, α, hα, hα0⟩ := h_special_eigenvector_2
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have p_ge_five : 5 ≤ p := by omega
  by_cases preservation : has_complex_multiplication W₁ σ
  · exact isogenous_curves_analytic_isomorphism hU hF W₁ W₂ hΔ₁ delta_ne_zero hp p_ge_five hcong σ hL₁ hL₂ hα hα0 preservation
      (h_det_norm_lower_bound (weierstrass_curve_embedding_property hU hF W₁ hΔ₁ σ preservation))
  · exact isogeny_from_period_ratio hU hF hS abs_fp_eq_fp left_kernel_of_one_minus_eps W₁ W₂ hΔ₁ delta_ne_zero hp h_vanishing_graded hcong σ hL₁ hL₂ hα hα0 preservation

end valuation_height_bounds_3
