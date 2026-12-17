import Proofs.valuation_embedding_chain

set_option autoImplicit false

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems.D

attribute [local irreducible] column_degree_d_exponent_finset matrix_substitution_polynomial reconstruct_from_coefficients_ideal_saturation_main_theorems

theorem coprime_divisibility_under_hypotheses : base_hypotheses_bundle → prop_valuation_transfer_condition → height_bound_via → ∀ a b, 0 < a → 0 < b → vanishing_to_gl_transform a b := by
  intro o fib prod_type_decidable a b ha hb s N n d t E _ _ x ψ top holds_commutation_under_algebra_map gt_implies_trivial_gt
  obtain ⟨𝒯, fin, hT⟩ := pade_approximation_main.lift_coefficient_tuple x ψ
  obtain ⟨p, m, τ, π, g, forall_measurable, pi_ne_zero_3, ga, fr⟩ := fib s N n d a b E (reconstruct_from_coefficients_ideal_saturation_main_theorems x) 𝒯 ha hb holds_commutation_under_algebra_map fin
    fun T q O fiber_over_set l => ⟨_, 1, gt_implies_trivial_gt O ((hT O fiber_over_set).1 ⟨T, q, l⟩), (o.matrix_substitution_polynomial _ _ _ _).1.symm⟩
  exact ⟨p, τ, g, prod_type_decidable E _ t p m x ψ τ π top forall_measurable pi_ne_zero_3 fun O fiber_over_set => by simpa only [hT O fiber_over_set, good_basis_data] using fr O fiber_over_set,
    fun α => pade_approximation_main.conditional_split _ _ _ _ (ga α)⟩

end ideal_saturation_main_theorems.D
