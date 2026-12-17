import Proofs.height_place_inequality_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.field_jacobian_criterion_main
open bounded_height_framework_2.One (matrix_reduction_existence_hensel_lift_main_2_2)

theorem opaque_main_result_witt_vector_valuation_filtration_3_3 (hq : cubic_lower_bound) (hf : column_update_matrix_identities)
    (hm : matrix_vector_injectivity) (hc : covering_family_exists) (hs : impl_hypothesis_to_witt_vector_valuation_filtration_3_3) (hp : growth_hierarchy_and_bounded_poly_closure_conjunction) :
    product_formula_2 := by
  intro hF hB hBD hQ hP hLK hM hD F _ _ K k s r D W T θ y g 𝓛 c x V A J hk hs0 hK h_d_in_adjoin h_kernel_bound_3 hKW
    hθ hT h_first_3 hL h_extra_37 left_kernel_of_one_minus_eps hx integrality_under_hasse_derivative_property
  have hx0 := h_extra_37.ne_zero
  have : Nonempty (Fin s ⊕ Fin r) := ⟨.inl ⟨0, hs0⟩⟩
  have k_le_w : K ≤ W := le_trans (Nat.lt_pow_self (by omega : 1 < K + 1)).le hKW
  obtain ⟨u, infinite_place_coefficient_data, κ₁, S, hk'⟩ := hLK F (Fin s ⊕ Fin r) K D W x J (by simpa using hK) (by omega)
    (by omega) hx0 (hs hF F K W g 𝓛.γ c J k_le_w h_first_3 left_kernel_of_one_minus_eps) hx
  have hΦ := hf F _ K D W x J u infinite_place_coefficient_data κ₁ S hx0 hk'
  obtain ⟨ν, L, hν, hL'⟩ := hm hM F k s r x V _ S J hk hx0 h_extra_37.dual hΦ integrality_under_hasse_derivative_property
  exact hp hF hB hBD hQ hP hD hc F K k s r D W T θ y g 𝓛 c x V A J u infinite_place_coefficient_data κ₁ S ν L hk hs0 hK h_d_in_adjoin
    h_kernel_bound_3 hKW hθ hT h_first_3 hL h_extra_37 left_kernel_of_one_minus_eps hx integrality_under_hasse_derivative_property (hq F s r g 𝓛 c x V A hL (by omega) h_extra_37) hk' hν hL'

end bounded_height_framework_2.witt_vector_valuation_filtration
