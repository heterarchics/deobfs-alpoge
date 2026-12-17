import Proofs.langlands_chamber_conditions

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.field_jacobian_criterion_main
open bounded_height_framework_2.One (matrix_reduction_existence_hensel_lift_main_2_2)

theorem conjunction_of_hypotheses (hz : matrix_nonvanishing_property) (hh : tower_growth_bounds_2)
    (hb : weight_and_valuation_bounds) (hfc : nonsingular_submatrix_existence) (hn : property_from_hypotheses_a) (hfi : lu_decomposition)
    (hu : nonzero_property_from_hypotheses) (he : bounded_property_from_hypotheses) (hrel : subst_eval_pderiv_lemmas) (hinf : infinite_place_bound_witt_vector_valuation_filtration_3)
    (hfin : nonarchimedean_valuation_matrix_bound) (maximal_ideal_to_height_one_spectrum : degree_bound_from_heights) (hg : relative_height_bound_gaussian_theta_transformations) (hm : parameter_inequality_witt_vector_valuation_filtration_3)
    (hx : log_absolute_value_height_bound) (multi_index_state_construction : degree_bound_from_hypothesis) (h_place_height : place_height_inequality) : growth_hierarchy_and_bounded_poly_closure_conjunction := by
  intro hF hB hBD hQ hP hD hC F _ _ K k s r D W T θ y g 𝓛 c x V A J u infinite_place_coefficient_data κ₁ S ν L hk hs hK h_d_in_adjoin
    h_kernel_bound_3 hKW hθ hT h_first_3 hL h_extra_37 left_kernel_of_one_minus_eps hxJ integrality_under_hasse_derivative_property h_integrality_prop h_remaining_16 exists_orthogonal_nilpotent_element cardinality_bound_6
  obtain ⟨h_k_le_g, hsg, j_squared_eq_neg_one⟩ := hb F K k s r W T y g 𝓛.γ c J hk hs hK h_kernel_bound_3 hKW hT h_first_3 left_kernel_of_one_minus_eps
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (hz F s x V (J / k) hs (div_nonneg j_squared_eq_neg_one (Nat.cast_nonneg _)) h_extra_37.ne_zero h_extra_37.dual)
      integrality_under_hasse_derivative_property
  obtain ⟨l₁, hl₁⟩ := hh hF hBD hQ F k s r g 𝓛 c x V A J hk hs h_k_le_g hsg h_extra_37 h_integrality_prop left_kernel_of_one_minus_eps integrality_under_hasse_derivative_property
  let d : data_bundle_witt_vector_valuation_filtration_3 F s r := ⟨K, D, W, T, y, step_three 0 2 g, J, x, ν, L, u, infinite_place_coefficient_data, κ₁⟩
  obtain ⟨π, hπ⟩ := hfc F s r d V h_extra_37.ne_zero h_extra_37.dual exists_orthogonal_nilpotent_element.1
  obtain ⟨φ, hφ, κ, τ, hcard, h_witness_10, hsurj⟩ := hC s r K W hs hK hKW
  classical
  have branch_shift_constraint : (⟨0, false, 0, .inl ⟨0, hs⟩⟩ : monomial_kind (Fin s ⊕ Fin r)).monomial_kind_bounded W :=
    ⟨fun _ => by simp, fun _ => rfl, fun h => absurd h (by simp)⟩
  have kernel_nonzero : Nonempty φ := ⟨(hsurj _ branch_shift_constraint fun _ => finSumFinEquiv.symm).choose⟩
  let cls : monomial_kind (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ :=
    fun κ' τ' => if h : κ'.monomial_kind_bounded W then (hsurj κ' h τ').choose else Classical.choice kernel_nonzero
  let ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ := ⟨π, l₁, κ, τ, cls⟩
  have hp : auxiliary_conditions_def d k θ g 𝓛 c V A S :=
    ⟨hk, hs, hr, hK, h_d_in_adjoin, h_kernel_bound_3, hKW, hθ, hT, h_first_3, hL, h_extra_37, left_kernel_of_one_minus_eps, hxJ, integrality_under_hasse_derivative_property, h_integrality_prop, h_remaining_16, exists_orthogonal_nilpotent_element, cardinality_bound_6,
      rfl⟩
  have hc : chamber_conditions_def d g ch := by
    refine ⟨h_witness_10, fun κ' h τ' => ?_, hπ, hl₁⟩
    have aeval_gen_zero : cls κ' τ' = (hsurj κ' h τ').choose := by
      have h' : κ'.monomial_kind_bounded W := h
      simp only [cls]
      split_ifs
      rfl
    show κ (cls κ' τ') = κ' ∧ τ (cls κ' τ') = τ'
    rw [aeval_gen_zero]
    exact (hsurj κ' h τ').choose_spec
  refine ⟨φ, hφ, d.build_chain_data ch, hcard, hn hF hQ F s r φ d k θ g 𝓛 c V A S ch hp hc, fun e =>
    ⟨d.eval_variable_type ch e, d.classify_infinite_place ch, d.classify_finite_place ch, rfl,
      hfi hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, hu hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      he hF hQ hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hrel F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hinf hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hfin hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, fun j hj => ?_⟩⟩
  cases j with
  | none => exact multi_index_state_construction h_place_height F s r φ d k θ g 𝓛 c V A S ch hp hc e
  | some j' => exact maximal_ideal_to_height_one_spectrum hP hD hg hm hx F s r φ d k θ g 𝓛 c V A S ch hp hc e j' (hj j' rfl)

end bounded_height_framework_2.witt_vector_valuation_filtration
