import Proofs.valuation_height_specialization

open MvPolynomial bounded_height_framework_2 bounded_height_framework_2.V.extended_scheme_height_properties bounded_height_framework_2.main_multivariable_approximation

namespace derivation_frame_existence

theorem valuation_finiteness_implication_chain : schneider_transcendence_height.finite_solution_set_property_schneider_transcendence_height_2 → is_regular_at_valuation_homogeneous_polynomials_3 → auxiliary_height_bound_property_derivation_frame_existence → valuation_frame_finiteness_property := by
  intro proper_subgroup_existence m_theorem open_ball K ι _ _ _ s p m x ψ τ f det_nonzero_adjoin combined_map_first_component ind pair_zero_eq_eq fr
  rcases p.eq_zero_or_pos with rfl | p0
  · exact ⟨1, fun a => a.elim0, by simp, fun a => a.elim0, fun _ _ _ _ _ => Set.subsingleton_of_subsingleton.finite⟩
  obtain ⟨Y, Δ, j, π, pi_ne_zero_3, hπ, kronecker_delta_index, alt, valuation_div_power_bound, -⟩ := open_ball K ι s x ψ det_nonzero_adjoin combined_map_first_component
  obtain ⟨e, q, c, c0, hq⟩ := place_wise_height_bound.triple_from_pair Y.x_zero Y.adjoin_eq_top_2 fun i => f * one_2 τ i
  obtain ⟨G, g, -, g_at_base, h⟩ := proper_subgroup_existence ℚ K Y Δ p m e τ _ q c ⟨∅, eq_top_iff.2 fun a _ => IntermediateField.algebraMap_mem _ a⟩ (place_wise_height_bound.ef m_theorem kronecker_delta_index alt p0 ind pair_zero_eq_eq fr) c0 hq
  obtain ⟨u, w, u0, hw, t⟩ := place_wise_height_bound.pull pi_ne_zero_3 hπ c0 pair_zero_eq_eq (fun i => (hq i).2) g_at_base
  refine ⟨u, w, u0, hw, fun F _ _ T fg => (h F T fg).subset ?_⟩
  rintro v ⟨y, on, n, good, ratio_le_sum_cross⟩
  obtain ⟨t1, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion⟩ := t F y _ rfl on n
  exact ⟨_, ⟨t1, fun P _ _ => t2 P⟩, bound_on_bind_one_pow_height_bound_parameters, valuation_div_power_bound F T y on good, fun i => by rw [ratio_le_sum_cross, height_decrease_and_nor_bound_conclusion, div_mul_cancel₀ _ symplectic_action_implies_matrix_en]⟩

end derivation_frame_existence
