module
public import Proofs.witt_filtration_graded

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_pole_structure

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

theorem nuhl_upper_lower_implies_opaque (hN : convergent_weighted_sum_exists p) (hU : tail_weight_bound p) (hL : weighted_sum_bounds p) : combined_convergence_bounds p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hxp, kernel_nonzero, htop⟩ := hN s l hl
  exact ⟨x, hx0, hx1, hxp, kernel_nonzero, htop, fun i y => ⟨hU s l x hl hx0 hx1 hxp i y, hL s l x hl hx0 hx1 hxp i y⟩⟩

theorem large_opaque_conclusion (hB : witt_filtration_transfer_statement p) (hT : multivariate_polynomial_filtration_bound) (hTop : implies_coefficient_recursion p)
    (hC : graded_filtration_existence p K) (hH : witt_vector_filtration p K) (hE : main_implication_prop_witt_verschiebung_filtration p K) (hLog : transformed_poly_properties p K)
    (one_point_weighted_sum_probabilistic_independence_bounds : variable_substitution_properties p K) (hN : convergent_weighted_sum_exists p) (hU : tail_weight_bound p) (hL : weighted_sum_bounds p)
    (h_c_le_t : bounds_imply_counting p) (hK : filtered_module_nonzero_element K) (hX : tree_evaluation_identity p K) (hA : main_theorem_hypotheses_witt_verschiebung_filtration p K) :
    witt_vector_weighted_frobenius p K :=
  hA (hH hB hT (hTop hT) hC) (hE hC) hLog one_point_weighted_sum_probabilistic_independence_bounds (h_c_le_t (nuhl_upper_lower_implies_opaque p hN hU hL)) hK hX

end bounded_height_framework.height_bound_implications.bounded_pole_structure
