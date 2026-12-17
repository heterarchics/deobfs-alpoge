import Proofs.implication_chain_framework
import Proofs.sparse_approximation_estimate

open scoped NNReal BigOperators
namespace bounded_height_framework.E.implication_chain_framework.approximation_transfer_3.implication_chain_i
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.implication_chain_framework

theorem implication_chain_i_main_result : implication_chain_i_implication_chain_framework := by
  intro _hV h_witness_14 hypothesis_h hF
  obtain ⟨-, -, -, -, evaluate_at_onepoint, -, h_mem_4, -, h_remaining_10⟩ := hF
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ
      hD hs height_one_spectrum_of_maximal
  obtain ⟨transition_matrix_existence, theorem_implies⟩ := hk
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := by
    have h1 := hB.t_lower_bound.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  exact energy_bound_estimates.index_type_constructor F S b C J t t a e p m s hN hB height_of_finite_family_nonneg le_rfl ha transition_matrix_existence theorem_implies hH hρ hD height_one_spectrum_of_maximal
    (h_remaining_10 n S.κ _ _ S.kappa_nonneg hI).2
    (evaluate_at_onepoint F S s hy hs).2.2.2
    (fun T hT hp => (h_mem_4 F S s a e p m T hn hαγ hL hy hR hI transition_matrix_existence hp hs hT).1)

end bounded_height_framework.E.implication_chain_framework.approximation_transfer_3.implication_chain_i
