import Proofs.approximation_main_framework

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 alg_closure_zmod_p_probabilistic_independence_bounds)

theorem trivial_proposition_instance_main_theorem_framework : main_proposition_implication_main_theorem_framework := by
  intro h_last_component hMod h_main_2 h_approximation_4 h_approximation diophantine_hypothesis h_5 diophantine_approximation_main_result_diophantine_approximation_main_9 ι _ _ dep p _ _ W n ζ ξ κ l E P ok h_k_g_snd s hp not_indep_x hcont
    hunif
  obtain ⟨d, D, m, hm⟩ := diophantine_hypothesis dep p W n ζ ξ κ l E P s hMod h_approximation_4 hp not_indep_x hcont hunif ok
  obtain ⟨h, χ, h_liminf_bound, pred_trace⟩ := h_approximation dep p W.M κ d.is_isometric_embedding_convex_comb P D m h_last_component ok h_k_g_snd
  refine ⟨d, D, m, h, fun y hy T hT => ⟨fun a => ?_, ?_⟩⟩
  · exact h_5 dep p W n ζ ξ κ l E d P h_main_2 hcont ok _ T a hT
  · obtain ⟨x, hx⟩ := diophantine_approximation_main_result_diophantine_approximation_main_9 dep p D y
    exact ⟨x, χ y, h_liminf_bound y, pred_trace x y hx, fun d' a ha => hm y hy x hx T hT d' a ha⟩

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
