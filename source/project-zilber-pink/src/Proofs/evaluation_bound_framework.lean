import Proofs.approximation_main_framework
import Proofs.measurable_cell_operations

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set alg_closure_zmod_p_probabilistic_independence_bounds)

theorem is_main_theorem_framework : evaluation_bound_main_theorem_framework := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P ok h_k_g_snd D m h s σ k V y a one_point_weighted_sum_probabilistic_independence_bounds hM hC not_indep_x hA hN hΔ ha hY
  cases a with
  | t v T θ =>
    obtain ⟨i, hi⟩ := ha.1
    have hT : (gen_set_at_j dep T).Nonempty := ⟨⟨(i, 0), (not_indep_x i).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    refine .inl ⟨y v, T, sub_unit_construction_main_theorem_framework ξ E (fun j => (WittVector.frobenius)^[dep j - 1] (y v j)) T, θ * P.N, hT,
      hY v T θ rfl hT, ?_, rfl⟩
    exact hM dep p W n ζ ξ κ l E d P s σ hC ⟨⟨(i, 0), (not_indep_x i).1⟩⟩ hA hN hΔ _ T θ
  | c ω γ =>
    obtain ⟨i, hi⟩ := ha.2.1
    refine .inr (.inr ⟨ω, γ * P.N, ha.1, ⟨⟨(i, 0), (not_indep_x i).1⟩, hi⟩, ?_, rfl⟩)
    rw [G.map_2, (one_point_weighted_sum_probabilistic_independence_bounds dep p W n ζ ξ κ l E hC d.equiv_extension_preserves_injectivity σ s).2.2.2 ω γ]
    exact G.cell_eval_decomposition.val_of_algebra_map d ⟨⟨(i, 0), (not_indep_x i).1⟩⟩ hA hN hΔ ω γ

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
