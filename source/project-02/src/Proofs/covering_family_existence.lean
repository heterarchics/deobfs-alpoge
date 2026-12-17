import Proofs.approximation_main_framework

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.main_theorem_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

theorem covering_family_existence_result : existence_of_covering_family_main_theorem_framework := by
  intro ι _ _ dep p _ Ω κ X P D m hch ok h_k_g_snd
  obtain ⟨π, e, χ, hd, h_liminf_bound, hl⟩ := hch p dep
  obtain ⟨ϱ, ν, hν, pred_trace⟩ := hl _ D m.a.T m.a.rep fun I β => m.step_indicator_diff_orthogonal_pair_lattice_steps h_k_g_snd I β
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.sigma_tendsto_at_top]) ok.ε_pos.le
  have valuation_bound_submodule_2 : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.equiv_preserves_discriminant]) ok.ε_pos.le
  have hN : P.N ≤ p := by linarith [ok.h_five_n_le_r]
  obtain ⟨μ, hμ⟩ := idempotent_annihilator.mv_polynomial_lift (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ν fun β β' =>
    idempotent_annihilator.commute_elements_in_specialization m.a.rep (hν.in_ball β) (hν.in_ball β')
  obtain ⟨b, hb⟩ := idempotent_annihilator.exists_power_basis (π P.N) {a | weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < P.N} (hd.surj P.N hN)
    ((hd.ker P.N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := P.N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩, χ, h_liminf_bound, pred_trace⟩

end bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.main_theorem_framework
