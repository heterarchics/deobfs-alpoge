import Proofs.approximation_main_framework
import Proofs.measurable_cell_operations

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set alg_closure_zmod_p_probabilistic_independence_bounds)

section Zero
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem zero_coefficient_map_identity {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (E : G.seminorm_structure dep → M) :
    G.apply_group_element_at_index dep (0 : ι → A) E = E := by
  funext ⟨β, b⟩
  cases b <;> simp [G.apply_group_element_at_index]

omit [Fintype ι] [NeZero p] in
private theorem matrix_of_is_identity_zero_map_module_commutes : Matrix.of (single_embedding_main_theorem_framework dep p) = 1 := by
  ext α γ
  simp only [Matrix.of_apply, single_embedding_main_theorem_framework, Pi.single_apply, Matrix.one_apply]
  by_cases h : α = γ
  · simp [h]
  · simp [h, Ne.symm h]

variable {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n} {κ : ℝ} {E : G.seminorm_structure dep → saturation_set → ZMod (p ^ n)}
  (hξ : encoding_properties ζ ξ κ) (hE : proper_analytic_action_data fun ω α => E α ω) (σ : ℝ)
include hξ hE

private theorem eval_commutes_with_reduction_main_theorem_framework (s t : G.partition_block dep → ℝ≥0) (c : ℝ) :
    step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ ⟨0, s, t, c⟩ = G.step_construction ζ E σ ⟨0, s, t, c⟩ := by
  simp only [step_map_x, G.step_construction, zero_coefficient_map_identity, matrix_of_is_identity_zero_map_module_commutes, hξ.base E _ hE]

private theorem eval_match_modular_reduction (hB : Nonempty (G.partition_block dep)) (s : sieve_parameter_context) :
    (G.sieve_parameter_context.M dep s (V := ι → witt_vector_over_Zp p)).eval (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ) =
      (G.sieve_parameter_context.M dep s (V := ι → ZMod (p ^ n))).eval (G.step_construction ζ E σ) := by
  refine eq_of_forall_le_iff fun S => ?_
  rw [G.cell_eval_decomposition.M_eval_le_iff_coordwise s _ hB S, G.cell_eval_decomposition.M_eval_le_iff_coordwise s _ hB S]
  simp only [G.sieve_parameter_context.atom_beta_pair, G.sieve_parameter_context.atom_2, boolean_formula.eval_inf, boolean_formula.eval_atom, eval_commutes_with_reduction_main_theorem_framework hξ hE]

private theorem eval_modular_reduction (hB : Nonempty (G.partition_block dep)) (s : sieve_parameter_context) :
    (G.sieve_parameter_context.main_hypotheses_bundle_automorphic_transfer_framework_2 dep s (V := ι → witt_vector_over_Zp p)).eval (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ) =
      (G.sieve_parameter_context.main_hypotheses_bundle_automorphic_transfer_framework_2 dep s (V := ι → ZMod (p ^ n))).eval (G.step_construction ζ E σ) := by
  rw [G.sieve_parameter_context.main_hypotheses_bundle_automorphic_transfer_framework_2, G.sieve_parameter_context.main_hypotheses_bundle_automorphic_transfer_framework_2, boolean_formula.eval_inf, boolean_formula.eval_inf, eval_match_modular_reduction hξ hE σ hB s]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  simp only [boolean_formula.cons_eval_le_iff_free_lattice_evaluation_3, List.forall_mem_map, boolean_formula.eval_atom, G.sieve_parameter_context.predicate_monotone_in_radius_v2, G.sieve_parameter_context.atom_2, eval_commutes_with_reduction_main_theorem_framework hξ hE]
end Zero

theorem s_eval_meets_bound : S_eval_meets_bound := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P s σ hC hB hA hN hΔ z T θ
  have weight : (fun β : G.partition_block dep => if G.partition_block.b_matrix_equality_from_gamma β ∈ T then (1 : ℝ≥0) else 0) = Z_F_family (gen_set_at_j dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [Z_F_family, gen_set_at_j, G.partition_block.b_matrix_equality_from_gamma, h]
  have scale : ((G.count_in_set dep T : ℝ) * s.A - θ * s.N) * σ = ((gen_set_at_j dep T).card * P.A - θ * P.N) * 1 := by
    rw [G.cell_eval_decomposition.eq_card, hA, hN]
    ring
  simp only [G.sieve_parameter_context.S, boolean_formula.eval_sup, boolean_formula.eval_inf, boolean_formula.eval_atom, eval_match_modular_reduction hC.derivation_orbit_set d.equiv_extension_preserves_injectivity σ hB s,
    eval_modular_reduction hC.derivation_orbit_set d.equiv_extension_preserves_injectivity σ hB s, G.transference_principle_main.eval_M_equals_dM_P d hB hA, G.transference_principle_main.eval_equals_P d hB hA hN hΔ]
  simp only [sub_unit_construction_main_theorem_framework, step_map_x, G.sieve_parameter_context.Z_satisfies_relation, weight, scale]

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
