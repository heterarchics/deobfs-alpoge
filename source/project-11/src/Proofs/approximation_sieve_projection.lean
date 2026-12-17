import Proofs.sieve_parameter_bounds
import Proofs.schanuel_growth_parameters
import Proofs.siegel_lemma_bounds
import Proofs.zmod_approximation_bounds

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
variable [bounded_height_framework.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : bounded_height_framework.schanuel_constants_2.large_params_struct s n C₀ p)
include h
theorem _root_.bounded_height_framework.schanuel_constants_2.combined_approximation_existence_sieve_projection_bounds {x x' : (product_finite_type → ZMod (p ^ n)) → W.M.F} {X Y : product_finite_type → ℤ} {Q : ℤ} {E' L₀ : product_finite_type → ZMod (p ^ n)} (hx : eqv_and_measurable_structure x)
    (hx' : eqv_and_measurable_structure x') (le : Le x (kernel_quotient_path_construction W)) (hv_exists : uniform_random_variable L₀)
    (h_l0_exists : probability_x (fun ω => L₀ ω ≠ int_to_zmod_reduction _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (h_indep_surj : uniform_random_variable E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (h_extend_finite : probability_x (fun ω => E' ω ≠ int_to_zmod_reduction _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, uniform_random_variable (shifted_pair E₁ E₂) ∧ probability_x (fun ω => E₁ ω ≠ int_to_zmod_reduction _ X ω ∨ E₂ ω ≠ int_to_zmod_reduction _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, zmod_equidistribution_main s E (fun ω => X ω + Q * Y ω) →
        dist (proj_onto_config_range (fun ω => X ω + Q * Y ω) (x (span_scaled_element E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * sum_lo_sq_times s := by
  obtain ⟨hypotheses_implication_chain, main_theorem_chain_3_main_implication_chains⟩ := h.per_vertex_budget 4
  obtain ⟨per_vertex_budget_2, main_theorem_chain_2_main_implication_chains⟩ := h.per_vertex_budget 3
  set V := fun ω => X ω + Q * Y ω with hV
  have perm_invariant_family_pointwise : measurable_wrt (int_to_zmod_reduction (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, h_basis_ext_2, iL, place_ideal⟩ := exists_equidistributed_sequence_minimizing_disagreement hi.symm perm_invariant_family_pointwise hv_exists
  replace place_ideal := place_ideal.trans h_l0_exists
  obtain ⟨u₁, i₁⟩ := neg_shift_preserves_independence (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) h_basis_ext_2 (indep_trans_left iL (relation_left_projection _ _))
    (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  refine ⟨_, E', indep_pair_join_finite u₁ h_indep_surj i₁, ?_, fun E hE => ?_⟩
  · refine (prob_union_bound_modular_update_probability_2 place_ideal h_extend_finite fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, int_to_zmod_reduction, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show span_scaled_element (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [span_scaled_element], add2_comm,
    proj_add_independent_right iL.symm (relation_right_projection _ _) (hx'.phi_satisfies_property _ h_indep_surj) (hx'.eqv.holds_operator_norm_indicator_properties h_indep_surj) ((hx.eqv.holds_operator_norm_indicator_properties h_basis_ext_2).mono (relation_left_projection _ _))]
  have d₁ := dist_x_to_projection_bound h.J_at_least_two h.log_card_zmod_p_pow_n_le_J hx.eqv (le_relation_trivial_bound le) h_basis_ext_2 hi.2.1 perm_invariant_family_pointwise place_ideal (by linarith)
  have d₂ := of_target h.J_at_least_two h.log_card_zmod_p_pow_n_le_J hx.eqv (le_relation_trivial_bound le) h_basis_ext_2 hE.1
    ((prob_union_bound_modular_update_probability_2 place_ideal hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (proj_onto_config_range V (x L)) (x E) (x L)]
end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
