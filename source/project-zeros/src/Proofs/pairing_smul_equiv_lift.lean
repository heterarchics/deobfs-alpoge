module
public import Proofs.lift_decomposition
import Proofs.shift_commutation_lift

@[expose] public section
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l η' l' : ℝ} {G : modular_function_space W j}

private theorem scaling_commutation {q y : modular_function_space W (j + 1)} (hq : Eqv q) (hy : Eqv y)
    {E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable (shifted_pair E₁ E₂)) (σ : equiv_relabeling_as_monodromy_matrix) :
    approximation_step_frobenius_approximation_convergence q y (loc_action σ E₁) (loc_action σ E₂) = fun s => σ • approximation_step_frobenius_approximation_convergence q y E₁ E₂ s := by
  funext s
  rw [eq_comm, approximation_step_frobenius_approximation_convergence, smul_add_distributive, hq σ _ (single_update_comb_eq hE s).1.fst_2, hy σ _ (single_update_comb_eq hE s).1.snd]
  cases s <;> rfl

theorem lift_existence_with_pairing_identity [W.IsDense] (O : valuation_lift_structure D η l G) (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l)
    (hG : good_function_structure_probabilistic_independence_bounds D η l j G) (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l') {S : Set ℝ} (hS : MeasurableSet S)
    (hA : shift_join η' l' ⊆ S) {x : modular_function_space W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (upper_bound_nnreal η' l') (min_gap_nnreal η' l') q ∧ ∀ E₁ E₂, uniform_random_variable (shifted_pair E₁ E₂) →
      step_indicator_diff_orthogonal_pair_lattice_steps W (average_gap η' l')
                                                        (fibonacci_map_zmod_p p (small_primes_finset p) (approximation_step_frobenius_approximation_convergence x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        approximation_step_frobenius_approximation_convergence q (fun E => upper_bound_nnreal η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨g, hg⟩ := modular_pair_constructions.exists_base_element_modular_pair_constructions_3 (j := j) h
  obtain ⟨modular_pair_construction, h_pair_function, hb⟩ := modular_pair_constructions.existence_of_pair_satisfying_partition h'
  have hu := scaled_convolution_norm.to_multilinear_map h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := scaled_convolution_norm.phi_limit_full h hG h' hb hS hA hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have pl := modular_pair_constructions.partition_preserves_property g zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := pl.conj_pair_local hE
  rw [scaling_commutation hx.output_satisfies.eqv (valuation_lift_structure.lift_zero_scalar h hG O _).output_satisfies.eqv pl, ← sum_map_equivariance,
    scaling_commutation hq.output_satisfies.eqv (valuation_lift_structure.lift_zero_scalar h hG O _).output_satisfies.eqv pl,
    ← flow_commutes_with_group_action_probabilistic_independence_bounds_3 σ (hu.fix.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer modular_pair_constructions.triple_independence.fst_2.1), hΦ.cut (hΦ.span_implies h hG)]
  beta_reduce; congr 1
  rw [← hq.scaled_sum_eq_smul h hG pl (modular_pair_constructions.transition_matrix_p_j p j) (modular_pair_constructions.unit_under_hypothesis h) ((6 : ZMod p) : OnePoint _)
    (by simp only [modular_pair_constructions.transition_matrix_p_j, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', modular_pair_constructions.teichmuller_lift_one_modular_pair_constructions_3, mul_one]
        exact modular_pair_constructions.teichmuller_lift_coeq 6)]
  simp only [digit_extraction_teichmuller_units.linear_combination_expand, modular_pair_constructions.transition_matrix_p_j, Matrix.of_apply, Matrix.cons_val', one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    ← hg.base_eval_zero_modular_base_evaluations_3, ← hg.base_eval_one_modular_base_evaluations_3]
  have sieve_map_definition : transport_y_along_coloring (modular_pair_constructions.modular_function_lifted_from_index p j 0) (preserves_truncation (modular_pair_constructions.modular_function_lifted_from_index p j 0) Φ) (modular_pair_constructions.modular_function_lifted_from_index p j 0) = preserves_truncation _ Φ :=
    (section_action_is_equiv_and_identity (digit_extraction_teichmuller_units.v_d_is_independent_set 0) (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed _).1 (fixed_set_of_cocycle_nonempty_closed _).2 Φ).1).2
  rw [sieve_map_definition, op_commutativity]
  exact hΦ.split h hG

end entropy_decomposition_determinant.module_map_teichmuller
