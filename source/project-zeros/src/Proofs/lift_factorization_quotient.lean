module

public import Proofs.lift_decomposition

import Proofs.modular_pair_splitting
import Proofs.teichmuller_lift_properties_2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : modular_function_space W j}
  [W.IsDense]

theorem valuation_lift_structure.lift_factorization_through_quotient (O : valuation_lift_structure D η l G) (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
    {S : Set ℝ} (hS : MeasurableSet S) (hA : shift_join η l ⊆ S) {x : modular_function_space W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) :
    ∃ q, O.Lift (upper_bound_nnreal η l) (min_gap_nnreal η l) q ∧ ∀ E₁ E₂, uniform_random_variable (shifted_pair E₁ E₂) →
      step_indicator_diff_orthogonal_pair_lattice_steps W (average_gap η l)
                                                        (fibonacci_map_zmod_p p (small_primes_finset p) (approximation_step_frobenius_approximation_convergence x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        approximation_step_frobenius_approximation_convergence q (fun E => upper_bound_nnreal η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨modular_pair_construction, h_pair_function, hb⟩ := modular_pair_constructions.existence_of_pair_satisfying_partition h
  obtain ⟨g, hg⟩ := modular_pair_constructions.exists_base_element_modular_pair_constructions_3 (j := j) h
  have hu := modular_pair_constructions.to_multilinear_map h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := modular_pair_constructions.phi_limit_full h hG hb hS hA hu
  have hq := hΦ.lift h hG hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have h₀ := modular_pair_constructions.partition_preserves_property g (a := 0) (b := 1) (by decide)
  obtain ⟨σ, rfl, rfl⟩ := uniform_random_variable.conj_pair_local h₀ hE
  have hG' := (modular_pair_constructions.group_up_property h hG).eqv.smul
  have hF : stabilizer_of_coloring (modular_pair_constructions.modular_function_lifted_from_index p j 0) (preserves_truncation (modular_pair_constructions.modular_function_lifted_from_index p j 0) Φ) :=
    katet_metric_space.proj_mem ((fixed_set_of_cocycle_nonempty_closed _).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed _).2) Φ
  have hl := hq.scaled_sum_eq_smul h hG h₀ _ (modular_pair_constructions.unit_under_hypothesis h) (6 : ZMod p)
    (show tensor_decomposition_constrained p 0 (modular_pair_constructions.color_branch_selection j (6 : ZMod p)) = 6 * tensor_decomposition_constrained p 0 1 by
      rw [modular_pair_constructions.teichmuller_lift_one_modular_pair_constructions_3, mul_one]; exact modular_pair_constructions.teichmuller_lift_coeq 6)
  rw [← sc_teichmuller_lift.equivariant_construction_commutes_with_sigma hq.output_satisfies.eqv (hG' _) h₀, ← hl, hg.base_zero_as, hg.base_one_as,
    (section_action_is_equiv_and_identity (indep_pair_iff_probabilistic_independence_bounds_3.1 (indep_pair_iff_probabilistic_independence_bounds_3.1 modular_pair_constructions.triple_independence).1).1 hF).2]
  rw [show approximation_step_frobenius_approximation_convergence x _ (loc_action σ _) (loc_action σ _) = fun v => σ • approximation_step_frobenius_approximation_convergence x _ _ _ v from
    funext fun v => (sc_teichmuller_lift.equivariant_construction_commutes_with_sigma hx.output_satisfies.eqv (hG' _) h₀ σ v).symm, ← sum_map_equivariance,
    ← flow_commutes_with_group_action_probabilistic_independence_bounds_3 _ (stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hu.fix (indep_pair_iff_probabilistic_independence_bounds_3.1 modular_pair_constructions.triple_independence).1.1),
    hΦ.cut (hΦ.span_implies h hG), normed_smul_metric_space.op_commutativity, ← hΦ.split h hG]

end entropy_decomposition_determinant.probabilistic_independence_bounds
