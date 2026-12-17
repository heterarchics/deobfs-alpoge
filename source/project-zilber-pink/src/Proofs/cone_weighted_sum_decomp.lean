module
public import Proofs.cone_parallelism_eval
public import Proofs.weight_defect_density
public import Proofs.inner_product_boxplus_ops

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_energy_and_norm_expansion
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (B : admissible_data_probabilistic_independence_bounds p M)

theorem cone_weighted_sum_decomposition {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, transcendence_setup_transcendence_approximation_main B γ (y v)) (s : OnePoint (ZMod p)) :
    fibonacci_map_zmod_p p N (fun v => (ω v • lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ v ⊞₂ β v • lipschitz_homomorphism_fiber_function.V B γ) ⊞₂ y v) s =
      (limiting_density N ω • half_sum_def B γ (stabilization_map_probabilistic_independence_bounds_3 N ω s) ⊞₂ fibonacci_map_zmod_p p N y s) ⊞₂
        (∑ v ∈ N, (ω v * (1 / 2) + β v)) • lipschitz_homomorphism_fiber_function.V B γ := by
  have hV : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (V B γ) (V' B γ) := V_V_prime_orthogonal B hγ
  have h_witness_6 : ∀ (a : ℝ≥0) u, normed_smul_metric_space.valid_params_probabilistic_independence_bounds (V B γ) (V' B γ) (a • half_sum_def B γ u) := fun a u =>
    cone_parallel_smul (nonneg_pairing_implies_VV B hγ hγ u).1 a
  have hA : ∀ v ∈ N, (ω v • lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ v ⊞₂ β v • lipschitz_homomorphism_fiber_function.V B γ) ⊞₂ y v =
      (ω v • half_sum_def B γ v ⊞₂ y v) ⊞₂ (ω v * (1 / 2) + β v) • lipschitz_homomorphism_fiber_function.V B γ := by
    intro v boolean_component_weight
    rw [← (half_convolution_decomposition B hγ v).1, box_equivariant, smul_smul, inner_product_identities.op_smul_same_add]
    exact step_commute_scalar hV (h_witness_6 _ v) (transcendence_setup_transcendence_approximation_main.nonneg_pairing_implies_VV hγ (hy v boolean_component_weight)) _
  rw [sum_map_congruence N s hA,
    cone_construction_add_smul hV (fun v boolean_component_weight => cone_parallel_add hV (h_witness_6 _ v) (transcendence_setup_transcendence_approximation_main.nonneg_pairing_implies_VV hγ (hy v boolean_component_weight)))]
  congr 1
  unfold fibonacci_map_zmod_p
  have h := weighted_sum_decomposition_probabilistic_independence_bounds_3 p (sub_unit_trivial B) (indicator_invfun_summable (B := B) hγ hI) N
    (fun u => y (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) u)) (fun v boolean_component_weight => by simpa using transcendence_setup_transcendence_approximation_main.invfun_summable_of_mem hγ (hy v boolean_component_weight)) ω
    (fun u => ω (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) u)) (fun v _ => by simp) s
  simpa using h

end additive_combinatorics_sieve.Cone.cone_energy_and_norm_expansion
