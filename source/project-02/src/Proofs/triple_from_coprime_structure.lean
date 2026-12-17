module

public import Proofs.frobenius_summation_identity
public import Proofs.sequence_approximation_witness
public import Proofs.tau_partition_bounds
public import Proofs.separation_quotient_norm
public import Proofs.quadratic_form_correction
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.perturbation_independence
public import Proofs.weighted_log_bound
public import Proofs.ultrafilter_height_convergence
public import Proofs.place_type_minkowski
public import Proofs.tensor_table_approximation_bounds
public import Proofs.empty_module_12

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

def ramification_data_hahn_series_order_ramification.construct_triple_from_structure {R : ultrafilter_growth_data} (S : ramification_data_hahn_series_order_ramification R) (hn : 0 < R.n) {a b c : ℕ → ℕ}
    (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) (hc : R.subexponential_growth_ultrafilter_limit_independence (card_le_pow_self c)) :
    main_structure_measure_minkowski_constructions R a b c :=
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  { tocone_framework := S.local_form_existence
    approximation_depth_bound := S.approximation_depth_bound hn
    good := S.support_constraint hn
    defect_bound_inequality := S.d_tau_bound_inequality
    S := S.box_kernel_intersection
    S_triangle_inequality := S.limit_function_lipschitz
    pair_interaction_sum := S.pair_interaction_sum
    valuation_weight_function_infinite_case := S.valuation_weight_function_infinite_case a c
    pairing_factorization_power := S.pairing_factorization_power
    pairing_vanishes_depth_zero := S.pairing_vanishes_depth_zero
    pairing_factorization := S.pairing_factorization hac hc
    pairing_lipschitz_bound_witness_weighted_valuation := S.pairing_lipschitz_bound_witness_weighted_valuation
    derivation_approximation_framework := S.main_inequality_with_coprime_decomposition_witness_weighted_valuation_2 h hc
    κ₁ := S.κ₁
    inequality_bound_kappa_n := S.inequality_bound_kappa_n hn }

end entropy_decomposition_determinant.measure_minkowski_constructions
