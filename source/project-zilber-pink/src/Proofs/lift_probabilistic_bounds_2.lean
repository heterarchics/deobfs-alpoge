module

public import Proofs.probabilistic_independence_bounds_7

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : divisibility_structure W j}

structure valuation_lift_structure.Lift (O : valuation_lift_structure D η l G) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0)
    (q : divisibility_structure W (j + 1)) : Prop where
  is_orthogonal_to_span_generalized : measurable_bdd_above_on_Ico p γ
  Z_is_equivalence : eqv_and_measurable_structure q
  le : Le q fun E => ϱ • gamma_condition W E
  inner_prod_lift : ∀ L, proper_analytic_action_data L → fin_sum_inclusion (q L) (G.up (j + 1) L) = ϱ * (j * log_ratio_expr η)
  to_onnf_abbrev : O.to_onnf_abbrev (q (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0))) = ϱ • O.G' (single_finsupp_probabilistic_independence_bounds 0) ⊞₂ O.Z.F γ (Finsupp.single 0 1)
  Z_satisfies_relation : ∀ L, proper_analytic_action_data L → witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) (q L) (digit_weighted_with_piecewise_gamma D η l j ϱ γ L)

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
