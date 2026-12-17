module

public import Proofs.probabilistic_independence_extension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : reduction_structure_residue_map_module_structure W j}

structure valuation_lift_structure.Lift (O : valuation_lift_structure D η l G) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (q : reduction_structure_residue_map_module_structure W (j + 1)) : Prop where
  invariant_extends_to_all_levels : measurable_bdd_above_condition p γ
  Z_equiv : eqv_and_measurable_structure q
  le : Le q fun E => ϱ • kernel_quotient_path_construction W E
  inner_prod_lift : ∀ L, uniform_random_variable L → inner_product_form (q L) (G.up (j + 1) L) = ϱ * (j * eval_option_pl_u η)
  A_is_normal : O.A_is_normal (q (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0))) = ϱ • O.G' (single_finsupp_probabilistic_independence_bounds 0) ⊞₂ O.Z.F γ (Finsupp.single 0 1)
  of_target : ∀ L, uniform_random_variable L → witt_congruence_pair (taylor_expand_map W (j + 1) L) (q L) (sup_value D η l j ϱ γ L)

end entropy_decomposition_determinant.probabilistic_independence_bounds
