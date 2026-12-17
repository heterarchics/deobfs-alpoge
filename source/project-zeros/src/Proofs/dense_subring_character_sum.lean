module

public import Proofs.witt_vector_frobenius
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.dense_module_construction
public import Proofs.convex_cone_partial_sums
public import Proofs.measurable_function_basics

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open spectral_character_approximation.witt_vector_p_adic_framework entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def hyp_one_meet_low : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (D : dense_data_structure W) (S : zeta_measure_structure D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ), IsOpen U → U ⊆ open_interval_one_to_p p → valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam →
    S.modular_filter_def (combined_subspace U) lam ι (hyp (1 : transfer_structure_congruence p m) l) =
        S.co (combined_subspace U) lam (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) ⊞₂ lam • probabilistic_independence_bounds.indexed_module_construction W {combined_selection p m ι l} ∧
      probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι l} (S.modular_filter_def (combined_subspace U) lam ι (hyp (1 : transfer_structure_congruence p m) l))

def character_sum_invariance : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n)
  (ξ : encoding_function_type W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n)) (l : A) (N : filtration_pair W.M) (h : exists_renaming_subgroup),
    uniform_random_variable (fun ω α => Z α ω) → (∀ a, h • ζ Z a = ζ (fun α => loc_action h (Z α)) a) →
    (∀ {σ : Type} [Fintype σ] (w : Matrix σ A (witt_vector_over_Zp p)) a, matrix_linear_independent w →
      h • ξ Z w a = ξ (fun α => loc_action h (Z α)) w a) →
    norm_compatibility_condition ζ ξ Z l N → norm_compatibility_condition ζ ξ (fun α => loc_action h (Z α)) l (filtration_pair.map (W.log_bound_invariant h) N)

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
