import Proofs.witt_vector_frobenius_7

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework_2.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def hyp_one_meet_low : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (D : dense_data_structure W) (S : graded_system D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ), IsOpen U → U ⊆ support_interval p → density_condition_good_points_density p (norm_tuple U) lam →
    S.shifted_embedding_minus (norm_tuple U) lam ι (hyp (1 : transfer_structure_congruence p m) l) =
        S.co (norm_tuple U) lam (m + 1) (G_composition ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) ⊞₂ lam • probabilistic_independence_bounds.indexed_module_construction W {combined_selection p m ι l} ∧
      probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι l} (S.shifted_embedding_minus (norm_tuple U) lam ι (hyp (1 : transfer_structure_congruence p m) l))

def character_sum_invariance : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n)
  (ξ : encoding_function_type W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n)) (l : A) (N : filtration_pair W.M) (h : exists_renaming_subgroup),
    proper_analytic_action_data (fun ω α => Z α ω) → (∀ a, h • ζ Z a = ζ (fun α => loc_rename h (Z α)) a) →
    (∀ {σ : Type} [Fintype σ] (w : Matrix σ A (witt_vector_over_Zp p)) a, matrix_submodule_retraction w →
      h • ξ Z w a = ξ (fun α => loc_rename h (Z α)) w a) →
    norm_compatibility_condition ζ ξ Z l N → norm_compatibility_condition ζ ξ (fun α => loc_rename h (Z α)) l (filtration_pair.map (W.log_bound_invariant h) N)

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle
