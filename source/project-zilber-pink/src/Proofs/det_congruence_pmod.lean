import Proofs.vandermonde_row_invariance

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def det_eq_specialization : Prop := p_adic_reconstruction_prop → universally_quantified_predicate fun {p} _ _ {_} _ S U lam m => ∀ R : structure_data_witt_vector_fundamentals S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod (p ^ (m + 1))) a, proper_analytic_action_data (fun ω α => E α ω) →
    build_multilinear_map_from_structure R E 1 a = S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (m + 1) E a

def witt_vector_coeff : Prop := universally_quantified_predicate fun {p} _ _ {_} _ S U lam m => ∀ R : structure_data_witt_vector_fundamentals S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → saturation_set → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (witt_vector_over_Zp p)) a, proper_analytic_action_data (fun ω α => Z α ω) → matrix_factorization_of_submodule w →
    (∀ α l, (p : witt_vector_over_Zp p) ^ (m + 1) ∣ w α l - w' α l) → build_multilinear_map_from_structure R Z w a = build_multilinear_map_from_structure R Z w' a

def det_scalar_compatibility : Prop := p_adic_reconstruction_prop → line_action_compatibility_prop → universally_quantified_predicate fun {p} _ _ {_} _ S U lam m => ∀ R : structure_data_witt_vector_fundamentals S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → saturation_set → ZMod (p ^ (m + 1))) (w : Matrix σ A (witt_vector_over_Zp p)) a
    (g : exists_renaming_subgroup), proper_analytic_action_data (fun ω α => Z α ω) → matrix_factorization_of_submodule w → g • build_multilinear_map_from_structure R Z w a = build_multilinear_map_from_structure R (fun α => loc_action g (Z α)) w a

def det_matrix_product_rule : Prop := p_adic_reconstruction_prop → line_action_compatibility_prop → unipotent_linear_equiv → universally_quantified_predicate fun {p} _ _ {_} _ S U lam m =>
  ∀ R : structure_data_witt_vector_fundamentals S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → saturation_set → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (witt_vector_over_Zp p)) a, proper_analytic_action_data (fun ω α => Z α ω) →
    proper_analytic_action_data (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → matrix_factorization_of_submodule w →
    build_multilinear_map_from_structure R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      build_multilinear_map_from_structure R Z (w * L.map (Int.cast : ℤ → witt_vector_over_Zp p)) a

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
