import Proofs.witt_vector_fundamentals_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def existence_implication_prop : Prop := (forall_prime_ne_two_predicate fun X => Nonempty (witt_vector_line_structure X)) →
  universally_quantified_predicate fun S U lam m => Nonempty (structure_data_witt_vector_fundamentals S U lam m)

def p_adic_reconstruction_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A] [DecidableEq A]
  (Z : A → saturation_set → ZMod (p ^ (m + 1))), proper_analytic_action_data (fun ω α => Z α ω) →
    ∀ k, loc_action (module_action_property m Z) (theta_specialization (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds (decode_node A k) : localization_at_prime_derivation_existence_localization p m)) = Z k

def line_action_compatibility_prop : Prop := universally_quantified_predicate fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : structure_data_witt_vector_fundamentals S U lam m) (h h' : exists_renaming_subgroup) (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) (j : ℕ), v 0 = 0 → v.witt_vector_is_unit_coeff → j ≤ m + 1 →
    g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 → map_submodule_by_linear g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → loc_action h' (theta_specialization (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) =
      loc_action h (theta_specialization (Function.Embedding.refl ℕ) (g.1 (single_finsupp_probabilistic_independence_bounds l)))) →
    h' • transported_element R.hφ (R.Λ.line v j) = h • transported_element R.hφ (R.Λ.line (witt_vector_group_action g v) j)

def group_action_laws : Prop := line_bundle_action_property_algebraic_number_theory_minkowski → line_action_compatibility_prop

def unipotent_linear_equiv : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] (Z : A' → saturation_set → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), proper_analytic_action_data (fun ω α => Z α ω) →
    proper_analytic_action_data (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : transfer_structure_congruence p m, g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 ∧ map_submodule_by_linear g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds (decode_node A' β) : localization_at_prime_derivation_existence_localization p m)

def row_operation_invariance : Prop := universally_quantified_predicate fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → proper_analytic_action_data (fun ω α => E α ω) →
    (∀ k, tag_of (fun j => a (α, j)) (k + i) ≤ tag_of (fun j => a (γ, j)) k) →
    S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (m + 1) (Function.update E α fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (m + 1) E a

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
