import Proofs.vandermonde_row_invariance
import Proofs.dense_subring_character

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

def def_witt_vector_rep {S : zeta_measure_structure D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : structure_data_witt_vector_fundamentals S U lam m) (h : exists_renaming_subgroup) (g : transfer_structure_congruence p m) (a : ℕ) :
    filtration_pair W.M :=
  filtration_pair.map (R.hφ.comp (W.log_bound_invariant h)) (filtration_pair.map (R.X.act.hom_is_group_hom g) (R.X.coordinate_cell a))

def finsupp_support_smul : Prop := universally_quantified_predicate fun {p} _ _ {_} _ S U lam m => ∀ R : structure_data_witt_vector_fundamentals S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → saturation_set → ZMod (p ^ (m + 1))) (h : exists_renaming_subgroup) (g : transfer_structure_congruence p m) (l : A),
    proper_analytic_action_data (fun ω α => Z α ω) → g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 → map_submodule_by_linear g (hyp 1 0) = hyp 1 0 →
    (∀ k, loc_action h (theta_specialization (Function.Embedding.refl ℕ) (g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)))) = Z k) →
    ∀ a, (def_witt_vector_rep R h g (decode_node A l)).good_matrix_predicate (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (m + 1) Z a)

def verschiebung_condition : Prop := p_adic_reconstruction_prop → line_action_compatibility_prop → universally_quantified_predicate fun {p} _ _ {_} _ S U lam m => ∀ R : structure_data_witt_vector_fundamentals S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → saturation_set → ZMod (p ^ (m + 1))) (h : exists_renaming_subgroup) (g : transfer_structure_congruence p m) (l : A),
    proper_analytic_action_data (fun ω α => Z α ω) → g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 → map_submodule_by_linear g (hyp 1 0) = hyp 1 0 →
    (∀ k, loc_action h (theta_specialization (Function.Embedding.refl ℕ) (g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (witt_vector_over_Zp p)) a (t : (positive_valuation_set p)ˣ), matrix_factorization_of_submodule w →
      cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub ((def_witt_vector_rep R h g (decode_node A l)).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) • build_multilinear_map_from_structure R Z w a)
        (build_multilinear_map_from_structure R Z (teichmuller_column_update_algebraic_number_theory_minkowski_2 l t w) a)

def scaling_embedding_opaque : Prop := p_adic_reconstruction_prop → line_action_compatibility_prop → finsupp_support_smul → verschiebung_condition → hyp_one_meet_low → character_sum_invariance →
  universally_quantified_predicate fun {p} _ _ {_} _ S U lam m => ∀ R : structure_data_witt_vector_fundamentals S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z Z' : A → saturation_set → ZMod (p ^ (m + 1))),
    proper_analytic_action_data (fun ω α => Z α ω) → proper_analytic_action_data (fun ω α => Z' α ω) → ∃ V : B → saturation_set → ZMod (p ^ (m + 1)),
      proper_analytic_action_data (fun ω α => Sum.elim Z V α ω) ∧ proper_analytic_action_data (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, norm_compatibility_condition (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (m + 1)) (build_multilinear_map_from_structure R) (Sum.elim Z V) (.inr b) N ∧
        norm_compatibility_condition (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (m + 1)) (build_multilinear_map_from_structure R) (Sum.elim Z' V) (.inr b) N

def dft_shift_operator : Prop := p_adic_reconstruction_prop → line_action_compatibility_prop → finsupp_support_smul → verschiebung_condition → hyp_one_meet_low → character_sum_invariance →
  universally_quantified_predicate fun {p} _ _ {_} _ S U lam m => ∀ R : structure_data_witt_vector_fundamentals S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A) (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, norm_compatibility_condition (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (m + 1)) (build_multilinear_map_from_structure R)
        (Function.update (fun k => theta_specialization ι (single_finsupp_probabilistic_independence_bounds (i k) : localization_at_prime_derivation_existence_localization p m)) l (theta_specialization ι (∑ k, c k • single_finsupp_probabilistic_independence_bounds (i k) : localization_at_prime_derivation_existence_localization p m))) l N ∧
      N.up = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (∑ k, c k • single_finsupp_probabilistic_independence_bounds (i k) : localization_at_prime_derivation_existence_localization p m)) ∧
      N.bounded_of_succ = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) (i l))

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
