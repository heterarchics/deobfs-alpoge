module

public import Proofs.vandermonde_row_invariance
public import Proofs.dense_subring_character_sum
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.measurable_function_basics

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open spectral_character_approximation.witt_vector_p_adic_framework entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

def def_witt_vector_rep {S : zeta_measure_structure D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : structure_data_witt_vector_fundamentals S U lam m) (h : exists_renaming_subgroup) (g : transfer_structure_congruence p m) (a : ℕ) :
    filtration_pair W.M :=
  filtration_pair.map (R.hφ.comp (W.log_bound_invariant h)) (filtration_pair.map (R.X.act.hom_is_group_hom g) (R.X.coordinate_cell a))

def finsupp_support_smul : Prop := universally_quantified_predicate fun {p} _ _ {_} _ S U lam m => ∀ R : structure_data_witt_vector_fundamentals S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ (m + 1))) (h : exists_renaming_subgroup) (g : transfer_structure_congruence p m) (l : A),
    uniform_random_variable (fun ω α => Z α ω) → g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 → cyclic_permutation g (hyp 1 0) = hyp 1 0 →
    (∀ k, loc_action h (teichmuller_rep_eval (Function.Embedding.refl ℕ) (g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)))) = Z k) →
    ∀ a, (def_witt_vector_rep R h g (decode_node A l)).good_matrix_predicate (S.truncation_defect (combined_subspace U) (m + 1) Z a)

def verschiebung_condition : Prop := p_adic_reconstruction_prop → line_action_compatibility_prop → universally_quantified_predicate fun {p} _ _ {_} _ S U lam m => ∀ R : structure_data_witt_vector_fundamentals S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ (m + 1))) (h : exists_renaming_subgroup) (g : transfer_structure_congruence p m) (l : A),
    uniform_random_variable (fun ω α => Z α ω) → g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 → cyclic_permutation g (hyp 1 0) = hyp 1 0 →
    (∀ k, loc_action h (teichmuller_rep_eval (Function.Embedding.refl ℕ) (g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (witt_vector_over_Zp p)) a (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ), matrix_linear_independent w →
      cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub ((def_witt_vector_rep R h g (decode_node A l)).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) • build_multilinear_map_from_structure R Z w a)
        (build_multilinear_map_from_structure R Z (teichmuller_column_update_algebraic_number_theory_minkowski_2 l t w) a)

def scaling_embedding_opaque : Prop := p_adic_reconstruction_prop → line_action_compatibility_prop → finsupp_support_smul → verschiebung_condition → hyp_one_meet_low → character_sum_invariance →
  universally_quantified_predicate fun {p} _ _ {_} _ S U lam m => ∀ R : structure_data_witt_vector_fundamentals S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z Z' : A → product_finite_type → ZMod (p ^ (m + 1))),
    uniform_random_variable (fun ω α => Z α ω) → uniform_random_variable (fun ω α => Z' α ω) → ∃ V : B → product_finite_type → ZMod (p ^ (m + 1)),
      uniform_random_variable (fun ω α => Sum.elim Z V α ω) ∧ uniform_random_variable (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, norm_compatibility_condition (S.truncation_defect (combined_subspace U) (m + 1)) (build_multilinear_map_from_structure R) (Sum.elim Z V) (.inr b) N ∧
        norm_compatibility_condition (S.truncation_defect (combined_subspace U) (m + 1)) (build_multilinear_map_from_structure R) (Sum.elim Z' V) (.inr b) N

def dft_shift_operator : Prop := p_adic_reconstruction_prop → line_action_compatibility_prop → finsupp_support_smul → verschiebung_condition → hyp_one_meet_low → character_sum_invariance →
  universally_quantified_predicate fun {p} _ _ {_} _ S U lam m => ∀ R : structure_data_witt_vector_fundamentals S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A) (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, norm_compatibility_condition (S.truncation_defect (combined_subspace U) (m + 1)) (build_multilinear_map_from_structure R)
        (Function.update (fun k => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (i k) : finsupp_zmod_p_pow p m)) l (teichmuller_rep_eval ι (∑ k, c k • single_finsupp_probabilistic_independence_bounds (i k) : finsupp_zmod_p_pow p m))) l N ∧
      N.up = S.modular_filter_def (combined_subspace U) lam ι (q0_pow_2b_minus_1 (∑ k, c k • single_finsupp_probabilistic_independence_bounds (i k) : finsupp_zmod_p_pow p m)) ∧
      N.eval_composed_with_w_nonzero = S.modular_filter_def (combined_subspace U) lam ι (hyp (1 : transfer_structure_congruence p m) (i l))

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
