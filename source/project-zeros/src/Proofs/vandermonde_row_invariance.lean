module

public import Proofs.witt_vector_multilinear_map
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open spectral_character_approximation.witt_vector_p_adic_framework entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def existence_implication_prop : Prop := (forall_prime_ne_two_predicate fun X => Nonempty (witt_vector_line_structure X)) →
  universally_quantified_predicate fun S U lam m => Nonempty (structure_data_witt_vector_fundamentals S U lam m)

def p_adic_reconstruction_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A] [DecidableEq A]
  (Z : A → product_finite_type → ZMod (p ^ (m + 1))), uniform_random_variable (fun ω α => Z α ω) →
    ∀ k, loc_action (equivariant_homomorphism_construction m Z) (teichmuller_rep_eval (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds (decode_node A k) : finsupp_zmod_p_pow p m)) = Z k

def line_action_compatibility_prop : Prop := universally_quantified_predicate fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : structure_data_witt_vector_fundamentals S U lam m) (h h' : exists_renaming_subgroup) (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) (j : ℕ), v 0 = 0 → v.witt_vector_is_unit_coeff → j ≤ m + 1 →
    g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 → cyclic_permutation g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → loc_action h' (teichmuller_rep_eval (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) =
      loc_action h (teichmuller_rep_eval (Function.Embedding.refl ℕ) (g.1 (single_finsupp_probabilistic_independence_bounds l)))) →
    h' • transported_element R.hφ (R.Λ.line v j) = h • transported_element R.hφ (R.Λ.line (witt_vector_group_action g v) j)

def group_action_laws : Prop := line_bundle_action_property_algebraic_number_theory_minkowski → line_action_compatibility_prop

def unipotent_linear_equiv : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] (Z : A' → product_finite_type → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), uniform_random_variable (fun ω α => Z α ω) →
    uniform_random_variable (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : transfer_structure_congruence p m, g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 ∧ cyclic_permutation g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds (decode_node A' β) : finsupp_zmod_p_pow p m)

def row_operation_invariance : Prop := universally_quantified_predicate fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → uniform_random_variable (fun ω α => E α ω) →
    (∀ k, tag_of (fun j => a (α, j)) (k + i) ≤ tag_of (fun j => a (γ, j)) k) →
    S.truncation_defect (combined_subspace U) (m + 1) (Function.update E α fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.truncation_defect (combined_subspace U) (m + 1) E a

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
