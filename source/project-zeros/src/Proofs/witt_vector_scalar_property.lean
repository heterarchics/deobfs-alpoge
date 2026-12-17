module

public import Proofs.witt_vector_teichmuller_axioms
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.probabilistic_independence

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space spectral_character_approximation.witt_vector_p_adic_framework

def elementary_matrix_witt_vector : Prop := p_adic_separation_and_convergence → unit_det_p_adic_equality → teichmuller_diagonal_matrix → zeta_xi_predicate_quantifier fun {p} _ _ _ {n} ζ ξ _ =>
  transport_condition ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
    (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), α ≠ γ → uniform_random_variable (fun ω α => E α ω) → (∀ m, tag_of (fun j => a (α, j)) (m + i) ≤ tag_of (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (witt_vector_over_Zp p)).updateRow α
      (Pi.single α (1 : witt_vector_over_Zp p) + ((p : witt_vector_over_Zp p) ^ i * WittVector.teichmuller p t) • (Pi.single γ (1 : witt_vector_over_Zp p) : σ → witt_vector_over_Zp p)))
      a = ζ E a

def diagonal_matrix_scalar_property : Prop := p_adic_separation_and_convergence → witt_vector_congruence_property → valuation_eq_restriction_det → analytic_bounds_and_unit_det → unit_det_p_adic_equality → teichmuller_diagonal_matrix → elementary_matrix_witt_vector →
  zeta_xi_predicate_quantifier fun {p} _ _ _ {n} ζ ξ _ => transport_condition ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a (u : σ → witt_vector_over_Zp p),
    uniform_random_variable (fun ω α => E α ω) → (∀ α, (p : witt_vector_over_Zp p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
