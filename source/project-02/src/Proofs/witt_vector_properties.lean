import Proofs.witt_vector_encoding

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.regularity_lift_condition
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

def witt_vector_congruence_property : Prop := p_adic_separation_and_convergence → zeta_xi_predicate_quantifier fun _ ξ _ => transport_condition ξ → additivity_property_witt_vector_teichmuller_main_properties ξ ∧ scalar_mul_property ξ

def analytic_bounds_and_unit_det : Prop := p_adic_separation_and_convergence → zeta_xi_predicate_quantifier fun _ ξ κ => transport_condition ξ → bilinear_form_property_witt_vector_teichmuller_main_properties ξ κ

def active_vertex_implies_extending_reduced_basis : Prop := p_adic_separation_and_convergence → zeta_xi_predicate_quantifier fun _ ξ _ => transport_condition ξ → submatrix_compatibility_property ξ

def uniform_to_system : Prop := p_adic_separation_and_convergence → zeta_xi_predicate_quantifier fun _ ξ _ => transport_condition ξ → gaussian_integral_characterization ξ

def unit_det_p_adic_equality : Prop := p_adic_separation_and_convergence → zeta_xi_predicate_quantifier fun {p} _ _ _ {n} ζ ξ _ => transport_condition ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (witt_vector_over_Zp p)) (a : σ × Fin n → ℝ≥0), IsUnit M.det →
    (∀ E : σ → product_finite_type → ZMod (p ^ n), uniform_random_variable (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)),
      uniform_random_variable (fun ω α => Z α ω) → base_change_fiber_data w → ξ Z (M * w) a = ξ Z w a

def teichmuller_diagonal_matrix : Prop := p_adic_separation_and_convergence → zeta_xi_predicate_quantifier fun {p} _ _ _ {n} ζ ξ _ => transport_condition ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a (t : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ),
    uniform_random_variable (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α => WittVector.teichmuller p (t α : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) a = ζ E a

def witt_vector_diagonal_congruent_one : Prop := p_adic_separation_and_convergence → zeta_xi_predicate_quantifier fun {p} _ _ _ {n} ζ ξ _ => transport_condition ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a (u : σ → witt_vector_over_Zp p),
    uniform_random_variable (fun ω α => E α ω) → (∀ α, (p : witt_vector_over_Zp p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

def prop_full_chain_to : Prop := p_adic_separation_and_convergence → unit_det_p_adic_equality → teichmuller_diagonal_matrix → witt_vector_diagonal_congruent_one →
  zeta_xi_predicate_quantifier fun _ ξ _ => transport_condition ξ → unit_row_scaling_property ξ

def elementary_matrix_witt : Prop := p_adic_separation_and_convergence → zeta_xi_predicate_quantifier fun {p} _ _ _ {n} ζ ξ _ => transport_condition ξ → unit_row_scaling_property ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a (α γ : σ) (i : ℕ) (χ : witt_vector_over_Zp p), α ≠ γ →
    uniform_random_variable (fun ω α => E α ω) → (∀ m, tag_of (fun j => a (α, j)) (m + i) ≤ tag_of (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (witt_vector_over_Zp p)).updateRow α (Pi.single α (1 : witt_vector_over_Zp p) + ((p : witt_vector_over_Zp p) ^ i * χ) • (Pi.single γ (1 : witt_vector_over_Zp p) : σ → witt_vector_over_Zp p))) a = ζ E a

def elementary_row_addition : Prop := p_adic_separation_and_convergence → unit_det_p_adic_equality → elementary_matrix_witt → zeta_xi_predicate_quantifier fun _ ξ _ => transport_condition ξ → unit_row_scaling_property ξ →
  row_operation_property ξ

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.regularity_lift_condition
