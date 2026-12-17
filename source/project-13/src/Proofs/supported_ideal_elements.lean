import Proofs.noether_normalization_weight
import Proofs.polynomial_vanishing_bounds

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

def hasse_deriv_condition {r n : ℕ} (S : Set (tree_node_tree_pullback_submodule (const_fin_fun r n))) : Prop :=
  ∀ v ∈ S, ∀ u : tree_node_tree_pullback_submodule (const_fin_fun r n), u.1.1 = v.1.1 → u.1.2 ≤ v.1.2 → u ∈ S

def ideal_has_nonzero_supported_element {K : Type} [Field K] {r n : ℕ} (J : Ideal (computable_with_exp_bound K (const_fin_fun r n)))
    (S : Set (tree_node_tree_pullback_submodule (const_fin_fun r n))) : Prop :=
  ∃ R ∈ J, R ≠ 0 ∧ R ∈ supported K S

def derivative_in_ideal_below_threshold (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}
    (q : Ideal (computable_with_exp_bound K (const_fin_fun r n))) (θ : ℝ)
    (F : computable_with_exp_bound K (const_fin_fun r n)) : Prop := ∀ I, degree_2 p 1 I ≤ θ → D p K I F ∈ q

def derivations_preserve_support : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (tree_node_tree_pullback_submodule (const_fin_fun r n))), hasse_deriv_condition S →
    ∀ I, ∀ F ∈ supported K S, D p K I F ∈ supported K S

def algebraic_embedding_coefficient_match_weighted_degree_support_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (tree_node_tree_pullback_submodule (const_fin_fun r n))), hasse_deriv_condition S →
    ∃ τ : computable_with_exp_bound K (const_fin_fun r n) →ₐ[K] MvPolynomial {v // v ∉ S} (computable_with_exp_bound K (const_fin_fun r n)),
      bounded_weight_substitution (fun v => p ^ v.1.2) (Function.Embedding.subtype (· ∉ S)) τ ∧
      ∀ Q β, (τ Q).coeff β = D p K (β.mapDomain Subtype.val) Q

def main_supported_element_existence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (r m : ℕ)
      (S : Set (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1))))
    (Q : computable_with_exp_bound K (const_fin_fun r (m + 1))) (c : ℝ) (γ δ e : ℕ), hasse_deriv_condition S → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ → 0 < δ → δ ≤ γ →
        γ + 1 ≤ e * δ →
    ideal_has_nonzero_supported_element (ideal_from_degree_bound p c Q) S → ∃ (ρ : ℕ) (R : computable_with_exp_bound K (const_fin_fun r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K S ∧
      R ∈ ideal_from_degree_bound p (c + δ) Q ^ ρ ∧ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * ρ : ℕ)

def derivative_transfer_ideal_membership_weighted_degree_support_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (computable_with_exp_bound K (const_fin_fun r n)))
      (Q R : computable_with_exp_bound K (const_fin_fun r n))
    (c δ : ℝ) (ρ : ℕ), 0 < ρ → ideal_from_degree_bound p (c + δ) Q ≤ q → R ∈ ideal_from_degree_bound p c Q ^ ρ → derivative_in_ideal_below_threshold p q (ρ * δ) R

def weight_product_support_property : Prop :=
  ∀ (σ A : Type) [CommRing A] [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A), ∀ a ∈ F.support,
      ∀ b ∈ G.support,
    (∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b) ∧
      ∃ c ∈ (F * G).support, weight w a + weight w b ≤ weight w c

def irreducible_factor_derivative_property : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (computable_with_exp_bound K (const_fin_fun r n)))
      (R : computable_with_exp_bound K (const_fin_fun r n)) (θ : ℝ),
    q.IsPrime → R ≠ 0 → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (p * θ) → derivative_in_ideal_below_threshold p q θ R →
    ∃ F, Irreducible F ∧ F ∣ R ∧ ∀ a ∈ F.support, derivative_in_ideal_below_threshold p q (degree_2 p 1 a / p) F

def irreducible_has_nonzero_derivative : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r n : ℕ)
      (F : computable_with_exp_bound K (const_fin_fun r n)),
    Irreducible F → ∃ v : tree_node_tree_pullback_submodule (const_fin_fun r n), v.1.2 = 0 ∧ D p K (single v 1) F ≠ 0

def supported_element_after_removing_variable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ)
    (S : Set (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)))) (y : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1))) (Q : computable_with_exp_bound K (const_fin_fun r (m + 1))) (c : ℝ)
    (γ δ e : ℕ),
    hasse_deriv_condition S → y.1.2 ≠ 0 → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p → ideal_has_nonzero_supported_element (ideal_from_degree_bound p c Q) S →
        ideal_has_nonzero_supported_element (ideal_from_degree_bound p (c + 2 * δ) Q) (S \ {y})

def supported_element_in_power_ideal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ)
      (Q : computable_with_exp_bound K (const_fin_fun r (m + 1)))
    (γ δ e : ℕ), Q ≠ 0 → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
        (r * m).factorial * e ^ (r * m) ≤ p →
    ∃ (ρ : ℕ) (R : computable_with_exp_bound K (const_fin_fun r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K {v | v.1.2 = 0} ∧
      R ∈ ideal_from_degree_bound p ((2 * (r * m) + 1) * δ) Q ^ ρ ∧
          R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (γ * (r * m).factorial * e ^ (r * m) * ρ : ℕ)

def derivative_decomposition_homogeneous : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ) (G : computable_with_exp_bound K (const_fin_fun r (m + 1)))
      (γ : ℝ), G ≠ 0 →
    G ∈ supported K {v | v.1.2 = 0} → G ∈ weight_eq_submodule p _ K 1 γ →
    ∃ (I : grid_index_type (const_fin_fun r (m + 1))) (h : MvPolynomial (Fin r) K) (δ : ℕ), degree_2 p 1 I ≤ r ∧ h ≠ 0 ∧
        h.IsHomogeneous δ ∧
      (δ : ℝ) ≤ γ ∧ map_stab p _ K h = D p K I G

def low_degree_vanishing_condition_weighted_degree_support : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m B : ℕ) (θ : ℝ)
      (R : computable_with_exp_bound K (const_fin_fun 1 (m + 1))), B < p →
    0 ≤ θ → R ∈ supported K {v | v.1.2 = 0} → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (B * θ) →
    (∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → R ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K ω) 1 θ) → R = 0

def lift_to_multivariate {d n : ℕ} (l : Fin d) (v : tree_node_tree_pullback_submodule (const_fin_fun 1 n)) : tree_node_tree_pullback_submodule (const_fin_fun d n) := ⟨(l, v.1.2), v.2⟩

def coefficient_extraction_linearity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d n : ℕ) (l : Fin d) (b : grid_index_type (const_fin_fun d n)),
    (∀ v ∈ b.support, v.1.1 ≠ l) → ∃ c : computable_with_exp_bound K (const_fin_fun d n) →ₗ[K] computable_with_exp_bound K (const_fin_fun 1 n),
      (∀ Q I, (c Q).coeff I = Q.coeff (b + Finsupp.mapDomain (lift_to_multivariate l) I)) ∧
      ∀ (Q : computable_with_exp_bound K (const_fin_fun d n)) (z : ℤ), c (sqrt_eight_lambda_eta _ K (int_to_witt_vector p K (Pi.single l z)) Q) =
          sqrt_eight_lambda_eta _ K (int_to_witt_vector p K fun _ => z) (c Q)

def algebraically_closed_field_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
    homogeneous_factor_existence p K

def pow_implication_weighted_degree_support_2 : Prop := ideal_power_membership_weighted_degree_support → algebraic_embedding_coefficient_match_weighted_degree_support_2 → main_supported_element_existence
def weight_product_support_bounds_implies_irreducible_factor_derivation : Prop := weight_product_support_property → irreducible_factor_derivative_property
def main_implication_chain_weighted_degree_support_2 : Prop := derivations_preserve_support → divisor_support_preservation_weighted_degree_support_3 → coprime_support_elimination_weighted_degree_support_2 → weight_product_support_property →
    main_supported_element_existence →
  derivative_transfer_ideal_membership_weighted_degree_support_2 → irreducible_factor_derivative_property → irreducible_has_nonzero_derivative → supported_element_after_removing_variable
def main_to_final_step_weighted_degree_support_2 : Prop := main_supported_element_existence → supported_element_after_removing_variable → supported_element_in_power_ideal
def low_degree_case : Prop := supported_element_in_power_ideal → derivative_transfer_ideal_membership_weighted_degree_support_2 → low_degree_vanishing_condition_weighted_degree_support → unique_polynomial_property 1
def degree_induction_step : Prop := coefficient_extraction_linearity → unique_polynomial_property 1 → ∀ d, unique_polynomial_property d
def all_degree_implies_main_result_weighted_degree_support_2 : Prop := (∀ d, unique_polynomial_property d) → generalized_unique_polynomial bound_d_n_M
def low_degree_to_alg_closed_weighted_degree_support_2 : Prop := supported_element_in_power_ideal → ideal_power_factorization → derivative_decomposition_homogeneous → algebraically_closed_field_condition
def alg_closed_implies_el_weighted_degree_support : Prop := algebraically_closed_field_condition → resultant_weight_bound
def homogeneous_component_existence_implies_main_conjecture : Prop := resultant_weight_bound → real_quadratic_bound
def cc_implies_final_weighted_degree_support_2 : Prop := real_quadratic_bound → uniform_bound_holds_bounded_height_framework E.witt_approximation_core.final_param E.witt_approximation_core.four_power_bound_at_base bound_l

theorem main_theorem_weighted_degree_support_3 (dep : noether_normalization_property) (alg_closed_filtration_parametrization : submodule_decomposition_property) (rem : unique_reduced_form_mod_ideal_weighted_degree_support_3)
    (wt : multivariate_weyl_mod_p_weighted_degree_support_3)
    (dvd : divisor_support_preservation_weighted_degree_support_3) (two : coprime_support_elimination_weighted_degree_support_2) (mon : main_implication_chain_one_weighted_degree_support) (det : main_implication_chain_weighted_degree_support_4)
    (red : bound_and_degree_monotonicity)
    (sigma_is_unit : ideal_power_implies_weight_descent_weighted_degree_support_2) (shift_deriv : derivations_preserve_support) (coefficient_match : algebraic_embedding_coefficient_match_weighted_degree_support_2) (pow : pow_implication_weighted_degree_support_2)
    (h_ideal_membership_3 : derivative_transfer_ideal_membership_weighted_degree_support_2)
    (ext : weight_product_support_property) (h_irreducible_factor : weight_product_support_bounds_implies_irreducible_factor_derivation) (noetherian_implies_factorization_opaque : irreducible_has_nonzero_derivative) (h_combined_implication : main_implication_chain_weighted_degree_support_2)
    (zero_set_of_polynomial_number_theoretic_transfer : main_to_final_step_weighted_degree_support_2)
    (low : derivative_decomposition_homogeneous) (binomial_gap_polynomial : low_degree_vanishing_condition_weighted_degree_support) (matrix_product_identity_implication : coefficient_extraction_linearity) (g₁ : low_degree_case) (weighted_distance : degree_induction_step)
    (span_implies_adjoin : all_degree_implies_main_result_weighted_degree_support_2)
    (e_map_i_idempotent : low_degree_to_alg_closed_weighted_degree_support_2) (el : alg_closed_implies_el_weighted_degree_support) (cc : homogeneous_component_existence_implies_main_conjecture) (option_indexed_sequence : cc_implies_final_weighted_degree_support_2) :
    generalized_unique_polynomial bound_d_n_M ∧ resultant_weight_bound ∧ real_quadratic_bound ∧ uniform_bound_holds_bounded_height_framework E.witt_approximation_core.final_param E.witt_approximation_core.four_power_bound_at_base bound_l ∧ ∀ d,
        unique_polynomial_property d :=
  have hp := pow (det rem wt dvd (mon dep alg_closed_filtration_parametrization)) coefficient_match
  have hz := zero_set_of_polynomial_number_theoretic_transfer hp (h_combined_implication shift_deriv dvd two ext hp h_ideal_membership_3 (h_irreducible_factor ext) noetherian_implies_factorization_opaque)
  have he := el (e_map_i_idempotent hz (sigma_is_unit (red dep alg_closed_filtration_parametrization)) low)
  ⟨span_implies_adjoin (weighted_distance matrix_product_identity_implication (g₁ hz h_ideal_membership_3 binomial_gap_polynomial)), he, cc he, option_indexed_sequence (cc he), weighted_distance matrix_product_identity_implication (g₁ hz h_ideal_membership_3 binomial_gap_polynomial)⟩

end bounded_height_framework.weighted_degree_support
