import Proofs.weighted_normal_form
import Proofs.homogeneous_vanishing_bounds

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

def hasse_deriv_lift_condition {r n : ℕ} (S : Set (tree_node_tree_pullback_submodule (const_fin_fun r n))) : Prop :=
  ∀ v ∈ S, ∀ u : tree_node_tree_pullback_submodule (const_fin_fun r n), u.1.1 = v.1.1 → u.1.2 ≤ v.1.2 → u ∈ S

def ideal_supported_on_set {K : Type} [Field K] {r n : ℕ} (J : Ideal (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n))) (S : Set (tree_node_tree_pullback_submodule (const_fin_fun r n))) : Prop :=
  ∃ R ∈ J, R ≠ 0 ∧ R ∈ supported K S

def derivation_membership_criterion_weighted_degree_support (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} (q : Ideal (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n))) (θ : ℝ)
    (F : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n)) : Prop := ∀ I, degree_2 p 1 I ≤ θ → D p K I F ∈ q

def derivations_preserve_support : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (tree_node_tree_pullback_submodule (const_fin_fun r n))), hasse_deriv_lift_condition S →
    ∀ I, ∀ F ∈ supported K S, D p K I F ∈ supported K S

def algebraic_embedding_coefficient_match_weighted_degree_support_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (tree_node_tree_pullback_submodule (const_fin_fun r n))), hasse_deriv_lift_condition S →
    ∃ τ : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n) →ₐ[K] MvPolynomial {v // v ∉ S} (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n)),
      algebra_map_weight_structure (fun v => p ^ v.1.2) (Function.Embedding.subtype (· ∉ S)) τ ∧
      ∀ Q β, (τ Q).coeff β = D p K (β.mapDomain Subtype.val) Q

def existence_power_in_ideal_with_support : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (r m : ℕ) (S : Set (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1))))
    (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r (m + 1))) (c : ℝ) (γ δ e : ℕ), hasse_deriv_lift_condition S → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    ideal_supported_on_set (ideal_from_bounded_degree_elements p c Q) S → ∃ (ρ : ℕ) (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K S ∧
      R ∈ ideal_from_bounded_degree_elements p (c + δ) Q ^ ρ ∧ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * ρ : ℕ)

def ideal_membership_via_power : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n))) (Q R : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n))
    (c δ : ℝ) (ρ : ℕ), 0 < ρ → ideal_from_bounded_degree_elements p (c + δ) Q ≤ q → R ∈ ideal_from_bounded_degree_elements p c Q ^ ρ → derivation_membership_criterion_weighted_degree_support p q (ρ * δ) R

def weight_product_support_bounds_weighted_degree_support_2 : Prop :=
  ∀ (σ A : Type) [CommRing A] [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A), ∀ a ∈ F.support, ∀ b ∈ G.support,
    (∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b) ∧
      ∃ c ∈ (F * G).support, weight w a + weight w b ≤ weight w c

def irreducible_factor_derivation_property : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n))) (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n)) (θ : ℝ),
    q.IsPrime → R ≠ 0 → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (p * θ) → derivation_membership_criterion_weighted_degree_support p q θ R →
    ∃ F, Irreducible F ∧ F ∣ R ∧ ∀ a ∈ F.support, derivation_membership_criterion_weighted_degree_support p q (degree_2 p 1 a / p) F

def nonvanishing_derivative_of_irreducible : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r n : ℕ) (F : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n)),
    Irreducible F → ∃ v : tree_node_tree_pullback_submodule (const_fin_fun r n), v.1.2 = 0 ∧ D p K (single v 1) F ≠ 0

def ideal_supported_on_complement_minus_point : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ)
    (S : Set (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)))) (y : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1))) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r (m + 1))) (c : ℝ) (γ δ e : ℕ),
    hasse_deriv_lift_condition S → y.1.2 ≠ 0 → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p → ideal_supported_on_set (ideal_from_bounded_degree_elements p c Q) S → ideal_supported_on_set (ideal_from_bounded_degree_elements p (c + 2 * δ) Q) (S \ {y})

def existence_supported_power_in_degree_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r (m + 1)))
    (γ δ e : ℕ), Q ≠ 0 → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ → (r * m).factorial * e ^ (r * m) ≤ p →
    ∃ (ρ : ℕ) (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K {v | v.1.2 = 0} ∧
      R ∈ ideal_from_bounded_degree_elements p ((2 * (r * m) + 1) * δ) Q ^ ρ ∧ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (γ * (r * m).factorial * e ^ (r * m) * ρ : ℕ)

def homogeneous_polynomial_from_derivation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ) (G : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r (m + 1))) (γ : ℝ), G ≠ 0 →
    G ∈ supported K {v | v.1.2 = 0} → G ∈ weight_eq_submodule p _ K 1 γ →
    ∃ (I : spanning_communicator_condition (const_fin_fun r (m + 1))) (h : MvPolynomial (Fin r) K) (δ : ℕ), degree_2 p 1 I ≤ r ∧ h ≠ 0 ∧ h.IsHomogeneous δ ∧
      (δ : ℝ) ≤ γ ∧ conjugate_tau p _ K h = D p K I G

def support_vanishing_implies_zero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m B : ℕ) (θ : ℝ) (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 1 (m + 1))), B < p →
    0 ≤ θ → R ∈ supported K {v | v.1.2 = 0} → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (B * θ) →
    (∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → R ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K ω) 1 θ) → R = 0

def lift_to_multivariate {d n : ℕ} (l : Fin d) (v : tree_node_tree_pullback_submodule (const_fin_fun 1 n)) : tree_node_tree_pullback_submodule (const_fin_fun d n) := ⟨(l, v.1.2), v.2⟩

def coefficient_extraction_linear_map : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d n : ℕ) (l : Fin d) (b : spanning_communicator_condition (const_fin_fun d n)),
    (∀ v ∈ b.support, v.1.1 ≠ l) → ∃ c : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun d n) →ₗ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 1 n),
      (∀ Q I, (c Q).coeff I = Q.coeff (b + Finsupp.mapDomain (lift_to_multivariate l) I)) ∧
      ∀ (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun d n)) (z : ℤ), c (transpose_2 _ K (int_to_witt_vector p K (Pi.single l z)) Q) = transpose_2 _ K (int_to_witt_vector p K fun _ => z) (c Q)

def alg_closed_main_property : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p], homogeneous_component_existence_p_K p K

def pow_implication_weighted_degree_support_2 : Prop := variable_change_weight_bound → algebraic_embedding_coefficient_match_weighted_degree_support_2 → existence_power_in_ideal_with_support
def weight_product_support_bounds_implies_irreducible_factor_derivation : Prop := weight_product_support_bounds_weighted_degree_support_2 → irreducible_factor_derivation_property
def combined_hypotheses_implication_weighted_degree_support : Prop := derivations_preserve_support → divisor_support_preservation_weighted_degree_support_2 → coprime_support_elimination_weighted_degree_support_2 → weight_product_support_bounds_weighted_degree_support_2 → existence_power_in_ideal_with_support →
  ideal_membership_via_power → irreducible_factor_derivation_property → nonvanishing_derivative_of_irreducible → ideal_supported_on_complement_minus_point
def main_to_final_step_weighted_degree_support_2 : Prop := existence_power_in_ideal_with_support → ideal_supported_on_complement_minus_point → existence_supported_power_in_degree_bound
def low_degree_case : Prop := existence_supported_power_in_degree_bound → ideal_membership_via_power → support_vanishing_implies_zero → auxiliary_vanishing_condition_d 1
def degree_induction_step : Prop := coefficient_extraction_linear_map → auxiliary_vanishing_condition_d 1 → ∀ d, auxiliary_vanishing_condition_d d
def lift_preserves_prop_i_bounded_complexity_framework_2 : Prop := (∀ d, auxiliary_vanishing_condition_d d) → auxiliary_vanishing_condition_B bound_d_n_M
def low_degree_to_alg_closed_weighted_degree_support_2 : Prop := existence_supported_power_in_degree_bound → weight_degree_descent → homogeneous_polynomial_from_derivation → alg_closed_main_property
def alg_closed_implies_el_weighted_degree_support : Prop := alg_closed_main_property → resultant_weight_bound_2
def homogeneous_component_existence_implies_main_conjecture : Prop := resultant_weight_bound_2 → real_quadratic_bound
def cc_implies_final_weighted_degree_support_2 : Prop := real_quadratic_bound → monic_polynomial_factorization_bound E.witt_approximation_core.Q_times_opaque_zero_le_J E.witt_approximation_core.specialized_power_bound bound_l

theorem main_theorem_with_all_hypotheses (dep : polynomial_ring_indep_bound) (top_divides_y0 : submodule_power_decomposition) (rem : unique_normal_form) (wt : weighted_normal_form_preservation)
    (dvd : divisor_support_preservation_weighted_degree_support_2) (two : coprime_support_elimination_weighted_degree_support_2) (mon : main_implication_chain_one_weighted_degree_support) (det : main_implication_chain_two_weighted_degree_support) (red : main_implication_chain_three_sieve_bilinear_intersection_axioms)
    (sigma_is_unit : ideal_power_implies_weight_descent_weighted_degree_support_2) (shift_deriv : derivations_preserve_support) (coefficient_match : algebraic_embedding_coefficient_match_weighted_degree_support_2) (pow : pow_implication_weighted_degree_support_2) (h_ideal_membership_6 : ideal_membership_via_power)
    (ext : weight_product_support_bounds_weighted_degree_support_2) (h_irreducible_factor_2 : weight_product_support_bounds_implies_irreducible_factor_derivation) (noetherian_implies_factorization_opaque : nonvanishing_derivative_of_irreducible) (h_combined_implication_2 : combined_hypotheses_implication_weighted_degree_support) (weight_ker_subgroup : main_to_final_step_weighted_degree_support_2)
    (low : homogeneous_polynomial_from_derivation) (scalar_mul_preserves_valuation : support_vanishing_implies_zero) (complex_analytic_bound : coefficient_extraction_linear_map) (g₁ : low_degree_case) (h_mu_property : degree_induction_step) (span_implies_adjoin : lift_preserves_prop_i_bounded_complexity_framework_2)
    (e_map_i_idempotent : low_degree_to_alg_closed_weighted_degree_support_2) (el : alg_closed_implies_el_weighted_degree_support) (cc : homogeneous_component_existence_implies_main_conjecture) (matrix_to_complex : cc_implies_final_weighted_degree_support_2) :
    auxiliary_vanishing_condition_B bound_d_n_M ∧ resultant_weight_bound_2 ∧ real_quadratic_bound ∧ monic_polynomial_factorization_bound E.witt_approximation_core.Q_times_opaque_zero_le_J E.witt_approximation_core.specialized_power_bound bound_l ∧ ∀ d, auxiliary_vanishing_condition_d d :=
  have hp := pow (det rem wt dvd (mon dep top_divides_y0)) coefficient_match
  have hz := weight_ker_subgroup hp (h_combined_implication_2 shift_deriv dvd two ext hp h_ideal_membership_6 (h_irreducible_factor_2 ext) noetherian_implies_factorization_opaque)
  have he := el (e_map_i_idempotent hz (sigma_is_unit (red dep top_divides_y0)) low)
  ⟨span_implies_adjoin (h_mu_property complex_analytic_bound (g₁ hz h_ideal_membership_6 scalar_mul_preserves_valuation)), he, cc he, matrix_to_complex (cc he), h_mu_property complex_analytic_bound (g₁ hz h_ideal_membership_6 scalar_mul_preserves_valuation)⟩

end bounded_height_framework.weighted_degree_support
