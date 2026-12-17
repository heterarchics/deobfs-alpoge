import Proofs.multiplicative_seq_eval
import Proofs.laurent_pole_approximation

noncomputable section

open Set Filter Topology Metric

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.has_nat_size
open integral_covering_and_lifting (small integrally_closed_curve_properties)
open diophantine_approximation_main_3 (reindexed_matrix_det to_nat_primrec positive_definite_integral_identity)

def bounded_growth_condition_main_theorem_bundle {X ι : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X 1) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (E : ℕ) :
    Prop := ∀ (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), U.chart_parametrization_condition β e σ r →
  ∃ b v : Fin k → ℝ, ∑ i, v i ≤ E * ∑ i, b i ∧ ∀ i, 0 ≤ v i ∧ log_growth_condition_height_bound_conjectures_3 (σ i) ψ (-b i) ∧
    ∀ p, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖c p (σ i s)‖ * ‖s‖ ^ (wt p * (b i + v i)) ≤ M

def eval_bound_degree_k : Prop := ∀ (g n : ℕ) (M M' : ℂ → extended_curve_data ℂ g n) (μ : ℂ → ℂˣ) (r : ℝ) (i : Fin n) (j : ℕ), 0 < g → 0 < r →
  (∀ p, DifferentiableOn ℂ (fun s => (M' s).indicator_map p) (ball 0 r)) →
  (∀ s ∈ ball (0 : ℂ) r, (M' s).cardinality_delta_norm_bounds = (M' 0).cardinality_delta_norm_bounds ∧ (M' s).good_hypotheses) →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (M s).period_matrix_structure (M 0).cardinality_delta_norm_bounds ∧ ∃ Φ, (M s).matroid_isomorphism (M' s) (μ s) Φ) →
    ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(μ s * reindexed_matrix_det (M' s).tostep_function_structure_matrix_step_filtration_foundations (M 0).tostep_function_structure_matrix_step_filtration_foundations) ^ j * (M s).val i j‖ ≤ B

def integrality_growth_bound : Prop := ∀ (g n N : ℕ) (e : ℤ) (M M' : ℂ → extended_curve_data ℂ g n), 0 < g → full_reduction_structure_axioms M N e M' →
  (∀ s, (M s).period_matrix_structure (M 0).cardinality_delta_norm_bounds ∧ IsIntegrallyClosed (M s).ring) → ∃ v ≥ (0 : ℝ),
    (∀ p : index_type_resolution_approximation_system n, ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(M s).indicator_map p‖ * ‖s‖ ^ (p.masked_perturbed_ratio_flat_main_constructions.toNat * (e / N + v)) ≤ B) ∧
    ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ H, positive_definite_integral_identity (M s).tostep_function_structure_matrix_step_filtration_foundations H →
      c * ‖s‖ ^ (2 * ((∑ a, to_nat_primrec (M 0).tostep_function_structure_matrix_step_filtration_foundations a : ℕ) * (e / N) - v)) ≤ H.det.re

def growth_exponent_bound : Prop := ∀ (g n : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X 1)
  (M : X → extended_curve_data ℂ g n) (ψ : X → ℝ), 0 < g → U.valid_branch_chart → (∀ p, U.polynomial_growth_holomorphic fun x => (M x).indicator_map p) →
  (∀ x, (M x).period_matrix_structure S₀ ∧ IsIntegrallyClosed (M x).ring) →
  (∀ σ, U.power_series_interpolation_condition σ → ∃ N e M', full_reduction_structure_axioms (M ∘ σ) N e M' ∧ log_growth_condition_height_bound_conjectures_3 σ ψ (-e / N)) →
    bounded_growth_condition_main_theorem_bundle U ψ (fun p x => (M x).indicator_map p) (fun p => p.masked_perturbed_ratio_flat_main_constructions.toNat) (∑ i ∈ S₀, i)

def growth_param_conditions : Prop := ∀ (k W E : ℕ) (X ι : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ)
  (wt : ι → ℕ) (P : Finset ι), U.connected_branch_chart → U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ → (∀ p, U.polynomial_growth_holomorphic (c p)) → 0 < W → (∀ p ∈ P, wt p ∣ W) →
  (∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0) → (∀ C : structure_with_polynomial_data X 1, C.valid_branch_chart → (∀ f, U.polynomial_growth_holomorphic f → C.polynomial_growth_holomorphic f) →
    (∀ σ, C.power_series_interpolation_condition σ → U.power_series_interpolation_condition σ) → bounded_growth_condition_main_theorem_bundle C ψ c wt E) → ∀ ε > (0 : ℝ),
      U.algebraic_independence_bounding ((W * (1 + E)) • ψ - (fun x => Real.log (∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p)))) + ε • U.α)

def coefficient_constancy_on_domain : Prop := ∀ (E : ℕ) (X ι : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X 1) (ψ : X → ℝ) (c : ι → X → ℂ)
  (wt : ι → ℕ), U.connected_branch_chart → (∀ p, U.polynomial_growth_holomorphic (c p)) → bounded_growth_condition_main_theorem_bundle U ψ c wt E → U.Le ψ 0 →
    ∀ p, ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, c p x = c p x'

structure core_hypotheses_bundle : Prop where
  blocks : diophantine_approximation_main_3.core_hypotheses_bundle
  cone_bound_implication_2 : diophantine_approximation_main_3.bundled_prop_structure_with_evaluation_and_reduction
  main_implication_13 : diophantine_approximation_main_3.weight_bound_properties
  determinant_lower_bound : diophantine_approximation_main_3.determinant_lower_bound_near_zero
  h_main_bound_6 : diophantine_approximation_main_3.growth_composition_bounds
  weighted_det_integrability : diophantine_approximation_main_3.weighted_determinant_integrability
  positive : diophantine_approximation_main_3.exponent_sum_nonnegativity
  existence_of_etale_quotient_with_derivations : diophantine_approximation_main_3.fibered_determinant_existence
  integrally_closed_curve : integrally_closed_curve_properties
  points : embedding_structure_sieve_bilinear_intersection_axioms

def block_structure_implies_eval_bound : Prop := core_hypotheses_bundle → eval_bound_degree_k

def weight_bound_to_coefficient_determinant_implication : Prop := core_hypotheses_bundle → eval_bound_degree_k → integrality_growth_bound

def box_twist_implies_growth_exponent_bound : Prop := entropy_admissibility → core_hypotheses_bundle → integrality_growth_bound → growth_exponent_bound

def weight_set_to_generic_point_implication : Prop := entropy_admissibility → core_hypotheses_bundle → growth_param_conditions

def box_twist_len_implies_coefficient_constancy : Prop := entropy_admissibility → coefficient_constancy_on_domain

def full_chain_implies_logarithmic_growth_bound : Prop := entropy_admissibility → core_hypotheses_bundle → growth_exponent_bound → growth_param_conditions → coefficient_constancy_on_domain → logarithmic_growth_bound_resolution_approximation_system

structure valuation_subring_axioms : Prop where
  factorial_power_bound_matrix_quadratic_forms_3 : block_structure_implies_eval_bound
  threshold_bound_power_series_coeff_bounds : weight_bound_to_coefficient_determinant_implication
  defect_at_b : box_twist_implies_growth_exponent_bound
  sigma_tendsto_at_top : weight_set_to_generic_point_implication
  constant : box_twist_len_implies_coefficient_constancy
  logarithmic_growth_bound_instance : full_chain_implies_logarithmic_growth_bound

theorem valuation_subring_axioms.top (s : valuation_subring_axioms) (l : entropy_admissibility) (e : core_hypotheses_bundle) :
    logarithmic_growth_bound_resolution_approximation_system := by
  have factorial_power_bound_matrix_quadratic_forms_3 := s.factorial_power_bound_matrix_quadratic_forms_3 e
  have threshold_bound_power_series_coeff_bounds := s.threshold_bound_power_series_coeff_bounds e factorial_power_bound_matrix_quadratic_forms_3
  have defect_at_b := s.defect_at_b l e threshold_bound_power_series_coeff_bounds
  have sigma_tendsto_at_top := s.sigma_tendsto_at_top l e
  have constant := s.constant l
  have logarithmic_growth_bound_instance := s.logarithmic_growth_bound_instance l e defect_at_b sigma_tendsto_at_top constant
  exact logarithmic_growth_bound_instance

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.has_nat_size
