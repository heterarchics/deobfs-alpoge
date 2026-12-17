module
public import Proofs.witt_vector_weighted_span
public import Proofs.diophantine_approximation_3

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.height_bound_implications.Core

def vector_substitution_evaluation : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∃ F : β → MvPolynomial (α ⊕ β) (WittVector p K),
    (∀ l, (F l).totalDegree ≤ c + 1) ∧ ∀ l, rel p K n den num l = witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : α ⊕ β => n) K) (F l)

def height_bound_with_linear_map : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (T : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →ₗ[K] local_chart_data_theta_series_lie_algebra K n (α ⊕ β))
  (k θ a : ℕ) (P : local_chart_data_theta_series_lie_algebra K n (α ⊕ β)), linear_map_degree_conditions p K n den num T k θ → P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
  (∀ k' : ℕ, linear_theta_k_formula n k θ a ≤ k' → span_of_weighted_images p K n T θ a P ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k') ∧
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ →
    span_of_weighted_images p K n T θ a P ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (a * γ + t₀ * ((2 * k + n * k + 1) * θ : ℕ))

def main_approximation_lemma_witt_vector_filtration_and_weighted_graded_2 : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (T : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →ₗ[K] local_chart_data_theta_series_lie_algebra K n (α ⊕ β)) (P R : local_chart_data_theta_series_lie_algebra K n (α ⊕ β)) (u₀ : α),
  vector_substitution_evaluation → combined_conclusion_height_bound_roth_theorem → bounded_height_framework_2.height_bound_implications.filtered_submodule_main_theorem.frobenius_ghost_witt_identities → 0 < n → 0 < θ → den.totalDegree ≤ k →
  (∀ l, (num l).totalDegree ≤ k) → witt_denominator_power p K n (β := β) den ≠ 0 → linear_map_degree_conditions p K n den num T k θ →
  P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → witt_vanishing_criterion p K n den num (P - localized_power p K n (β := β) u₀ * R) →
  ∀ E k' : ℕ, product_formula_nktheta n k θ a ≤ E → expanded_product_formula n k θ a + k * E ≤ k' →
  ∀ X ∈ span_of_weighted_images p K n T θ a P, ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k', localized_power p K n (β := β) u₀ ^ a * B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' ∧
    witt_denominator_power p K n (β := β) den ^ E * (X - localized_power p K n (β := β) u₀ ^ a * B) ∈
      evaluation_submodule_bounded_height_framework p K n k' (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k'

def derivative_approximation_lemma_witt_vector_filtration_and_weighted_graded_2 : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ]
  (e : σ → α) (T : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) →ₗ[K] local_chart_data_theta_series_lie_algebra K n (α ⊕ β)) (P : local_chart_data_theta_series_lie_algebra K n (α ⊕ β)) (Q : local_chart_data_theta_series_lie_algebra K n σ) (γ : ℝ)
  (A : local_chart_data_theta_series_lie_algebra K n α) (j : ℕ), vector_substitution_evaluation → combined_conclusion_height_bound_roth_theorem → bounded_height_framework_2.height_bound_implications.filtered_submodule_main_theorem.frobenius_ghost_witt_identities → 0 < n → 0 < θ → Function.Injective e →
  den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) → witt_denominator_power p K n (β := β) den ≠ 0 →
  linear_map_degree_conditions p K n den num T k θ → P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → j ≤ k → Q ∈ weight_eq_submodule p _ K 1 γ → γ ≤ k → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
  witt_vanishing_criterion p K n den num (witt_denominator_power p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P) →
  ∀ E k₁ k₂ : ℕ, squared_k_product_formula n k θ a ≤ E → double_k_product_formula n k θ a + k * E ≤ k₁ → k₁ ≤ k₂ →
  ∀ I : spanning_communicator_condition fun _ : σ => n, degree_2 p 1 I ≤ (θ : ℝ) - 1 →
    witt_denominator_power p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈
      (span_of_weighted_images p K n T θ a P ⊔ evaluation_submodule_bounded_height_framework p K n k₂ (rel p K n den num)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k₁

def homogeneous_polynomial_existence_witt_vector_filtration_and_weighted_graded : Prop := ∀ s n k θ a κ : ℕ, hilbert_property_bound (s * (n - 1)) ((a + θ) * k) κ → ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ] [Nonempty σ]
  (e : σ → α) (M : Submodule K (local_chart_data_theta_series_lie_algebra K n (α ⊕ β))) (E k₁ k₂ : ℕ) (Q : local_chart_data_theta_series_lie_algebra K n σ) (γ : ℝ),
  0 < n → Fintype.card σ ≤ s → 2 * s * (n - 1) + 1 ≤ θ → Function.Injective e → pullback_properties p K n →
  Q ≠ 0 → Q ∈ weight_eq_submodule p _ K 1 γ → γ ≤ k → k₁ + κ ≤ k₂ →
  (∀ I : spanning_communicator_condition fun _ : σ => n, degree_2 p 1 I ≤ (θ : ℝ) - 1 →
    witt_denominator_power p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k₁) →
  ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    witt_denominator_power p K n (β := β) den ^ E * d_minus p _ K (rename (fun s => Sum.inl (e s)) h) ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k₂

end bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring
