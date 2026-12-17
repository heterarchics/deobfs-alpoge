module
public import Proofs.witt_vector_frobenius_map

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.principal_element_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.rational_point_def bounded_height_framework.height_bound_implications.Core

def teichmuller_multiplicative_property : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S),
  matrix_system_scalar n (D * witt_partial_sum n D) (WittVector.teichmuller p (D.coeff 0) ^ n)

def frobenius_coefficient_bound_witt_vector_filtration_and_weighted_graded_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (local_chart_data_theta_series_lie_algebra K n ι)),
  (∀ j < n, D.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (witt_partial_sum n D).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-witt_partial_sum n D).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def schwartz_lemma_statement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ) (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ j < n,
    (witt_vector_inl_embedding p K n (β := β) den).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def scalar_mult_coefficient_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι κ : Type) (r : triplet_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)) (i : κ)
  (Z : WittVector p (local_chart_data_theta_series_lie_algebra K n ι)) (ω : ι → ℝ) (γ : ℝ), (∀ j < n, Z.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def relation_coefficient_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (witt_vector_right_component p K n den num (.inr l)).coeff j ∈
      evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def combined_witt_filtration_lemmas : Prop := frobenius_coefficient_bound_witt_vector_filtration_and_weighted_graded_2 → schwartz_lemma_statement → scalar_mult_coefficient_bound → relation_coefficient_bound

def witt_vector_sum_identity : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ) (A : local_chart_data_theta_series_lie_algebra K n (α ⊕ β)),
  0 < n → witt_denominator_power p K n (β := β) den ≠ 0 → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b → witt_vanishing_criterion p K n den num A →
  ∑ I ∈ bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b, D p K I A * ((witt_vector_inl_embedding p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - finsupp_p_weight p I)) * ev K _ (witt_vector_right_component p K n den num) (monomial I 1)) = 0

def teichmuller_implies_sum_identity : Prop := teichmuller_multiplicative_property → witt_vector_sum_identity

def pull_compatibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (N : local_chart_data_theta_series_lie_algebra K n α) (A : local_chart_data_theta_series_lie_algebra K n (α ⊕ β)),
  frobenius_like_linear_map p K n den num t (pull p K n .inl N * A) = pull p K n .inl N * frobenius_like_linear_map p K n den num t A

def pull_power_identity : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ), 0 < n → 0 < t →
  frobenius_like_linear_map p K n den num t 1 = witt_denominator_power p K n (β := β) den ^ (n * t)

def pull_filtration_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : local_chart_data_theta_series_lie_algebra K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ →
    frobenius_like_linear_map p K n den num t A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))

def combined_pullback_lemmas : Prop := frobenius_coefficient_bound_witt_vector_filtration_and_weighted_graded_2 → schwartz_lemma_statement → pull_filtration_bound

def denominator_power_filtration_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → witt_denominator_power p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : local_chart_data_theta_series_lie_algebra K n (α ⊕ β)), t ≤ b → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b → witt_vanishing_criterion p K n den num A →
    witt_denominator_power p K n (β := β) den ^ (n * (b - t)) * frobenius_like_linear_map p K n den num t A ∈
      perturbed_point p K n t b (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (b + n * c * b : ℕ)

def composite_prop_witt_vector : Prop := witt_vector_sum_identity → relation_coefficient_bound → schwartz_lemma_statement → denominator_power_filtration_bound

end bounded_height_framework.height_bound_implications.principal_element_conditions
