import Proofs.index_type_labels

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_4
open entropy_decomposition_determinant MvPolynomial

def bounding_constant_existence_with_scaled_k : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (index_type_v1 ι φ s) ≤ scaled_k_pow8 k ∧ Fintype.card (index_type_v2 κ φ s) ≤ scaled_k_pow8 k ∧ Fintype.card φ ≤ scaled_k_pow8 k ∧ n ≤ scaled_k_pow8 k ∧ s ≤ scaled_k_pow8 k ∧
    k < scaled_k_pow8 k ∧ 1 ≤ k

def valuation_degree_coefficient_bounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (diophantine_condition : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), 0 < J → hilbert_nullstellensatz_core.diophantine_approximation_conditions s k diophantine_condition J z ρ u g τ γ → M ≠ 0 → negation_vector M ≤ k * J →
  (∀ l, 0 ≤ weight_vector_witt_vector_weight_filtration (s := s) n k τ u l ∧ weight_vector_witt_vector_weight_filtration (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, (∀ f, g j f ≤ scaled_k_pow8 k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      negation_vector (eval z (u j f)) ≤ (four_times_k k * J) / 4) ∧
    Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ shifted_ratio k γ j ∧
    shifted_ratio k γ j + 1 / (scaled_k_pow8 k : ℝ) ≤ ∑ f, g j f * (negation_vector (eval z (u j f)) / (four_times_k k * J))) ∧
  M' s z u M ≠ 0 ∧ negation_vector (M' s z u M) ≤ (scaled_k_pow8 k : ℝ) * (four_times_k k * J)

def log_bound_property_witt_vector_weight_filtration : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (diophantine_condition Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ diophantine_condition →
    hilbert_nullstellensatz_core.diophantine_approximation_conditions s k diophantine_condition J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (four_times_k k * J) ^ 10 →
  ∀ l : index_type_v1 ι φ s, e' n k q J τ z u l * Real.log q ≤ weight_vector_witt_vector_weight_filtration n k τ u l * (four_times_k k * J) ∧
    Q' * (negation_vector (y' n k q J z u l) - e' n k q J τ z u l * Real.log q) ≤ four_times_k k * J

def algebraic_independence_property_witt_vector_weight_filtration : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (diophantine_condition Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ diophantine_condition →
    hilbert_nullstellensatz_core.diophantine_approximation_conditions s k diophantine_condition J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (four_times_k k * J) ^ 10 →
  (∀ i : index_type_v2 κ φ s, height_bound_algebraic_independence (scaled_k_pow8 k) Q' (four_times_k k * J) (system_polynomials_witt_vector_weight_filtration n k τ ρ u i) ∧
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (system_polynomials_witt_vector_weight_filtration n k τ ρ u i) = 0) ∧
  ∀ j < s, ∀ f, y' n k q J z u (conditional_index s j f) = eval z (u j f)

def p_adic_transfer_property_witt_vector_weight_filtration : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (diophantine_condition : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), 0 < J → hilbert_nullstellensatz_core.diophantine_approximation_conditions s k diophantine_condition J z ρ u g τ γ →
    ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
    (∀ z', congruence_modulus_condition q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
      hilbert_nullstellensatz_core.modular_vanishing_criterion n s (scaled_k_pow8 k) p z' (system_polynomials_witt_vector_weight_filtration n k τ ρ u) (fun j f => X (conditional_index s j f)) g (weight_vector_witt_vector_weight_filtration n k τ u) (shifted_ratio k γ)) →
    hilbert_nullstellensatz_core.modular_vanishing_criterion n s k p z ρ u g τ γ

end bounded_height_framework.E.diophantine_approximation_main_4
