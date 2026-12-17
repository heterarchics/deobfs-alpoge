import Proofs.weighted_degree_diophantine

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework_2.number_field_data (log_house)
open bounded_height_framework_2.E.diophantine_approximation_main_2 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio conditional_index log_scaled_ceil_bound)

def aux_diameter_fn (F : Type) [Field F] [NumberField F] : ℝ := 2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)

def approximation_existence_statement_diophantine_approximation_main_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ aux_diameter_fn F * w (u : F)

def main_inequality_framework : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (mean_log_abs_norm (z (u j)) / J)) →
    M ≠ 0 → mean_log_abs_norm M ≤ k * J →
  (∀ l, 0 ≤ τ l) ∧ (∀ l, 0 ≤ evaluation_with_poly_map (s := s) n k τ u l ∧ evaluation_with_poly_map (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, g j ≤ scaled_k_pow8 k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ product_with_multiplier s z u M ∧ mean_log_abs_norm (z (u j)) ≤ four_times_k k * J / 4 ∧
    0 ≤ shifted_ratio k γ j ∧ shifted_ratio k γ j + 1 / (scaled_k_pow8 k : ℝ) ≤ g j * (mean_log_abs_norm (z (u j)) / (four_times_k k * J)) ∧ γ j ≤ (k : ℝ) ^ 2 / 4) ∧
  product_with_multiplier s z u M ≠ 0 ∧ mean_log_abs_norm (product_with_multiplier s z u M) ≤ scaled_k_pow8 k * (four_times_k k * J)

def auxiliary_inequality_proposition : Prop := properties_algebraic_number_theory_minkowski → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    auxiliary_bound_gaussian_theta_transformations ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (four_times_k k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + finsupp_of_fin_function q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ aux_diameter_fn F * w (z (u j) : F)) →
  (∀ l : index_type_v1 ι Unit s, degree_bound_assignment n k q J τ z u l * Real.log q ≤ evaluation_with_poly_map n k τ u l * (four_times_k k * J) ∧
    Q' * (log_house (algebraic_value_assignment n k q J z u c l) - degree_bound_assignment n k q J τ z u l * Real.log q) ≤ four_times_k k * J) ∧
  (scaled_k_pow8 k : ℝ) * (Q' + 1) * Real.log q ≤ four_times_k k * J

def polynomial_evaluation_proposition : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (packed_recurrence Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
    (c : ℕ → 𝓞 F), 0 < J → Q' + 1 ≤ packed_recurrence → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_2 k packed_recurrence J (ρ i) ∧ eval z (ρ i) = 0) → q.Prime →
  (∀ i : index_type_v2 κ Unit s, bounded_polynomial_condition_algebraic_number_theory_minkowski_2 (scaled_k_pow8 k) Q' (four_times_k k * J) (height_product_height_and_lattice_definitions n k τ (left_weight_function n k τ ρ) ρ u i) ∧
    aeval (fun l => (algebraic_value_assignment n k q J z u c l : F) / (q : F) ^ degree_bound_assignment n k q J τ z u l) (height_product_height_and_lattice_definitions n k τ (left_weight_function n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, algebraic_value_assignment n k q J z u c (index_injection (ι := ι) s j) = z (u j)

def polynomial_ring_homomorphism_degree_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ i : index_type_v2 κ Unit s, MvPolynomial.map σ (height_product_height_and_lattice_definitions n k τ (left_weight_function n k τ ρ) ρ u i) =
      height_product_height_and_lattice_definitions n k τ (left_weight_function n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u i) ∧
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (sum_lo_sq_times n k τ) a ≤ left_weight_function n k τ ρ i) ∧
    left_weight_function n k τ ρ i ≤ (n + 1) * k ^ 3

end bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2
