import Proofs.diophantine_approx_bound_3

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)
open bounded_height_framework.E.diophantine_approximation_main_4 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula decay_rate_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio conditional_index log_scaled_ceil_bound)

def house_bound_and_subadditive_height : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  (x ≠ 0 → 1 ≤ house (x : F)) ∧ (∀ w : InfinitePlace F, w (x : F) ≤ house (x : F)) ∧
  (∃ w : InfinitePlace F, house (x : F) = w (x : F)) ∧
  0 ≤ local_height_weight x ∧ local_height_weight x ≤ log_house x ∧ local_height_weight (x * y) ≤ local_height_weight x + local_height_weight y

def auxiliary_weight_bounds : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l, (count_bound_formula n k : ℝ) * τ l ≤ sum_lo_sq_times n k τ l ∧ sum_lo_sq_times n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ l : index_type_v1 ι Unit s, 0 ≤ evaluation_with_poly_map (s := s) n k τ u l ∧ evaluation_with_poly_map (s := s) n k τ u l ≤ 1 / 4) ∧
  ∀ j : Fin s, evaluation_with_poly_map (s := s) n k τ u (nonzero_label j () 1) = sum_lo_sq_times n k τ (u j) * node_scale_map n k

def main_divisibility_and_height_bound : Prop := house_bound_and_subadditive_height → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (local_height_weight (z (u j)) / J)) →
    M ≠ 0 → local_height_weight M ≤ k * J →
  (∀ j < s, g j ≤ scaled_k_pow8 k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ product_with_multiplier s z u M ∧ local_height_weight (z (u j)) ≤ four_times_k k * J / 4 ∧
    0 ≤ shifted_ratio k γ j ∧ shifted_ratio k γ j + 1 / (scaled_k_pow8 k : ℝ) ≤ g j * (local_height_weight (z (u j)) / (four_times_k k * J)) ∧ γ j ≤ (k : ℝ) ^ 2 / 4) ∧
  product_with_multiplier s z u M ≠ 0 ∧ local_height_weight (product_with_multiplier s z u M) ≤ scaled_k_pow8 k * (four_times_k k * J)

def prime_and_log_bounds : Prop := properties_algebraic_number_theory_minkowski → ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  height_error_bound ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (four_times_k k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (scaled_k_pow8 k : ℝ) * (Q' + 1) * Real.log q ≤ four_times_k k * J ∧ Real.log q ≤ decay_rate_formula k * J ∧
    Q' * Real.log q ≤ four_times_k k * J ∧ Q' * Real.log (3 + aux_diameter_fn F) ≤ four_times_k k * J

def evaluation_log_inequalities : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ decay_rate_formula k * J → (∀ l, log_house (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l : ι, degree_bound_assignment (s := s) n k q J τ z u (Sum.inl l) * Real.log q ≤ evaluation_with_poly_map (s := s) n k τ u (Sum.inl l) * (four_times_k k * J) ∧
    Q' * (log_house (algebraic_value_assignment (s := s) n k q J z u c (Sum.inl l)) - degree_bound_assignment (s := s) n k q J τ z u (Sum.inl l) * Real.log q) ≤
      four_times_k k * J) ∧
  degree_bound_assignment (s := s) n k q J τ z u zero_label * Real.log q ≤ evaluation_with_poly_map (s := s) n k τ u zero_label * (four_times_k k * J) ∧
    Q' * (log_house (algebraic_value_assignment (s := s) n k q J z u c zero_label) - degree_bound_assignment (s := s) n k q J τ z u zero_label * Real.log q) ≤ four_times_k k * J

def case_a_zero_one_inequalities : Prop := house_bound_and_subadditive_height → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ decay_rate_formula k * J → Q' * Real.log q ≤ four_times_k k * J → (∀ l, log_house (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 0 ∨ a = 1 →
    degree_bound_assignment (s := s) n k q J τ z u (nonzero_label j () a) * Real.log q ≤ evaluation_with_poly_map (s := s) n k τ u (nonzero_label j () a) * (four_times_k k * J) ∧
    Q' * (log_house (algebraic_value_assignment (s := s) n k q J z u c (nonzero_label j () a)) - degree_bound_assignment (s := s) n k q J τ z u (nonzero_label j () a) * Real.log q) ≤
      four_times_k k * J

def case_a_two_three_inequalities : Prop := house_bound_and_subadditive_height → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ decay_rate_formula k * J → Q' * Real.log q ≤ four_times_k k * J → Q' * Real.log (3 + aux_diameter_fn F) ≤ four_times_k k * J →
    (∀ l, log_house (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    (∀ j : Fin s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + finsupp_from_fin_function q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ aux_diameter_fn F * w (z (u j) : F)) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 2 ∨ a = 3 →
    degree_bound_assignment (s := s) n k q J τ z u (nonzero_label j () a) * Real.log q ≤ evaluation_with_poly_map (s := s) n k τ u (nonzero_label j () a) * (four_times_k k * J) ∧
    Q' * (log_house (algebraic_value_assignment (s := s) n k q J z u c (nonzero_label j () a)) - degree_bound_assignment (s := s) n k q J τ z u (nonzero_label j () a) * Real.log q) ≤
      four_times_k k * J

def polynomial_weight_preservation_diophantine_approximation_main_9_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (diophantine_condition Q' : ℕ) (J : ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ), 0 < J → Q' + 1 ≤ diophantine_condition →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_2 k diophantine_condition J (ρ i)) →
  ∀ i : index_type_v2 κ Unit s, bounded_polynomial_condition_algebraic_number_theory_minkowski_2 (scaled_k_pow8 k) Q' (four_times_k k * J) (height_product_height_and_lattice_definitions n k τ (left_weight_function n k τ ρ) ρ u i)

def algebraic_evaluation_vanishing : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ)
  (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), q.Prime →
    (∀ i, eval z (ρ i) = 0) →
  (∀ i : index_type_v2 κ Unit s,
    aeval (fun l => (algebraic_value_assignment n k q J z u c l : F) / (q : F) ^ degree_bound_assignment n k q J τ z u l) (height_product_height_and_lattice_definitions n k τ (left_weight_function n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, algebraic_value_assignment n k q J z u c (index_injection (ι := ι) s j) = z (u j)

def map_commutes_with_construction_diophantine_approximation_main_9_2 : Prop := ∀ (ι : Type) (s : ℕ) (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R') (w : ι → ℕ) (E : ℕ)
  (U : MvPolynomial ι R), MvPolynomial.map σ (weighted_degree_shift_diophantine_approximation_main_9 (s := s) w E U) = weighted_degree_shift_diophantine_approximation_main_9 (s := s) w E (MvPolynomial.map σ U)

def total_degree_and_weight_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (sum_lo_sq_times n k τ) a ≤ left_weight_function n k τ ρ i) ∧
    left_weight_function n k τ ρ i ≤ (n + 1) * k ^ 3

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
