module
public import Proofs.frobenius_defect_polynomials

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def constant_coeff_congruence_weighted_homogeneity_frobenius_approximation : Prop := ∀ (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ), (eval_poly_as_witt_vector p Φ).coeff 0 = lo p (reduce_phi_mod_p p Φ)

def linear_coeff_congruence : Prop := ∀ (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ),
  (eval_poly_as_witt_vector p Φ).coeff 1 = lo p (pderiv 0 (reduce_phi_mod_p p Φ)) ^ p * X (pair_to_fin2 0 1) + lo p (pderiv 1 (reduce_phi_mod_p p Φ)) ^ p * X (pair_to_fin2 1 1) +
    lo p (reduce_frobenius_defect p Φ)

def weighted_homogeneous_coeff_identities : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ),
  IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) Ψ δ →
  pair_shift p a b (auxiliary_poly_b p b Ψ) = C (b : base_ring_p p) * X (pair_to_fin2 1 0) ^ p * (eval_poly_as_witt_vector p Ψ).coeff 1 -
             C (δ : base_ring_p p) * (eval_poly_as_witt_vector p Ψ).coeff 0 ^ p * X (pair_to_fin2 1 1) ∧
  pair_shift p a b (auxiliary_poly_a p a Ψ) = C (a : base_ring_p p) * X (pair_to_fin2 0 0) ^ p * (eval_poly_as_witt_vector p Ψ).coeff 1 -
             C (δ : base_ring_p p) * (eval_poly_as_witt_vector p Ψ).coeff 0 ^ p * X (pair_to_fin2 0 1)

def eval_constant_polynomial_weighted_homogeneity_frobenius_approximation : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (x : Fin 2 → ℤ) (f : mv_poly_ring_weighted_homogeneity_frobenius_approximation p),
  specialized_evaluation_weighted_homogeneity_frobenius_approximation p a b x (Polynomial.C f) = eval (fun i => (x i : base_ring_p p)) f

def weighted_homogeneity_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E : ℕ) (Q : poly_over_mv_poly p), weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E Q →
  pair_shift p a b Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (base_ring_p p) (pair_to_real_vector a b) ((E : ℝ) / p)

def coefficient_shift_in_graded_ring_weighted_homogeneity_frobenius_approximation_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ω : Fin 2 → ℝ) (n : ℕ) (F : computable_with_exp_bound (base_ring_p p) uniform_degree_two) (G A : ℕ → computable_with_exp_bound (base_ring_p p) uniform_degree_two)
  (w : ℝ) (g : ℕ → ℝ), F ∈ weight_eq_submodule p uniform_degree_two (base_ring_p p) ω w → (∀ j, G j ∈ weight_eq_submodule p uniform_degree_two (base_ring_p p) ω (g j)) →
  F = ∑ j ∈ Finset.range (n + 1), G j * A j →
  ∃ A' : ℕ → computable_with_exp_bound (base_ring_p p) uniform_degree_two, (∀ j, A' j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (base_ring_p p) ω (w - g j)) ∧ F = ∑ j ∈ Finset.range (n + 1), G j * A' j

def operator_identities : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ),
  twisted_derivative_operator p b (auxiliary_poly_b p b Ψ) = -Polynomial.C (C (b : base_ring_p p) * X 1 ^ p * reduce_phi_mod_p p Ψ ^ (p - 1) * pderiv 0 (reduce_phi_mod_p p Ψ)) ∧
  (IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) Ψ δ → ∀ l m : ZMod p,
    ∃ g : mv_poly_ring_weighted_homogeneity_frobenius_approximation p, twisted_derivative_operator p b (weighted_difference_poly p a b l m Ψ) = Polynomial.C (reduce_phi_mod_p p Ψ ^ (p - 1) * g))

def iterate_frobenius_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (b : ℕ) (f : poly_over_mv_poly p),
  (twisted_derivative_operator p b)^[p] f = Polynomial.C (C (b : base_ring_p p) * X 1 ^ p) * Polynomial.derivative f

def lev_and_derivation : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E : ℕ) (f g : poly_over_mv_poly p),
  (weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E f → weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b (E - a) (twisted_derivative_operator p b f)) ∧ (twisted_derivative_operator p b f).natDegree ≤ f.natDegree ∧
  twisted_derivative_operator p b (f * g) = twisted_derivative_operator p b f * g + f * twisted_derivative_operator p b g ∧ twisted_derivative_operator p b (f + g) = twisted_derivative_operator p b f + twisted_derivative_operator p b g

def from_weighted_homogeneity_frobenius_approximation : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (h : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (om Q : poly_over_mv_poly p), good_om_condition p a b h om → coprime_factorization_condition p a b h om 0 Q

def step_down_one : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r : ℕ) (h : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (om Q : poly_over_mv_poly p),
  good_om_condition p a b h om → coprime_factorization_condition p a b h om r Q → coprime_factorization_condition p a b h om (r - 1) (twisted_derivative_operator p b Q)

def step_up_k : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r k : ℕ) (h g : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (om Q : poly_over_mv_poly p),
  coprime_factorization_condition p a b h om r Q → coprime_factorization_condition p a b h om (r + k) (Polynomial.C (h ^ k * g) * Q)

def invariant_under_linear_change : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ r : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (l m l' m' : ZMod p) (Q : poly_over_mv_poly p),
  matrix_step_function_data_structure a b δ Φ → algebraic_integer_discriminant_bounds p a b Φ → δ + 2 < p →
  IsRelPrime (computably_presentable_predicate_closure p l m Φ) (reduce_phi_mod_p p Φ) → (a = b ∨ l * m = 0) → IsRelPrime (computably_presentable_predicate_closure p l' m' Φ) (reduce_phi_mod_p p Φ) → (a = b ∨ l' * m' = 0) →
  coprime_factorization_condition p a b (reduce_phi_mod_p p Φ) (weighted_difference_poly p a b l m Φ) r Q → coprime_factorization_condition p a b (reduce_phi_mod_p p Φ) (weighted_difference_poly p a b l' m' Φ) r Q

def base_vanishing_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (l m : ZMod p),
  IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) Φ δ → IsRelPrime (computably_presentable_predicate_closure p l m Φ) (reduce_phi_mod_p p Φ) → (a = b ∨ l * m = 0) →
  good_om_condition p a b (reduce_phi_mod_p p Φ) (weighted_difference_poly p a b l m Φ)

def coprime_vanishing : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (x : Fin 2 → ℤ), 0 < a → 0 < b → Nat.Coprime a b → a * b < p →
  ¬ (p : ℤ) ∣ x 0 * x 1 → good_om_condition p a b (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) (auxiliary_poly_b p b (binomial_gap_polynomial a b x))

def relative_prime_eval : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ),
  matrix_step_function_data_structure a b δ Φ → algebraic_integer_discriminant_bounds p a b Φ → δ < p → ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ → IsRelPrime (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) (reduce_phi_mod_p p Φ)

def nonzero_vanishing_step : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E i : ℕ) (x : Fin 2 → ℤ) (Q : poly_over_mv_poly p),
  0 < a → 0 < b → Nat.Coprime a b → a * b < p → ¬ (p : ℤ) ∣ x 0 * x 1 → weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E Q → i + 1 < p →
  coprime_factorization_condition p a b (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) (auxiliary_poly_b p b (binomial_gap_polynomial a b x)) i Q →
  ¬ coprime_factorization_condition p a b (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) (auxiliary_poly_b p b (binomial_gap_polynomial a b x)) (i + 1) Q →
  specialized_evaluation_weighted_homogeneity_frobenius_approximation p a b x ((twisted_derivative_operator p b)^[i] Q) ≠ 0


def determinant_nonzero_weighted_homogeneity_frobenius_approximation : Prop := ∀ (p : ℕ) [Fact p.Prime] (b T : ℕ) (Q : poly_over_mv_poly p), 0 < b → b < p → Q ≠ 0 → Q.natDegree = T → T < p →
  (iteration_coefficient_matrix p b T Q).det ≠ 0

def divisibility_of_determinant : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b T r m : ℕ) (h : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (om Q : poly_over_mv_poly p),
  good_om_condition p a b h om → Q.natDegree ≤ T → coprime_factorization_condition p a b h om r Q →
  m + T * (T + 1) / 2 ≤ ∑ j ∈ Finset.range (T + 1), (r - p * j) → h ^ m ∣ (iteration_coefficient_matrix p b T Q).det

def weighted_homogeneous_det_bound_weighted_homogeneity_frobenius_approximation : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T : ℕ) (Q : poly_over_mv_poly p), weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E Q →
  ∃ w : ℕ, (iteration_coefficient_matrix p b T Q).det.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w ∧
    w ≤ ∑ j ∈ Finset.range (T + 1), (E - p * (a + b) * j)

def sum_weighted_degrees_bound_weighted_homogeneity_frobenius_approximation_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b w r : ℕ) (f : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (h : Fin r → mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (δ m : Fin r → ℕ),
  0 < a → 0 < b → f ≠ 0 → f.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w →
  (∀ s, (h s).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (δ s) ∧ h s ^ m s ∣ f) →
  Pairwise (fun s t => IsRelPrime (h s) (h t)) → ∑ s, δ s * m s ≤ w

def sum_vanishing_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T r : ℕ) (h : Fin r → mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (om : Fin r → poly_over_mv_poly p) (δ i : Fin r → ℕ)
  (Q : poly_over_mv_poly p), 0 < a → 0 < b → b < p → Q ≠ 0 → Q.natDegree = T → T < p → weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E Q →
  (∀ s, (h s).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (δ s) ∧ good_om_condition p a b (h s) (om s) ∧ coprime_factorization_condition p a b (h s) (om s) (i s) Q) →
  Pairwise (fun s t => IsRelPrime (h s) (h t)) →
  ∑ s, (δ s : ℤ) * (2 * ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) - T * (T + 1)) ≤
    (T + 1) * (2 * E - p * (a + b) * T)

def weight_bound_inequality_weighted_homogeneity_frobenius_approximation : Prop := ∀ a b w : ℕ, 0 < a → 0 < b → Nat.Coprime a b → w + 1 ≤ a * b * (padic_definable_families a b w + 1)

def existence_of_vanishing_poly : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ E T n : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ),
  0 < a → 0 < b → Nat.Coprime a b → a * b ∣ δ → δ < p → IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) Φ δ → reduce_phi_mod_p p Φ ≠ 0 →
  IsRelPrime (computably_presentable_predicate_closure p l m Φ) (reduce_phi_mod_p p Φ) → (a = b ∨ l * m = 0) →
  ∑ j ∈ Finset.range (T + 1), p * (n - j) * (δ / (a * b)) < ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then padic_definable_families a b (E - p * (a + b) * j) else 0) →
  ∃ Q : poly_over_mv_poly p, Q ≠ 0 ∧ weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E Q ∧ Q.natDegree ≤ T ∧ coprime_factorization_condition p a b (reduce_phi_mod_p p Φ) (weighted_difference_poly p a b l m Φ) (p * n) Q

def parameter_bounds_for_vanishing : Prop := ∀ a b δ ν p : ℕ, 0 < a → a ≤ b → Nat.Coprime a b → a + b < δ → a * b ∣ δ → 1 ≤ ν →
  (δ + ν + 2) ^ 5 < p → ∃ T E : ℕ, 2 * δ * T ≤ (δ + ν + 2) ^ 3 ∧
  ∑ j ∈ Finset.range (T + 1), p * (ν - j) * (δ / (a * b)) < ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then padic_definable_families a b (E - p * (a + b) * j) else 0) ∧
  ∀ T' i : ℕ, T' ≤ T →
    (δ : ℤ) * (2 * ∑ j ∈ Finset.range (T' + 1), ((p * ν - p * j : ℕ) : ℤ) - T' * (T' + 1)) +
      (a * b : ℕ) * (2 * ∑ j ∈ Finset.range (T' + 1), ((i - p * j : ℕ) : ℤ) - T' * (T' + 1)) ≤
      (T' + 1) * (2 * E - p * (a + b) * T') →
    i + 1 < p ∧ ((E + i * (δ - a) : ℕ) : ℝ) ≤ p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1)

def main_vanishing_existence_weighted_homogeneity_frobenius_approximation : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ ν : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ),
  matrix_step_function_data_structure a b δ Φ → algebraic_integer_discriminant_bounds p a b Φ → 1 ≤ ν → (δ + ν + 2) ^ 5 < p →
  IsRelPrime (computably_presentable_predicate_closure p l m Φ) (reduce_phi_mod_p p Φ) → (a = b ∨ l * m = 0) → ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ →
  ∃ (Q : poly_over_mv_poly p) (E T : ℕ), Q.natDegree ≤ T ∧ 2 * δ * T ≤ (δ + ν + 2) ^ 3 ∧ weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E Q ∧
    (E : ℝ) ≤ p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1) ∧
    coprime_factorization_condition p a b (reduce_phi_mod_p p Φ) (weighted_difference_poly p a b l m Φ) (p * ν) Q ∧ specialized_evaluation_weighted_homogeneity_frobenius_approximation p a b x Q ≠ 0

def weighted_homogeneous_polynomial_expansion : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T unit_of_not_dvd : ℕ) (u v : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (Q : poly_over_mv_poly p), Q.natDegree ≤ T →
  ∃ c : ℕ → mv_poly_ring_weighted_homogeneity_frobenius_approximation p, Polynomial.C (u ^ T) * Q =
      ∑ j ∈ Finset.range (T + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j ∧
    (weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E Q → u.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) unit_of_not_dvd →
      v.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (unit_of_not_dvd + p * (a + b)) →
      ∀ j, (c j).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (E + T * unit_of_not_dvd - j * (unit_of_not_dvd + p * (a + b))))

def relprime_coefficient_divisibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r T : ℕ) (h u v : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (c : ℕ → mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (Q : poly_over_mv_poly p),
  IsRelPrime u h → coprime_factorization_condition p a b h (Polynomial.C u * Polynomial.X + Polynomial.C v) r Q → Q.natDegree ≤ T →
  Polynomial.C (u ^ T) * Q =
    ∑ j ∈ Finset.range (T + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j →
  ∀ j ≤ T, h ^ (r - p * j) ∣ c j

def binomial_reindexing_identity : Prop := ∀ (R : Type) [CommRing R] (A B β γ : R) (ν T : ℕ) (e : ℕ → R), ∃ A' : ℕ → R,
  ∑ j ∈ Finset.range (T + 1), A ^ (ν - j) * e j * (β * B + γ * A) ^ j =
    ∑ j ∈ Finset.range (ν + 1), A ^ (ν - j) * B ^ j * A' j

def bezout_ideal_power_membership_weighted_homogeneity_frobenius_approximation_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b wf specialized_vector K : ℕ) (f g : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (i : Fin 2), 0 < a → 0 < b → Nat.Coprime a b →
  f.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) wf → g.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) specialized_vector → IsRelPrime f g →
  wf + specialized_vector < bounded_height_framework.diophantine_approximation_bounds_2.wt a b i * K + a + b → ∃ A B : mv_poly_ring_weighted_homogeneity_frobenius_approximation p, X i ^ K = A * f + B * g

def two_relatively_prime_linear_forms_exist : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), matrix_step_function_data_structure a b δ Φ → algebraic_integer_discriminant_bounds p a b Φ →
  δ + 2 < p → ∃ (l₁ m₁ l₂ m₂ : ZMod p) (w₁ w₂ : ℕ), w₁ < δ ∧ w₂ < δ ∧
    IsRelPrime (computably_presentable_predicate_closure p l₁ m₁ Φ) (reduce_phi_mod_p p Φ) ∧ (a = b ∨ l₁ * m₁ = 0) ∧ (computably_presentable_predicate_closure p l₁ m₁ Φ).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w₁ ∧
    IsRelPrime (computably_presentable_predicate_closure p l₂ m₂ Φ) (reduce_phi_mod_p p Φ) ∧ (a = b ∨ l₂ * m₂ = 0) ∧ (computably_presentable_predicate_closure p l₂ m₂ Φ).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w₂ ∧
    IsRelPrime (computably_presentable_predicate_closure p l₁ m₁ Φ) (computably_presentable_predicate_closure p l₂ m₂ Φ)

def main_approximation_expansion : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ ν E T : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (Q : poly_over_mv_poly p),
  matrix_step_function_data_structure a b δ Φ → algebraic_integer_discriminant_bounds p a b Φ → 1 ≤ ν → (δ + ν + 2) ^ 5 < p → Q.natDegree ≤ T → 2 * δ * T ≤ (δ + ν + 2) ^ 3 →
  weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E Q →
  (∀ l m : ZMod p, IsRelPrime (computably_presentable_predicate_closure p l m Φ) (reduce_phi_mod_p p Φ) → (a = b ∨ l * m = 0) →
    coprime_factorization_condition p a b (reduce_phi_mod_p p Φ) (weighted_difference_poly p a b l m Φ) (p * ν) Q) →
  ∀ i : Fin 2, ∃ (K : ℕ) (A : ℕ → computable_with_exp_bound (base_ring_p p) uniform_degree_two), K ≤ (δ + ν + 2) ^ 3 ∧
    (∀ j, A j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (base_ring_p p) (pair_to_real_vector a b) ((E : ℝ) / p + pair_to_real_vector a b i * K - δ * ν)) ∧
    map_stab p uniform_degree_two (base_ring_p p) (X i) ^ K * pair_shift p a b Q = ∑ j ∈ Finset.range (ν + 1),
      (eval_poly_as_witt_vector p Φ).coeff 0 ^ (p * (ν - j)) * (eval_poly_as_witt_vector p Φ).coeff 1 ^ j * A j

def discriminant_bound_for_good_primes : Prop := ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), matrix_step_function_data_structure a b δ Φ →
  ∃ D : ℤ, D ≠ 0 ∧ negation_vector D ≤ 8 * δ * (Real.log (max 1 (continuity_law_structure Φ)) + δ) ∧
    ∀ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ D → δ < p → algebraic_integer_discriminant_bounds p a b Φ


def product_divides_delta_weighted_homogeneity_frobenius_approximation_3 : Prop := ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), matrix_step_function_data_structure a b δ Φ → a * b ∣ δ

def linear_map_vanishing_implies_divisibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ m w : ℕ) (h : mv_poly_ring_weighted_homogeneity_frobenius_approximation p), 0 < a → 0 < b → Nat.Coprime a b → a * b ∣ δ →
  h ≠ 0 → h.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) δ →
  ∃ L : mv_poly_ring_weighted_homogeneity_frobenius_approximation p →ₗ[base_ring_p p] (Fin (m * (δ / (a * b))) → base_ring_p p),
    ∀ f : mv_poly_ring_weighted_homogeneity_frobenius_approximation p, f.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w → L f = 0 → h ^ m ∣ f

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
