import Proofs.poly_system_height_bounds

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open Polynomial
open bounded_height_framework.D hiding polynomial_system_hypotheses cost_structure ceiling_quotient_formula arithmetic_expression_p_a_N closure_properties_root_height_bounds_3 nondivisibility_under_bound matrix_column_space existence_with_degree_constraints nonvanishing_factorization coefficient_congruence_refinement

theorem polynomial_system_hypotheses.degree_bound_from_conditions {K : Type} [Field K] {p a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (h : polynomial_system_hypotheses p a N G b c Δ) :
    N < Δ.natDegree := by
  obtain ⟨u, v, hR⟩ := h.R
  simpa using hR 1 (one_dvd _) (one_dvd _)

theorem scaled_coordinate_projection_upper_bound (p N : ℕ) (hN : N ≠ 0) : 2 * (N * degree_shift_bound_irreducibility_height_bounds p N) ≤ 2 * (N * p) + p + 2 * N := by
  have h := Nat.div_mul_le_self (p + 2 * N - 1) (2 * N)
  have e : 2 * (N * degree_shift_bound_irreducibility_height_bounds p N) = 2 * (N * p) + (p + 2 * N - 1) / (2 * N) * (2 * N) := by unfold degree_shift_bound_irreducibility_height_bounds; ring
  omega

def main_existence_proposition_irreducibility_height_bounds : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), polynomial_system_hypotheses p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ q qs vanishing_of_t_entries R R' : K[X][X], homogeneous_eval_membership_relation p G b c Δ q qs vanishing_of_t_entries R R' → cost_structure p a N Δ 0 R R' →
    ∃ q' h_q_exists_7 h_q_prime ρ : K[X][X], homogeneous_eval_membership_relation p G b c Δ q' h_q_exists_7 h_q_prime R R' ∧ nnreal_weighted_index a (D.arithmetic_expression_p_a_N p a N : ℕ) q' ∧
      nnreal_weighted_index a ((D.arithmetic_expression_p_a_N p a N : ℤ) - (a + 1) * p) h_q_exists_7 ∧ nnreal_weighted_index a ((D.arithmetic_expression_p_a_N p a N : ℤ) - 2 * p) h_q_prime ∧
      nnreal_weighted_index a (((p * Δ.natDegree : ℕ) : ℤ) + a * ((N : ℤ) - 1)) ρ ∧ G ∣ C (Δ ^ p) * q' - (R + c * ρ) ∧
      G ∣ C (Δ ^ p) * h_q_exists_7 - derivative G ^ p * ρ ∧ G ∣ C (Δ ^ p) * h_q_prime - (R' + coeff_derivative_sum G ^ p * ρ)

end bounded_height_framework.irreducibility_height_bounds
