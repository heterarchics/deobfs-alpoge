import Proofs.polynomial_divisibility_conditions

noncomputable section
namespace bounded_height_framework.D
open Polynomial

def eval_polynomial_at_pair {K : Type} [Field K] (u : K[X][X]) (t0 s0 : K) : K := (u.eval (C s0)).eval t0

def weight_diagonal_matrix (p a N : ℕ) : ℕ := p * (a * N + 2)

def charpoly_coeff_degree_bound : Prop := ∀ (K : Type) [Field K] (a N n : ℕ) (G u : K[X][X]) (hG : G.Monic), G.natDegree = N →
  p_adic_condition a (a * N : ℕ) G → p_adic_condition a (n : ℕ) u → ∀ i ≤ N,
    ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly.coeff (N - i)).natDegree ≤ i * n

def matrix_column_space : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), main_structural_hypotheses p a N G b c Δ → 12 * a * N ^ 2 < p →
  p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}) (AdjoinRoot.mk G (dot_product_eval G ^ p)))))

def existence_factorization_nondivisible : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), main_structural_hypotheses p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∃ q qs finite_tiling_existence R R' : K[X][X], structure_lt_m p G b c Δ q qs finite_tiling_existence R R' ∧ theta_function_properties_trace_identities_and_valuation_bounds p a N ((matrix_right_inverse p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G ∣ R'

def nonvanishing_factorization : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), main_structural_hypotheses p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ t0 s0 t1 : K, eval_polynomial_at_pair G t0 s0 = 0 → Δ.eval t0 ≠ 0 →
    ∃ q qs finite_tiling_existence R R' : K[X][X], structure_lt_m p G b c Δ q qs finite_tiling_existence R R' ∧ theta_function_properties_trace_identities_and_valuation_bounds p a N (matrix_right_inverse p N : ℤ) R R' ∧
      eval_polynomial_at_pair R t0 s0 + eval_polynomial_at_pair R' t0 s0 * t1 ≠ 0

def coefficient_congruence_refinement : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), main_structural_hypotheses p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ q qs finite_tiling_existence R R' : K[X][X], structure_lt_m p G b c Δ q qs finite_tiling_existence R R' → theta_function_properties_trace_identities_and_valuation_bounds p a N 0 R R' →
    ∃ q' h_q_exists_8 h_q_prime : K[X][X], structure_lt_m p G b c Δ q' h_q_exists_8 h_q_prime R R' ∧ p_adic_condition a (weight_diagonal_matrix p a N : ℕ) q' ∧
      p_adic_condition a ((weight_diagonal_matrix p a N : ℤ) - (a + 1) * p) h_q_exists_8 ∧ p_adic_condition a ((weight_diagonal_matrix p a N : ℤ) - 2 * p) h_q_prime

end bounded_height_framework.D
