import Proofs.charpoly_coefficient_bounds

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open Polynomial D

section
variable {K : Type} [Field K]
structure polynomial_system_hypotheses (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  coeff_of_eval2_result : nnreal_weighted_index a (a * N) G
  irreducible_of_monic_mod_maximal : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  ne : Δ ≠ 0
  nat_degree_eq : Δ.natDegree ≤ a * N * (N - 1)
  q_coeff_weighted : nnreal_weighted_index a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  omega_matrix_def : nnreal_weighted_index a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  norm_ratio_bound_special : coeff_derivative_sum c = coeff_derivative_sum G ^ p * point_to_local_hom p - G ^ (p - 1) * coeff_derivative_sum G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * coeff_derivative_sum G)) →
    h.natDegree + N < Δ.natDegree

def degree_shift_bound_irreducibility_height_bounds (p N : ℕ) : ℕ := p + (p + 2 * N - 1) / (2 * N)
def cost_structure (p a N : ℕ) (Δ : K[X]) (k : ℤ) (R R' : K[X][X]) : Prop :=
  nnreal_weighted_index a ((p * Δ.natDegree : ℕ) - k) R ∧ nnreal_weighted_index a ((p * Δ.natDegree : ℕ) - k - degree_shift_bound_irreducibility_height_bounds p N) R'
end

def ceiling_quotient_formula (p N : ℕ) : ℕ := (p + 8 * N - 1) / (8 * N)
def arithmetic_expression_p_a_N (p a N : ℕ) : ℕ := p * (a * N * (N - 1) + a + 2)

def closure_properties_root_height_bounds_3 : Prop := ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X])
  (Δ : K[X]), polynomial_system_hypotheses p a N G b c Δ →
  (∀ q qs vanishing_of_t_entries R R' : K[X][X], homogeneous_eval_membership_relation p G b c Δ q qs vanishing_of_t_entries R R' →
    homogeneous_eval_membership_relation p G b c Δ (wronskian_like_expression_root_height_bounds_3_3 G q - derivative G * point_to_local_hom p * vanishing_of_t_entries + coeff_derivative_sum G * X ^ (p - 1) * qs) (wronskian_like_expression_root_height_bounds_3_3 G qs) (wronskian_like_expression_root_height_bounds_3_3 G vanishing_of_t_entries)
      (wronskian_like_expression_root_height_bounds_3_3 G R - derivative G * point_to_local_hom p * R') (wronskian_like_expression_root_height_bounds_3_3 G R')) ∧
  (∀ w q qs vanishing_of_t_entries R R' : K[X][X], homogeneous_eval_membership_relation p G b c Δ q qs vanishing_of_t_entries R R' → homogeneous_eval_membership_relation p G b c Δ (w * q) (w * qs) (w * vanishing_of_t_entries) (w * R) (w * R')) ∧
  (∀ q qs vanishing_of_t_entries R R' q₂ h_vanishing_cond h_q2 R₂ R₂' : K[X][X], homogeneous_eval_membership_relation p G b c Δ q qs vanishing_of_t_entries R R' → homogeneous_eval_membership_relation p G b c Δ q₂ h_vanishing_cond h_q2 R₂ R₂' →
    homogeneous_eval_membership_relation p G b c Δ (q + q₂) (qs + h_vanishing_cond) (vanishing_of_t_entries + h_q2) (R + R₂) (R' + R₂')) ∧
  homogeneous_eval_membership_relation p G b c Δ 1 0 0 (C (Δ ^ p)) 0

def nondivisibility_under_bound : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), polynomial_system_hypotheses p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ R R' : K[X][X], ¬ G ∣ R' → ¬ G ∣ R' * wronskian_like_expression_root_height_bounds_3_3 G R - R * wronskian_like_expression_root_height_bounds_3_3 G R' - derivative G * point_to_local_hom p * R' ^ 2

def matrix_column_space : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), polynomial_system_hypotheses p a N G b c Δ → 30 * a * N ^ 2 < p →
  p * (N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}) (AdjoinRoot.mk G (coeff_derivative_sum G ^ p)))))

def existence_with_degree_constraints : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), polynomial_system_hypotheses p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∃ q qs vanishing_of_t_entries R R' : K[X][X], homogeneous_eval_membership_relation p G b c Δ q qs vanishing_of_t_entries R R' ∧ cost_structure p a N Δ ((ceiling_quotient_formula p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G ∣ R'
def rank_implies_existence : Prop := matrix_column_space → existence_with_degree_constraints

def nonvanishing_factorization : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), polynomial_system_hypotheses p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ t0 s0 t1 : K, eval_polynomial_at_pair G t0 s0 = 0 → Δ.eval t0 ≠ 0 →
    ∃ q qs vanishing_of_t_entries R R' : K[X][X], homogeneous_eval_membership_relation p G b c Δ q qs vanishing_of_t_entries R R' ∧ cost_structure p a N Δ (ceiling_quotient_formula p N : ℤ) R R' ∧
      eval_polynomial_at_pair R t0 s0 + eval_polynomial_at_pair R' t0 s0 * t1 ≠ 0
def main_conclusion_chain_proposition : Prop := existence_with_degree_constraints → closure_properties_root_height_bounds_3 → nondivisibility_under_bound → nonvanishing_factorization

def coefficient_congruence_refinement : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), polynomial_system_hypotheses p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ q qs vanishing_of_t_entries R R' : K[X][X], homogeneous_eval_membership_relation p G b c Δ q qs vanishing_of_t_entries R R' → cost_structure p a N Δ 0 R R' →
    ∃ q' h_q_exists_7 h_q_prime : K[X][X], homogeneous_eval_membership_relation p G b c Δ q' h_q_exists_7 h_q_prime R R' ∧ nnreal_weighted_index a (arithmetic_expression_p_a_N p a N : ℕ) q' ∧
      nnreal_weighted_index a ((p * Δ.natDegree + a * (N - 1) : ℕ) : ℤ) h_q_exists_7 ∧ nnreal_weighted_index a ((arithmetic_expression_p_a_N p a N : ℤ) - 2 * p) h_q_prime

end bounded_height_framework.irreducibility_height_bounds
