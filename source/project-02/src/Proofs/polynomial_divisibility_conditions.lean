import Proofs.root_height_bounds_4

noncomputable section
namespace bounded_height_framework.D
open Polynomial

section
variable {K : Type} [Field K]
def nnreal_weighted_index (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop := ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n
def coeff_derivative_sum (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)
def wronskian_like_expression_root_height_bounds_3_3 (G u : K[X][X]) : K[X][X] := derivative G * coeff_derivative_sum u - coeff_derivative_sum G * derivative u
abbrev constant_x_pow_p_minus_1 (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure main_structural_hypotheses (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  coeff_of_eval2_result : nnreal_weighted_index a (a * N) G
  irreducible_of_monic_mod_maximal : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  nat_degree_eq_2 : Δ.natDegree = a * N * (N - 1)
  bound_n_H : nnreal_weighted_index a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  omega_matrix_def : nnreal_weighted_index a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  norm_ratio_bound_special : coeff_derivative_sum c = coeff_derivative_sum G ^ p * constant_x_pow_p_minus_1 p - G ^ (p - 1) * coeff_derivative_sum G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * coeff_derivative_sum G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def homogeneous_eval_membership_relation (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs vanishing_of_t_entries R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * vanishing_of_t_entries - b ^ p * coeff_derivative_sum G ^ p * qs - R'

def bounded_val_structure (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  nnreal_weighted_index a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧ nnreal_weighted_index a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'
end

def ceiling_quotient_formula (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def valuation_axioms_root_height_bounds_3 : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), nnreal_weighted_index a n u → nnreal_weighted_index a m v → nnreal_weighted_index a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), nnreal_weighted_index a n u → nnreal_weighted_index a n v → nnreal_weighted_index a n (u + v) ∧ nnreal_weighted_index a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → nnreal_weighted_index a n u → nnreal_weighted_index a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), nnreal_weighted_index a n u → nnreal_weighted_index a (n - 1) (coeff_derivative_sum u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), nnreal_weighted_index a n u → nnreal_weighted_index a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → nnreal_weighted_index a (a * N) G → nnreal_weighted_index a n u →
    nnreal_weighted_index a n (u %ₘ G) ∧ nnreal_weighted_index a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 → (nnreal_weighted_index a (n + h.natDegree) (C h * u) ↔ nnreal_weighted_index a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), nnreal_weighted_index a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def closure_properties_root_height_bounds_3 : Prop := ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]),
  main_structural_hypotheses p a N G b c Δ →
  (∀ q qs vanishing_of_t_entries R R' : K[X][X], homogeneous_eval_membership_relation p G b c Δ q qs vanishing_of_t_entries R R' →
    homogeneous_eval_membership_relation p G b c Δ (wronskian_like_expression_root_height_bounds_3_3 G q - derivative G * constant_x_pow_p_minus_1 p * vanishing_of_t_entries + coeff_derivative_sum G * X ^ (p - 1) * qs) (wronskian_like_expression_root_height_bounds_3_3 G qs) (wronskian_like_expression_root_height_bounds_3_3 G vanishing_of_t_entries)
      (wronskian_like_expression_root_height_bounds_3_3 G R - derivative G * constant_x_pow_p_minus_1 p * R') (wronskian_like_expression_root_height_bounds_3_3 G R')) ∧
  (∀ w q qs vanishing_of_t_entries R R' : K[X][X], homogeneous_eval_membership_relation p G b c Δ q qs vanishing_of_t_entries R R' → homogeneous_eval_membership_relation p G b c Δ (w * q) (w * qs) (w * vanishing_of_t_entries) (w * R) (w * R')) ∧
  (∀ q qs vanishing_of_t_entries R R' q₂ h_vanishing_cond_2 h_q2 R₂ R₂' : K[X][X], homogeneous_eval_membership_relation p G b c Δ q qs vanishing_of_t_entries R R' → homogeneous_eval_membership_relation p G b c Δ q₂ h_vanishing_cond_2 h_q2 R₂ R₂' →
    homogeneous_eval_membership_relation p G b c Δ (q + q₂) (qs + h_vanishing_cond_2) (vanishing_of_t_entries + h_q2) (R + R₂) (R' + R₂')) ∧
  homogeneous_eval_membership_relation p G b c Δ 1 0 0 (C (Δ ^ p)) 0

def nondivisibility_under_bound : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), main_structural_hypotheses p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ R R' : K[X][X], ¬ G ∣ R' → ¬ G ∣ R' * wronskian_like_expression_root_height_bounds_3_3 G R - R * wronskian_like_expression_root_height_bounds_3_3 G R' - derivative G * constant_x_pow_p_minus_1 p * R' ^ 2

def valuation_factor_preservation : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ → G₁.Monic → G₂.Monic →
  G.natDegree = N → nnreal_weighted_index a (a * N : ℕ) G → nnreal_weighted_index a (a * G₁.natDegree : ℕ) G₁ ∧ nnreal_weighted_index a (a * G₂.natDegree : ℕ) G₂

end bounded_height_framework.D
