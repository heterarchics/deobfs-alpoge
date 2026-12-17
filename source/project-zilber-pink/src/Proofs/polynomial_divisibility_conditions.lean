import Proofs.root_height_bounds_2

noncomputable section
namespace bounded_height_framework.D
open Polynomial

section
variable {K : Type} [Field K]
def p_adic_condition (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop := ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n
def dot_product_eval (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)
def zero_linear_map (G u : K[X][X]) : K[X][X] := derivative G * dot_product_eval u - dot_product_eval G * derivative u
abbrev top_level_sigma_equals_base (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure main_structural_hypotheses (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  coeff_of_eval2_result : p_adic_condition a (a * N) G
  divisor_x_is_variable : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  nat_degree_eq : Δ.natDegree = a * N * (N - 1)
  bound_n_H : p_adic_condition a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  omega_matrix_def : p_adic_condition a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  matrix_entry_bound_conjTranspose : dot_product_eval c = dot_product_eval G ^ p * top_level_sigma_equals_base p - G ^ (p - 1) * dot_product_eval G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * dot_product_eval G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def structure_lt_m (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs finite_tiling_existence R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * finite_tiling_existence - b ^ p * dot_product_eval G ^ p * qs - R'

def theta_function_properties_trace_identities_and_valuation_bounds (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  p_adic_condition a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧ p_adic_condition a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'
end

def matrix_right_inverse (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def auxiliary_weight_bounds : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), p_adic_condition a n u → p_adic_condition a m v → p_adic_condition a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), p_adic_condition a n u → p_adic_condition a n v → p_adic_condition a n (u + v) ∧ p_adic_condition a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → p_adic_condition a n u → p_adic_condition a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), p_adic_condition a n u → p_adic_condition a (n - 1) (dot_product_eval u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), p_adic_condition a n u → p_adic_condition a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → p_adic_condition a (a * N) G → p_adic_condition a n u →
    p_adic_condition a n (u %ₘ G) ∧ p_adic_condition a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 → (p_adic_condition a (n + h.natDegree) (C h * u) ↔ p_adic_condition a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), p_adic_condition a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def closure_properties_root_height_bounds_3 : Prop := ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]),
  main_structural_hypotheses p a N G b c Δ →
  (∀ q qs finite_tiling_existence R R' : K[X][X], structure_lt_m p G b c Δ q qs finite_tiling_existence R R' →
    structure_lt_m p G b c Δ (zero_linear_map G q - derivative G * top_level_sigma_equals_base p * finite_tiling_existence + dot_product_eval G * X ^ (p - 1) * qs) (zero_linear_map G qs) (zero_linear_map G finite_tiling_existence)
      (zero_linear_map G R - derivative G * top_level_sigma_equals_base p * R') (zero_linear_map G R')) ∧
  (∀ w q qs finite_tiling_existence R R' : K[X][X], structure_lt_m p G b c Δ q qs finite_tiling_existence R R' → structure_lt_m p G b c Δ (w * q) (w * qs) (w * finite_tiling_existence) (w * R) (w * R')) ∧
  (∀ q qs finite_tiling_existence R R' q₂ h_vanishing_cond h_q2 R₂ R₂' : K[X][X], structure_lt_m p G b c Δ q qs finite_tiling_existence R R' → structure_lt_m p G b c Δ q₂ h_vanishing_cond h_q2 R₂ R₂' →
    structure_lt_m p G b c Δ (q + q₂) (qs + h_vanishing_cond) (finite_tiling_existence + h_q2) (R + R₂) (R' + R₂')) ∧
  structure_lt_m p G b c Δ 1 0 0 (C (Δ ^ p)) 0

def nondivisibility_under_bound : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), main_structural_hypotheses p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ R R' : K[X][X], ¬ G ∣ R' → ¬ G ∣ R' * zero_linear_map G R - R * zero_linear_map G R' - derivative G * top_level_sigma_equals_base p * R' ^ 2

def valuation_factor_preservation : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ → G₁.Monic → G₂.Monic →
  G.natDegree = N → p_adic_condition a (a * N : ℕ) G → p_adic_condition a (a * G₁.natDegree : ℕ) G₁ ∧ p_adic_condition a (a * G₂.natDegree : ℕ) G₂

end bounded_height_framework.D
