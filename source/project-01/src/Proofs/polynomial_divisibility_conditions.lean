import Proofs.root_height_bounds_2

noncomputable section
namespace bounded_height_framework_2.D
open Polynomial

section
variable {K : Type} [Field K]
def weight_data (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop := ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n
def pullback_section (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)
def empty_columns_is_zero (G u : K[X][X]) : K[X][X] := derivative G * pullback_section u - pullback_section G * derivative u
abbrev prod_type_decidable (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure main_structural_hypotheses (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  coeff_of_eval2_result : weight_data a (a * N) G
  join_adjoin_refinement : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  nat_degree_eq_2 : Δ.natDegree = a * N * (N - 1)
  bound_n_H : weight_data a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  continuous_scaled_log_max : weight_data a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  bound_card_product_function_space : pullback_section c = pullback_section G ^ p * prod_type_decidable p - G ^ (p - 1) * pullback_section G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * pullback_section G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def homogeneous_eval_membership_relation (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs vanishing_of_t_entries R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * vanishing_of_t_entries - b ^ p * pullback_section G ^ p * qs - R'

def cost_structure (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  weight_data a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧ weight_data a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'
end

def nat_index_eq (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def auxiliary_weight_bounds : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), weight_data a n u → weight_data a m v → weight_data a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), weight_data a n u → weight_data a n v → weight_data a n (u + v) ∧ weight_data a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → weight_data a n u → weight_data a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), weight_data a n u → weight_data a (n - 1) (pullback_section u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), weight_data a n u → weight_data a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → weight_data a (a * N) G → weight_data a n u →
    weight_data a n (u %ₘ G) ∧ weight_data a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 → (weight_data a (n + h.natDegree) (C h * u) ↔ weight_data a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), weight_data a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def closure_properties_root_height_bounds_3 : Prop := ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]),
  main_structural_hypotheses p a N G b c Δ →
  (∀ q qs vanishing_of_t_entries R R' : K[X][X], homogeneous_eval_membership_relation p G b c Δ q qs vanishing_of_t_entries R R' →
    homogeneous_eval_membership_relation p G b c Δ (empty_columns_is_zero G q - derivative G * prod_type_decidable p * vanishing_of_t_entries + pullback_section G * X ^ (p - 1) * qs) (empty_columns_is_zero G qs) (empty_columns_is_zero G vanishing_of_t_entries)
      (empty_columns_is_zero G R - derivative G * prod_type_decidable p * R') (empty_columns_is_zero G R')) ∧
  (∀ w q qs vanishing_of_t_entries R R' : K[X][X], homogeneous_eval_membership_relation p G b c Δ q qs vanishing_of_t_entries R R' → homogeneous_eval_membership_relation p G b c Δ (w * q) (w * qs) (w * vanishing_of_t_entries) (w * R) (w * R')) ∧
  (∀ q qs vanishing_of_t_entries R R' q₂ h_vanishing_cond h_q2 R₂ R₂' : K[X][X], homogeneous_eval_membership_relation p G b c Δ q qs vanishing_of_t_entries R R' → homogeneous_eval_membership_relation p G b c Δ q₂ h_vanishing_cond h_q2 R₂ R₂' →
    homogeneous_eval_membership_relation p G b c Δ (q + q₂) (qs + h_vanishing_cond) (vanishing_of_t_entries + h_q2) (R + R₂) (R' + R₂')) ∧
  homogeneous_eval_membership_relation p G b c Δ 1 0 0 (C (Δ ^ p)) 0

def nondivisibility_under_bound : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), main_structural_hypotheses p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ R R' : K[X][X], ¬ G ∣ R' → ¬ G ∣ R' * empty_columns_is_zero G R - R * empty_columns_is_zero G R' - derivative G * prod_type_decidable p * R' ^ 2

def valuation_factor_preservation : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ → G₁.Monic → G₂.Monic →
  G.natDegree = N → weight_data a (a * N : ℕ) G → weight_data a (a * G₁.natDegree : ℕ) G₁ ∧ weight_data a (a * G₂.natDegree : ℕ) G₂

end bounded_height_framework_2.D
