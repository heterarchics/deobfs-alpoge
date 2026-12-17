import Proofs.homogeneous_poly_degree_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open Polynomial

section
variable {K : Type} [Field K]

def weighted_degree_bound_root_height_bound_homogenization_3 (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop :=
  ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n

def formal_derivative_x (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)

def iterated_mod_degree_shift (G u : K[X][X]) : K[X][X] := derivative G * formal_derivative_x u - formal_derivative_x G * derivative u

abbrev c_x_pow_p_minus_one (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure setup_conditions_root_height_bound_homogenization (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  valuation_property_2 : weighted_degree_bound_root_height_bound_homogenization_3 a (a * N) G
  irreducible : Irreducible G
  discriminant_formula_via_norm_derivative : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  h_nat_degree_eq : Δ.natDegree = a * N * (N - 1)
  valuation_property : weighted_degree_bound_root_height_bound_homogenization_3 a (a * (N - 1) * (N - 1)) b
  divisibility_condition : G ∣ C Δ - b * derivative G
  val_prop_x : weighted_degree_bound_root_height_bound_homogenization_3 a (p * a * N) c
  deriv_eq_x : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  formal_deriv_rule : formal_derivative_x c = formal_derivative_x G ^ p * c_x_pow_p_minus_one p - G ^ (p - 1) * formal_derivative_x G
  factorization_bound : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ →
    h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * formal_derivative_x G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def divisibility_pair (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs vanishing_of_t_entries R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * vanishing_of_t_entries - b ^ p * formal_derivative_x G ^ p * qs - R'

def degree_bound_pair (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  weighted_degree_bound_root_height_bound_homogenization_3 a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧
    weighted_degree_bound_root_height_bound_homogenization_3 a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'

def eval_pair_root_height_bound_homogenization (u : K[X][X]) (t0 s0 : K) : K := (u.eval (C s0)).eval t0

end

def ceil_ratio_p_over_4N (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def degree_param_root_height_bound_homogenization (p a N : ℕ) : ℕ := p * (a * N + 2)

def valuation_axioms_root_height_bound_homogenization : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), weighted_degree_bound_root_height_bound_homogenization_3 a n u → weighted_degree_bound_root_height_bound_homogenization_3 a m v → weighted_degree_bound_root_height_bound_homogenization_3 a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), weighted_degree_bound_root_height_bound_homogenization_3 a n u → weighted_degree_bound_root_height_bound_homogenization_3 a n v →
    weighted_degree_bound_root_height_bound_homogenization_3 a n (u + v) ∧ weighted_degree_bound_root_height_bound_homogenization_3 a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → weighted_degree_bound_root_height_bound_homogenization_3 a n u → weighted_degree_bound_root_height_bound_homogenization_3 a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), weighted_degree_bound_root_height_bound_homogenization_3 a n u → weighted_degree_bound_root_height_bound_homogenization_3 a (n - 1) (formal_derivative_x u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), weighted_degree_bound_root_height_bound_homogenization_3 a n u → weighted_degree_bound_root_height_bound_homogenization_3 a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → weighted_degree_bound_root_height_bound_homogenization_3 a (a * N) G →
    weighted_degree_bound_root_height_bound_homogenization_3 a n u → weighted_degree_bound_root_height_bound_homogenization_3 a n (u %ₘ G) ∧ weighted_degree_bound_root_height_bound_homogenization_3 a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 →
    (weighted_degree_bound_root_height_bound_homogenization_3 a (n + h.natDegree) (C h * u) ↔ weighted_degree_bound_root_height_bound_homogenization_3 a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), weighted_degree_bound_root_height_bound_homogenization_3 a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def factor_valuation_axiom : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
  G₁.Monic → G₂.Monic → G.natDegree = N → weighted_degree_bound_root_height_bound_homogenization_3 a (a * N : ℕ) G →
  weighted_degree_bound_root_height_bound_homogenization_3 a (a * G₁.natDegree : ℕ) G₁ ∧ weighted_degree_bound_root_height_bound_homogenization_3 a (a * G₂.natDegree : ℕ) G₂

def main_finrank_bound : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]), setup_conditions_root_height_bound_homogenization p a N G b c Δ → 12 * a * N ^ 2 < p →
  p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)})
      (AdjoinRoot.mk G (formal_derivative_x G ^ p)))))

end multivariate_polynomial_homogeneous.heights_valuations_kahler
