import Proofs.root_height_complexity_bound
import Proofs.polynomial_divisibility_conditions

noncomputable section
namespace bounded_height_framework.D
open Polynomial NumberField

section Ring
variable {R : Type} [CommRing R]

def degree_bound_root_height_bounds_3 (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def partial_derivative_x (u : R[X][X]) : R[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def wronskian_inner (G u : R[X][X]) : R[X][X] := derivative G * partial_derivative_x u - partial_derivative_x G * derivative u

def eval_substitute (G : (MvPolynomial (Fin 2) R)[X]) : R[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : R[X]), (Polynomial.X : R[X])]).toRingHom

def index_pair_decode (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

def monomial_pair_root_height_bounds_3 (e : ℕ × ℕ) : R[X][X] := monomial e.1 (monomial e.2 1)

def evaluate_at (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

def wronskian_outer (G u : R[X][X]) : R[X][X] := derivative G * wronskian_inner G u - u * wronskian_inner G (derivative G)

def dimension_bound_upper (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)

def dimension_bound_lower (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)

def big_matrix_root_height_bounds_3 (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((3 * N + 1) * (3 * a * N + 1))) (Fin (dimension_bound_upper a N)) R := fun o c =>
  evaluate_at (Fin.addCases (motive := fun _ => R[X][X]) (fun curry_pair => wronskian_outer G (monomial_pair_root_height_bounds_3 (index_pair_decode (N - 1) (a * N) curry_pair)))
    (fun option_indexed_sequence => -(G * monomial_pair_root_height_bounds_3 (index_pair_decode (2 * N) (2 * a * N) option_indexed_sequence))) c) (index_pair_decode (3 * N) (3 * a * N) o)

def small_matrix (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((2 * N + 1) * (2 * a * N + 1))) (Fin (dimension_bound_lower a N)) R := fun o c =>
  evaluate_at (Fin.addCases (motive := fun _ => R[X][X]) (fun embed_real_to_complex_complex_exponential_fundamentals => monomial_pair_root_height_bounds_3 (index_pair_decode (N - 1) (a * N) embed_real_to_complex_complex_exponential_fundamentals) * G)
    (fun cayley_transform_cayley_transform_exponential => monomial_pair_root_height_bounds_3 (index_pair_decode (N - 1) (a * N) cayley_transform_cayley_transform_exponential) * derivative G) c) (index_pair_decode (2 * N) (2 * a * N) o)
end Ring

def wronskian_equation {K : Type} [Field K] (G u w : K[X][X]) : Prop :=
  derivative G * wronskian_like_expression_root_height_bounds_3_2 G u - u * wronskian_like_expression_root_height_bounds_3_2 G (derivative G) = G * w

def main_rank_conjecture : Prop :=
  ∀ (a N : ℕ) (R : Type) [CommRing R] (G : R[X][X]) (K : Type) [Field K] (φ : R →+* K), 1 ≤ N →
    degree_bound_root_height_bounds_3 N (a * N) (G.map (mapRingHom φ)) →
    ((∀ u w : K[X][X], degree_bound_root_height_bounds_3 (N - 1) (a * N) u → degree_bound_root_height_bounds_3 (2 * N) (2 * a * N) w → wronskian_equation (G.map (mapRingHom φ)) u w →
        w = 0 ∧ ∃ c : K, u = C (C c) * derivative (G.map (mapRingHom φ))) →
      dimension_bound_upper a N ≤ ((big_matrix_root_height_bounds_3 a N G).map φ).rank + 1) ∧
    (derivative (G.map (mapRingHom φ)) ≠ 0 → ∀ u w : K[X][X], degree_bound_root_height_bounds_3 (N - 1) (a * N) u → degree_bound_root_height_bounds_3 (2 * N) (2 * a * N) w →
      wronskian_equation (G.map (mapRingHom φ)) u w → (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative (G.map (mapRingHom φ))) →
      ((big_matrix_root_height_bounds_3 a N G).map φ).rank + 2 ≤ dimension_bound_upper a N) ∧
    ((∀ x y : K[X][X], degree_bound_root_height_bounds_3 (N - 1) (a * N) x → degree_bound_root_height_bounds_3 (N - 1) (a * N) y →
        x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → x = 0 ∧ y = 0) →
      dimension_bound_lower a N ≤ ((small_matrix a N G).map φ).rank) ∧
    (∀ x y : K[X][X], degree_bound_root_height_bounds_3 (N - 1) (a * N) x → degree_bound_root_height_bounds_3 (N - 1) (a * N) y →
      x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → (x ≠ 0 ∨ y ≠ 0) →
      ((small_matrix a N G).map φ).rank < dimension_bound_lower a N)

def irreducible_specialization : Prop :=
  irreducible_separability_statement_root_height_bounds_3_2 → ∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (G : L[X][X]), G.Monic → G.natDegree = N → 1 ≤ N →
    Irreducible (G.map (mapRingHom (algebraMap L (AlgebraicClosure L)))) →
    (∀ u w : L[X][X], u.natDegree ≤ N - 1 → wronskian_equation G u w → w = 0 ∧ ∃ c : L, u = C (C c) * derivative G) ∧
    (∀ x y : L[X][X], y.natDegree < N → x * G + y * derivative G = 0 → x = 0 ∧ y = 0)

def factorization_derivative_condition : Prop :=
  valuation_factor_preservation → ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
    G₁.Monic → G₂.Monic → 1 ≤ G₁.natDegree → 1 ≤ G₂.natDegree → G.natDegree = N → N < p → nnreal_weighted_index a (a * N : ℕ) G →
    derivative G ≠ 0 ∧
    ((∃ u w : K[X][X], degree_bound_root_height_bounds_3 (N - 1) (a * N) u ∧ degree_bound_root_height_bounds_3 (2 * N) (2 * a * N) w ∧ wronskian_equation G u w ∧
        (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative G)) ∨
      (∃ x y : K[X][X], degree_bound_root_height_bounds_3 (N - 1) (a * N) x ∧ degree_bound_root_height_bounds_3 (N - 1) (a * N) y ∧ x * G + y * derivative G = 0 ∧
        (x ≠ 0 ∨ y ≠ 0)))

def house_bound_coefficient_root_height_bounds_3 (a N : ℕ) : ℕ := 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

def height_log_bound_property : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ : ℝ), 0 ≤ Λ →
    monic_homogeneous_degree_structure a N index_type_b_index_type_construction → (∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    (∀ i j, Real.log (max 1 (house ((big_matrix_root_height_bounds_3 a N (eval_substitute index_type_b_index_type_construction) i j : 𝓞 F) : F))) ≤ 2 * Λ + Real.log (house_bound_coefficient_root_height_bounds_3 a N)) ∧
    (∀ i j, Real.log (max 1 (house ((small_matrix a N (eval_substitute index_type_b_index_type_construction) i j : 𝓞 F) : F))) ≤ 2 * Λ + Real.log (house_bound_coefficient_root_height_bounds_3 a N))

end bounded_height_framework.D
