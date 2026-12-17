module
public import Proofs.separable_char_p_valuation

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

section Algebra

variable {R S : Type} [CommRing R] [CommRing S]

def poly_degree_le (d : ℕ) (q : R[X][Y]) : Prop :=
  ∀ i j : ℕ, (q.coeff j).coeff i ≠ 0 → i + j ≤ d

def poly_homogeneous_eval [Algebra R S] (d : ℕ) (q : R[X][Y]) (w u v : S) : S :=
  ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
    algebraMap R S ((q.coeff j).coeff i) * u ^ i * v ^ j * w ^ (d - i - j)

def char_not_divides_up_to_c (R : Type) [CommRing R] (c : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ c → (i : R) ≠ 0

def weighted_sum_eval_linear_recurrence_and_polynomial_bounds {io : Type} [Fintype io] {c : ℕ} (e : io → S) (la : io → Fin (c + 1)) : S :=
  ∑ a, ((la a : ℕ) : S) * e a

def homogeneous_submodule_image (R : Type) [CommRing R] [Algebra R S] {io : Type} (e : io → S) (m : ℕ) :
    Submodule R S :=
  (MvPolynomial.homogeneousSubmodule io R m).map (MvPolynomial.aeval e).toLinearMap

def discriminant_resultant_linear_recurrence_and_polynomial_bounds (n : ℕ) (G : R[X][Y]) : R[X] :=
  resultant G (derivative G) n (n - 1)

def charpoly_modular_matrix [Algebra ℚ R] (r : ℕ) (B : R[X]) : R[X] :=
  Matrix.charpoly (Matrix.of fun i j : Fin r =>
    ((B * X ^ (j : ℕ)) %ₘ (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B)).coeff i)

def iterated_composition [Algebra ℚ R] : ℕ → R[X] → R[X]
  | 0, _ => X
  | r + 1, B => (iterated_composition r (charpoly_modular_matrix r B)).comp B

def iterated_eval_sequence [Algebra ℚ R] : (r : ℕ) → R[X] → Fin r → R
  | 0, _ => Fin.elim0
  | r + 1, B => Fin.cons ((iterated_composition r (charpoly_modular_matrix r B)).eval 0) (iterated_eval_sequence r (charpoly_modular_matrix r B))

def reversed_polynomial {F : Type} [Field F] (r : ℕ) (N : F[X]) : F[X] :=
  X ^ (r - N.natDegree) * (N * C N.leadingCoeff⁻¹)

end Algebra

section step_function_structure_matrix_step_filtration_foundations

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def valuation_exponential_condition (A : derivation_structure_standard_etale_charts k L) (s : L) (P : place_type_measure_minkowski_constructions k L) : Prop :=
  P.1 s = WithZero.exp (A P)

structure transcendental_pair_structure (x y : L) (G : k[X][Y]) : Prop where
  transcendental : Transcendental k x
  monic : G.Monic
  aeval_eq_zero : aevalAeval x y G = 0
  adjoin_conjugate_ranges_is_top : adjoin k {x, y} = ⊤
  natDegree_eq : G.natDegree = finrank k⟮x⟯ L

def valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (x y : L) (G : k[X][Y]) (P : place_type_measure_minkowski_constructions k L) : Prop :=
  P.1 x ≤ 1 ∧ P.1 (aevalAeval x y (derivative G)) = 1

def ratio_first_second (s : Fin 3 → L) : L := s 1 / s 0

def ratio_first_third (s : Fin 3 → L) : L := s 2 / s 0

structure triple_valuation_structure (A : derivation_structure_standard_etale_charts k L) (s : Fin 3 → L) : Prop where
  mem : ∀ i, s i ∈ bounded_element_submodule A
  free : ∀ P, valuation_exponential_condition A (s 0) P ∨ valuation_exponential_condition A (s 1) P
  transcendental : Transcendental k (ratio_first_second s)
  adjoin_conjugate_ranges_is_top : adjoin k {ratio_first_second s, ratio_first_third s} = ⊤

structure full_triple_polynomial_structure (A : derivation_structure_standard_etale_charts k L) (s : Fin 3 → L) (G : k[X][Y]) : Prop extends triple_valuation_structure A s where
  half_module : transcendental_pair_structure (ratio_first_second s) (ratio_first_third s) G
  poly_degree_le_2 : poly_degree_le G.natDegree G
  coordinate_field_transcendental_separable : dual_separation_condition k (ratio_first_second s)

def scaled_derivative_evaluation (s : Fin 3 → L) (G : k[X][Y]) : L :=
  s 0 ^ G.natDegree * aevalAeval (ratio_first_second s) (ratio_first_third s) (derivative G)

def triple_weighted_sum_linear_recurrence_and_polynomial_bounds {io : Type} [Fintype io] {c : ℕ} (e : io → L) (la : Fin 3 → io → Fin (c + 1)) :
    Fin 3 → L :=
  fun i => weighted_sum_eval_linear_recurrence_and_polynomial_bounds e (la i)

end step_function_structure_matrix_step_filtration_foundations

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
