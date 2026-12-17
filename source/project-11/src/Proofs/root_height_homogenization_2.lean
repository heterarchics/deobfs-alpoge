import Proofs.wronskian_homogenization_setup

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open Polynomial

abbrev mv_poly_fin3_fin2_root_height_bound_homogenization (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K

def witt_vector_generator_root_height_bound_homogenization (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (mv_poly_fin3_fin2_root_height_bound_homogenization K) :=
  fun j => WittVector.mk p fun i =>
    if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0

def lift_to_power_ring (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] mv_poly_fin3_fin2_root_height_bound_homogenization K :=
  MvPolynomial.rename fun j => (j, 0)

def weight_vector_a_root_height_bound_homogenization (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]

def combined_weight (a p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p)
    * weight_vector_a_root_height_bound_homogenization a v.1

def eval_G_at_X1 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

section
variable {K : Type} [Field K]

def aeval_delta_to_polynomial (Δ : bounded_height_framework.D.analytic_growth_bounds K) : K[X] := MvPolynomial.aeval ![(1 : K[X]),
    (Polynomial.X : K[X])] Δ

def alg_hom_option_elim (G : (bounded_height_framework.D.analytic_growth_bounds K)[X]) : K[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom

def aeval_C0_to_bivariate (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C
    (Polynomial.X : K[X])] C0

def expand_u_to_mvpoly (a e : ℕ) (u : K[X][X]) : mv_poly_fin3_fin2_root_height_bound_homogenization K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : mv_poly_fin3_fin2_root_height_bound_homogenization K) *
    MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i

def cross_difference_poly (p : ℕ) : mv_poly_fin3_fin2_root_height_bound_homogenization K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) -
    MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)

def binomial_type_polynomial (p a : ℕ) : mv_poly_fin3_fin2_root_height_bound_homogenization K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) -
    (a : mv_poly_fin3_fin2_root_height_bound_homogenization K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)

def weighted_sum_polynomial_root_height_bound_homogenization (p a N : ℕ) (q qs vanishing_of_t_entries : K[X][X]) : mv_poly_fin3_fin2_root_height_bound_homogenization K :=
  expand_u_to_mvpoly a (degree_param_root_height_bound_homogenization p a N) q +
    expand_u_to_mvpoly a (degree_param_root_height_bound_homogenization p a N - (a + 1) * p) qs * binomial_type_polynomial p a +
    expand_u_to_mvpoly a (degree_param_root_height_bound_homogenization p a N - 2 * p) vanishing_of_t_entries * cross_difference_poly p

end

def recurrence_sequence {B : Type} [CommRing B] (modified_derivative_sequence : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => modified_derivative_sequence u
  | j + 2 => g * modified_derivative_sequence (recurrence_sequence modified_derivative_sequence g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (modified_derivative_sequence g * recurrence_sequence modified_derivative_sequence g u (j + 1))

def taylor_like_expansion (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B] (modified_derivative_sequence : Derivation K B B)
    (g kronecker_delta_index u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-kronecker_delta_index) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j)
      * recurrence_sequence modified_derivative_sequence g u j

def pderiv_difference_derivation (p : ℕ) (K : Type) [CommRing K] : Derivation K (mv_poly_fin3_fin2_root_height_bound_homogenization K) (mv_poly_fin3_fin2_root_height_bound_homogenization K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (mv_poly_fin3_fin2_root_height_bound_homogenization K)
    (mv_poly_fin3_fin2_root_height_bound_homogenization K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : mv_poly_fin3_fin2_root_height_bound_homogenization K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (mv_poly_fin3_fin2_root_height_bound_homogenization K)
        (mv_poly_fin3_fin2_root_height_bound_homogenization K))

structure main_hypothesis_structure_root_height_bound_homogenization (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (index_type_a_index_type_construction : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) : Prop where
  monic_homogeneous_coeff : monic_homogeneous_coeff_structure a N index_type_a_index_type_construction
  h_frobenius_lift : ∃ (α β : K) (lam : bounded_height_framework.D.analytic_growth_bounds K),
    irreducible_polynomial_factorization_bound a N (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom)) α β lam
  eval_lift_zmod_approx : MvPolynomial.eval ![0, 1] (bounded_height_framework.D.project_x (index_type_a_index_type_construction.map
    (MvPolynomial.map witt_constant_coeff_ring_hom))
    (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom)))) ≠ 0
  mem_implies_is_weighted_homogeneous : C0.IsWeightedHomogeneous (weight_vector_a_root_height_bound_homogenization a) (p * (a * N))
  eval_witt_gen : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bound_homogenization p K)
      (eval_G_at_X1 index_type_a_index_type_construction)).coeff 1 =
    ∑ j, lift_to_power_ring K (MvPolynomial.pderiv j
        (MvPolynomial.map witt_constant_coeff_ring_hom (eval_G_at_X1 index_type_a_index_type_construction)) ^ p) * MvPolynomial.X (j, 1) +
      lift_to_power_ring K C0
  pderiv_j_c0 : ∀ j, MvPolynomial.pderiv j C0 =
    MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff_ring_hom (eval_G_at_X1 index_type_a_index_type_construction)) ^ p *
      MvPolynomial.X j ^ (p - 1) - MvPolynomial.map witt_constant_coeff_ring_hom (eval_G_at_X1 index_type_a_index_type_construction) ^ (p - 1) *
        MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff_ring_hom (eval_G_at_X1 index_type_a_index_type_construction))

def main_conjecture_statement_root_height_bound_homogenization : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
  (a N : ℕ) (index_type_a_index_type_construction : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K)
  (b : K[X][X]), main_hypothesis_structure_root_height_bound_homogenization p K a N index_type_a_index_type_construction C0 → 12 * a * N ^ 2 < p →
  setup_conditions_root_height_bound_homogenization p a N (alg_hom_option_elim (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))) b (aeval_C0_to_bivariate C0)
    (aeval_delta_to_polynomial (bounded_height_framework.D.project_x (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))
      (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))))) →
  ∀ q qs vanishing_of_t_entries R R' : K[X][X],
    divisibility_pair p (alg_hom_option_elim (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))) b
      (aeval_C0_to_bivariate C0)
      (aeval_delta_to_polynomial (bounded_height_framework.D.project_x (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))
        (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))))) q qs vanishing_of_t_entries R R' →
    degree_bound_pair p a N (ceil_ratio_p_over_4N p N : ℤ) R R' →
    weighted_degree_bound_root_height_bound_homogenization_3 a (degree_param_root_height_bound_homogenization p a N : ℕ) q →
    weighted_degree_bound_root_height_bound_homogenization_3 a ((degree_param_root_height_bound_homogenization p a N : ℤ) - (a + 1) * p) qs →
    weighted_degree_bound_root_height_bound_homogenization_3 a ((degree_param_root_height_bound_homogenization p a N : ℤ) - 2 * p) vanishing_of_t_entries →
    (weighted_sum_polynomial_root_height_bound_homogenization p a N q qs vanishing_of_t_entries).IsWeightedHomogeneous (combined_weight a p)
      (degree_param_root_height_bound_homogenization p a N) ∧
    lift_to_power_ring K (MvPolynomial.rename ![(0 : Fin 3), 2]
        (bounded_height_framework.D.project_x (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))
          (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))))) ^ p *
        weighted_sum_polynomial_root_height_bound_homogenization p a N q qs vanishing_of_t_entries ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (degree_param_root_height_bound_homogenization p a N + ceil_ratio_p_over_4N p N),
        lift_to_power_ring K (eval_G_at_X1 (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bound_homogenization p K)
          (eval_G_at_X1 index_type_a_index_type_construction)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K,
      MvPolynomial.eval ξ (lift_to_power_ring K (eval_G_at_X1 (index_type_a_index_type_construction.map
        (MvPolynomial.map witt_constant_coeff_ring_hom)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
        (witt_vector_generator_root_height_bound_homogenization p K) (eval_G_at_X1 index_type_a_index_type_construction)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (bounded_height_framework.D.project_x (index_type_a_index_type_construction.map
        (MvPolynomial.map witt_constant_coeff_ring_hom))
        (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_constant_coeff_ring_hom)))) ≠ 0 →
      eval_pair_root_height_bound_homogenization R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        eval_pair_root_height_bound_homogenization R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
          (MvPolynomial.eval ξ (cross_difference_poly p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (weighted_sum_polynomial_root_height_bound_homogenization p a N q qs vanishing_of_t_entries) ≠ 0

end multivariate_polynomial_homogeneous.heights_valuations_kahler
