import Proofs.charpoly_coefficient_bounds

noncomputable section
namespace bounded_height_framework.D
open Polynomial

abbrev complex_p_adic_instances (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K
def witt_vector_generator_root_height_bounds_3_2 (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (complex_p_adic_instances K) := fun j =>
  WittVector.mk p fun i => if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0
def rename_to_fin3_fin2_root_height_bounds_3 (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] complex_p_adic_instances K := MvPolynomial.rename fun j => (j, 0)
def weight_vector_root_height_bounds_3_3 (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]
def extended_weight_root_height_bounds_3 (a p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p) * weight_vector_root_height_bounds_3_3 a v.1
def eval_substitute_x1 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

section
variable {K : Type} [Field K]
def aeval_to_polynomial (Δ : analytic_growth_bounds K) : K[X] := MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])] Δ
def map_aeval_to_polynomial (G : (analytic_growth_bounds K)[X]) : K[X][X] := G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom
def aeval_to_iterated_polynomial (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C (Polynomial.X : K[X])] C0
def reindex_polynomial_root_height_bounds_3 (a e : ℕ) (u : K[X][X]) : complex_p_adic_instances K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : complex_p_adic_instances K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i
def analytic_diophantine_approximation (p : ℕ) : complex_p_adic_instances K := MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) - MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)
def cross_monomial_pa (p a : ℕ) : complex_p_adic_instances K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) - (a : complex_p_adic_instances K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)
def combined_polynomial_root_height_bounds_3 (p a N : ℕ) (q qs vanishing_of_t_entries : K[X][X]) : complex_p_adic_instances K :=
  reindex_polynomial_root_height_bounds_3 a (arithmetic_expression_p_a_N p a N) q + reindex_polynomial_root_height_bounds_3 a (arithmetic_expression_p_a_N p a N - (a + 1) * p) qs * cross_monomial_pa p a + reindex_polynomial_root_height_bounds_3 a (arithmetic_expression_p_a_N p a N - 2 * p) vanishing_of_t_entries * analytic_diophantine_approximation p
end

def recursive_sequence_root_height_bounds_3 {B : Type} [CommRing B] (modified_derivative_sequence : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => modified_derivative_sequence u
  | j + 2 => g * modified_derivative_sequence (recursive_sequence_root_height_bounds_3 modified_derivative_sequence g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (modified_derivative_sequence g * recursive_sequence_root_height_bounds_3 modified_derivative_sequence g u (j + 1))
def proj (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B] (modified_derivative_sequence : Derivation K B B) (g kronecker_delta_index u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-kronecker_delta_index) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * recursive_sequence_root_height_bounds_3 modified_derivative_sequence g u j
def defining_derivation (p : ℕ) (K : Type) [CommRing K] : Derivation K (complex_p_adic_instances K) (complex_p_adic_instances K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (complex_p_adic_instances K) (complex_p_adic_instances K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : complex_p_adic_instances K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (complex_p_adic_instances K) (complex_p_adic_instances K))

def weighted_homogeneous_coefficient_extraction : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a e : ℕ)
  (f : MvPolynomial (Fin 3) (WittVector p K)), f.IsWeightedHomogeneous (weight_vector_root_height_bounds_3_3 a) e →
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (weight_vector_root_height_bounds_3_3 a) (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) f).coeff 0 = rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.map witt_vector_constant_coeff f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) f).coeff 1 =
      ∑ j, rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv j (MvPolynomial.map witt_vector_constant_coeff f) ^ p) * MvPolynomial.X (j, 1) + rename_to_fin3_fin2_root_height_bounds_3 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map witt_vector_constant_coeff f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map witt_vector_constant_coeff f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map witt_vector_constant_coeff f)

structure Lift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ) (index_type_a_index_type_construction : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (C0 : MvPolynomial (Fin 3) K) : Prop where
  form : monic_homogeneous_degree_structure a N index_type_a_index_type_construction
  data : ∃ (α β : K) (lam : analytic_growth_bounds K), hensel_type_irreducibility_structure a N (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) α β lam
  derivative_nonzero : MvPolynomial.eval ![0, 1] (residue_map_abbrev (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)))) ≠ 0
  hom : C0.IsWeightedHomogeneous (weight_vector_root_height_bounds_3_3 a) (p * (a * N))
  period_matrix_col0 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) (eval_substitute_x1 index_type_a_index_type_construction)).coeff 1 =
      ∑ j, rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv j (MvPolynomial.map witt_vector_constant_coeff (eval_substitute_x1 index_type_a_index_type_construction)) ^ p) * MvPolynomial.X (j, 1) + rename_to_fin3_fin2_root_height_bounds_3 K C0
  discriminant_of_z : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map witt_vector_constant_coeff (eval_substitute_x1 index_type_a_index_type_construction)) ^ p *
      MvPolynomial.X j ^ (p - 1) - MvPolynomial.map witt_vector_constant_coeff (eval_substitute_x1 index_type_a_index_type_construction) ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map witt_vector_constant_coeff (eval_substitute_x1 index_type_a_index_type_construction))

def lift_implies_solution_existence : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (index_type_a_index_type_construction : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K), Lift p K a N index_type_a_index_type_construction C0 →
  ∃ b : K[X][X], main_structural_hypotheses p a N (map_aeval_to_polynomial (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))) b (aeval_to_iterated_polynomial C0)
    (aeval_to_polynomial (residue_map_abbrev (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)))))

def nonvanishing_under_lift : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (index_type_a_index_type_construction : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X]),
  Lift p K a N index_type_a_index_type_construction C0 → 12 * a * N ^ 2 < p →
  main_structural_hypotheses p a N (map_aeval_to_polynomial (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))) b (aeval_to_iterated_polynomial C0)
    (aeval_to_polynomial (residue_map_abbrev (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))))) →
  ∀ q qs vanishing_of_t_entries R R' : K[X][X],
    homogeneous_eval_membership_relation p (map_aeval_to_polynomial (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))) b (aeval_to_iterated_polynomial C0)
      (aeval_to_polynomial (residue_map_abbrev (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))))) q qs vanishing_of_t_entries R R' →
    bounded_val_structure p a N (ceiling_quotient_formula p N : ℤ) R R' → nnreal_weighted_index a (arithmetic_expression_p_a_N p a N : ℕ) q → nnreal_weighted_index a ((arithmetic_expression_p_a_N p a N : ℤ) - (a + 1) * p) qs →
    nnreal_weighted_index a ((arithmetic_expression_p_a_N p a N : ℤ) - 2 * p) vanishing_of_t_entries →
    (combined_polynomial_root_height_bounds_3 p a N q qs vanishing_of_t_entries).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (arithmetic_expression_p_a_N p a N) ∧
    rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.rename ![(0 : Fin 3), 2]
                                             (residue_map_abbrev (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))))) ^ p * combined_polynomial_root_height_bounds_3 p a N q qs vanishing_of_t_entries ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (arithmetic_expression_p_a_N p a N + ceiling_quotient_formula p N), rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) (eval_substitute_x1 index_type_a_index_type_construction)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) (eval_substitute_x1 index_type_a_index_type_construction)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (residue_map_abbrev (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)))) ≠ 0 →
      eval_polynomial_at_pair R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        eval_polynomial_at_pair R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) * (MvPolynomial.eval ξ (analytic_diophantine_approximation p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (combined_polynomial_root_height_bounds_3 p a N q qs vanishing_of_t_entries) ≠ 0

def proj_properties : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (B : Type) [CommRing B] [IsDomain B]
  [Algebra K B] (modified_derivative_sequence : Derivation K B B) (g kronecker_delta_index period_matrix_col0 : B), g ≠ 0 → modified_derivative_sequence kronecker_delta_index = g → modified_derivative_sequence period_matrix_col0 = -(kronecker_delta_index ^ (p - 1) * g) →
  (∀ c u : B, modified_derivative_sequence c = 0 → proj p modified_derivative_sequence g kronecker_delta_index (c * u) = c * proj p modified_derivative_sequence g kronecker_delta_index u) ∧
  (∀ u v : B, proj p modified_derivative_sequence g kronecker_delta_index (u + v) = proj p modified_derivative_sequence g kronecker_delta_index u + proj p modified_derivative_sequence g kronecker_delta_index v) ∧
  (∀ u : B, proj p modified_derivative_sequence g kronecker_delta_index u - g ^ (2 * p) * u ∈ Ideal.span {kronecker_delta_index}) ∧
  (∀ E : B, proj p modified_derivative_sequence g kronecker_delta_index (kronecker_delta_index * E) ∈ Ideal.span {kronecker_delta_index ^ p, period_matrix_col0} ∧ proj p modified_derivative_sequence g kronecker_delta_index (period_matrix_col0 * E) ∈ Ideal.span {kronecker_delta_index ^ p, period_matrix_col0})

def proj_weighted_homogeneity : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a : ℕ) (eg e : ℤ) (g kronecker_delta_index u : complex_p_adic_instances K),
  g.IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) eg → kronecker_delta_index.IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) (eg + a) →
  u.IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) e →
  (proj p (defining_derivation p K) g kronecker_delta_index u).IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) (e + 2 * p * eg)

def homogeneous_ideal_membership_decomposition_root_height_bounds_3 : Prop := ∀ (K : Type) [Field K] {σ ι : Type} [Fintype ι] (w : σ → ℕ) (g : ι → MvPolynomial σ K) (eg : ι → ℕ)
  (P : MvPolynomial σ K) (e : ℕ), (∀ i, (g i).IsWeightedHomogeneous w (eg i)) → P.IsWeightedHomogeneous w e →
  P ∈ Ideal.span (Set.range g) →
  ∃ c : ι → MvPolynomial σ K, P = ∑ i, c i * g i ∧ ∀ i, (c i).IsWeightedHomogeneous w (e - eg i) ∧ (e < eg i → c i = 0)

def bivariate_homogeneous_decomposition_root_height_bounds_3_3 : Prop := ∀ (K : Type) [Field K] (Δ : MvPolynomial (Fin 2) K) (δ T n L : ℕ), Δ.IsHomogeneous δ →
  MvPolynomial.eval ![0, 1] Δ ≠ 0 → T * δ + n ≤ L → ∀ F : MvPolynomial (Fin 2) K, F.IsHomogeneous L →
  ∃ A B : MvPolynomial (Fin 2) K, F = A * Δ ^ T + B * MvPolynomial.X 0 ^ (n + 1) ∧
    A.IsHomogeneous (L - T * δ) ∧ B.IsHomogeneous (L - (n + 1))

def main_hypothesis_conjunction_root_height_bounds_3 : Prop := valuation_axioms_root_height_bounds_3 → charpoly_coeff_degree_bound → matrix_column_space → existence_factorization_nondivisible → closure_properties_root_height_bounds_3 → nondivisibility_under_bound → nonvanishing_factorization → coefficient_congruence_refinement → weighted_homogeneous_coefficient_extraction → lift_implies_solution_existence → nonvanishing_under_lift → proj_properties → proj_weighted_homogeneity → homogeneous_ideal_membership_decomposition_root_height_bounds_3 → bivariate_homogeneous_decomposition_root_height_bounds_3_3 → p_adic_criterion_hypothesis_root_height_bounds_3_2

theorem main_theorem_root_height_bounds_3 (h0 : valuation_axioms_root_height_bounds_3) (k_nonneg : charpoly_coeff_degree_bound) (h1 : matrix_column_space) (h2 : existence_factorization_nondivisible) (h3 : closure_properties_root_height_bounds_3) (h4 : nondivisibility_under_bound) (h5 : nonvanishing_factorization) (reduction_coordinate_height_dichotomy : coefficient_congruence_refinement) (h7 : weighted_homogeneous_coefficient_extraction)
    (z_sub_x_ne_zero : lift_implies_solution_existence) (h_sub_ne_zero : nonvanishing_under_lift) (eval_sum_result_2 : proj_properties) (h_extra_hyp_3 : proj_weighted_homogeneity) (hd_one_one : homogeneous_ideal_membership_decomposition_root_height_bounds_3) (h_last_hyp_3 : bivariate_homogeneous_decomposition_root_height_bounds_3_3) (h12 : main_hypothesis_conjunction_root_height_bounds_3) : p_adic_criterion_hypothesis_root_height_bounds_3_2 :=
  h12 h0 k_nonneg h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result_2 h_extra_hyp_3 hd_one_one h_last_hyp_3

end bounded_height_framework.D
