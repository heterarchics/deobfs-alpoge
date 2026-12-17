import Proofs.charpoly_coefficient_bounds

noncomputable section
namespace bounded_height_framework.D
open Polynomial

abbrev general_block_matrix (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K
def triple_product_of_t_minus_one_is_zero (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (general_block_matrix K) := fun j =>
  WittVector.mk p fun i => if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0
def rename_to_fin3_fin2_root_height_bounds_3 (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] general_block_matrix K := MvPolynomial.rename fun j => (j, 0)
def W_cubed_zero (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]
def extended_weight_root_height_bounds_3 (a p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p) * W_cubed_zero a v.1
def eval_substitute_x1 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

section
variable {K : Type} [Field K]
def aeval_to_polynomial (Δ : symplectic_change_of_basis K) : K[X] := MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])] Δ
def eval_option_to_var (G : (symplectic_change_of_basis K)[X]) : K[X][X] := G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom
def aeval_to_iterated_polynomial (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C (Polynomial.X : K[X])] C0
def reindex_polynomial_root_height_bounds_3 (a e : ℕ) (u : K[X][X]) : general_block_matrix K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : general_block_matrix K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i
def analytic_diophantine_approximation (p : ℕ) : general_block_matrix K := MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) - MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)
def cross_monomial_pa (p a : ℕ) : general_block_matrix K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) - (a : general_block_matrix K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)
def has_rational_scaling (p a N : ℕ) (q qs finite_tiling_existence : K[X][X]) : general_block_matrix K :=
  reindex_polynomial_root_height_bounds_3 a (weight_diagonal_matrix p a N) q + reindex_polynomial_root_height_bounds_3 a (weight_diagonal_matrix p a N - (a + 1) * p) qs * cross_monomial_pa p a + reindex_polynomial_root_height_bounds_3 a (weight_diagonal_matrix p a N - 2 * p) finite_tiling_existence * analytic_diophantine_approximation p
end

def linear_map_lift {B : Type} [CommRing B] (modified_derivative_sequence : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => modified_derivative_sequence u
  | j + 2 => g * modified_derivative_sequence (linear_map_lift modified_derivative_sequence g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (modified_derivative_sequence g * linear_map_lift modified_derivative_sequence g u (j + 1))
def proj (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B] (modified_derivative_sequence : Derivation K B B) (g w_is_grade_zero u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-w_is_grade_zero) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * linear_map_lift modified_derivative_sequence g u j
def defining_derivation (p : ℕ) (K : Type) [CommRing K] : Derivation K (general_block_matrix K) (general_block_matrix K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (general_block_matrix K) (general_block_matrix K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : general_block_matrix K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (general_block_matrix K) (general_block_matrix K))

def weighted_homogeneous_coefficient_extraction : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a e : ℕ)
  (f : MvPolynomial (Fin 3) (WittVector p K)), f.IsWeightedHomogeneous (W_cubed_zero a) e →
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (W_cubed_zero a) (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_product_of_t_minus_one_is_zero p K) f).coeff 0 = rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.map quotient_is_reduced f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_product_of_t_minus_one_is_zero p K) f).coeff 1 =
      ∑ j, rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv j (MvPolynomial.map quotient_is_reduced f) ^ p) * MvPolynomial.X (j, 1) + rename_to_fin3_fin2_root_height_bounds_3 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map quotient_is_reduced f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map quotient_is_reduced f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map quotient_is_reduced f)

structure Lift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ) (diophantine_approximation_condition_form_preservation_diophantine : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (C0 : MvPolynomial (Fin 3) K) : Prop where
  form : monic_homogeneous_degree_structure a N diophantine_approximation_condition_form_preservation_diophantine
  data : ∃ (α β : K) (lam : symplectic_change_of_basis K), hensel_type_irreducibility_structure a N (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)) α β lam
  derivative_nonzero : MvPolynomial.eval ![0, 1] (lift_zmod_equidistribution_approximation (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)) (derivative (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)))) ≠ 0
  hom : C0.IsWeightedHomogeneous (W_cubed_zero a) (p * (a * N))
  w_of_EE_identity : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_product_of_t_minus_one_is_zero p K) (eval_substitute_x1 diophantine_approximation_condition_form_preservation_diophantine)).coeff 1 =
      ∑ j, rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv j (MvPolynomial.map quotient_is_reduced (eval_substitute_x1 diophantine_approximation_condition_form_preservation_diophantine)) ^ p) * MvPolynomial.X (j, 1) + rename_to_fin3_fin2_root_height_bounds_3 K C0
  discriminant_of_z : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map quotient_is_reduced (eval_substitute_x1 diophantine_approximation_condition_form_preservation_diophantine)) ^ p *
      MvPolynomial.X j ^ (p - 1) - MvPolynomial.map quotient_is_reduced (eval_substitute_x1 diophantine_approximation_condition_form_preservation_diophantine) ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map quotient_is_reduced (eval_substitute_x1 diophantine_approximation_condition_form_preservation_diophantine))

def lift_implies_solution_existence : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (diophantine_approximation_condition_form_preservation_diophantine : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K), Lift p K a N diophantine_approximation_condition_form_preservation_diophantine C0 →
  ∃ b : K[X][X], main_structural_hypotheses p a N (eval_option_to_var (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))) b (aeval_to_iterated_polynomial C0)
    (aeval_to_polynomial (lift_zmod_equidistribution_approximation (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)) (derivative (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)))))

def nonvanishing_under_lift : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (diophantine_approximation_condition_form_preservation_diophantine : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X]),
  Lift p K a N diophantine_approximation_condition_form_preservation_diophantine C0 → 12 * a * N ^ 2 < p →
  main_structural_hypotheses p a N (eval_option_to_var (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))) b (aeval_to_iterated_polynomial C0)
    (aeval_to_polynomial (lift_zmod_equidistribution_approximation (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)) (derivative (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))))) →
  ∀ q qs finite_tiling_existence R R' : K[X][X],
    structure_lt_m p (eval_option_to_var (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))) b (aeval_to_iterated_polynomial C0)
      (aeval_to_polynomial (lift_zmod_equidistribution_approximation (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)) (derivative (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))))) q qs finite_tiling_existence R R' →
    theta_function_properties_trace_identities_and_valuation_bounds p a N (matrix_right_inverse p N : ℤ) R R' → p_adic_condition a (weight_diagonal_matrix p a N : ℕ) q → p_adic_condition a ((weight_diagonal_matrix p a N : ℤ) - (a + 1) * p) qs →
    p_adic_condition a ((weight_diagonal_matrix p a N : ℤ) - 2 * p) finite_tiling_existence →
    (has_rational_scaling p a N q qs finite_tiling_existence).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (weight_diagonal_matrix p a N) ∧
    rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.rename ![(0 : Fin 3), 2]
                                             (lift_zmod_equidistribution_approximation (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)) (derivative (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))))) ^ p * has_rational_scaling p a N q qs finite_tiling_existence ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (weight_diagonal_matrix p a N + matrix_right_inverse p N), rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_product_of_t_minus_one_is_zero p K) (eval_substitute_x1 diophantine_approximation_condition_form_preservation_diophantine)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_product_of_t_minus_one_is_zero p K) (eval_substitute_x1 diophantine_approximation_condition_form_preservation_diophantine)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (lift_zmod_equidistribution_approximation (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)) (derivative (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)))) ≠ 0 →
      eval_polynomial_at_pair R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        eval_polynomial_at_pair R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) * (MvPolynomial.eval ξ (analytic_diophantine_approximation p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (has_rational_scaling p a N q qs finite_tiling_existence) ≠ 0

def proj_properties : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (B : Type) [CommRing B] [IsDomain B]
  [Algebra K B] (modified_derivative_sequence : Derivation K B B) (g w_is_grade_zero w_of_EE_identity : B), g ≠ 0 → modified_derivative_sequence w_is_grade_zero = g → modified_derivative_sequence w_of_EE_identity = -(w_is_grade_zero ^ (p - 1) * g) →
  (∀ c u : B, modified_derivative_sequence c = 0 → proj p modified_derivative_sequence g w_is_grade_zero (c * u) = c * proj p modified_derivative_sequence g w_is_grade_zero u) ∧
  (∀ u v : B, proj p modified_derivative_sequence g w_is_grade_zero (u + v) = proj p modified_derivative_sequence g w_is_grade_zero u + proj p modified_derivative_sequence g w_is_grade_zero v) ∧
  (∀ u : B, proj p modified_derivative_sequence g w_is_grade_zero u - g ^ (2 * p) * u ∈ Ideal.span {w_is_grade_zero}) ∧
  (∀ E : B, proj p modified_derivative_sequence g w_is_grade_zero (w_is_grade_zero * E) ∈ Ideal.span {w_is_grade_zero ^ p, w_of_EE_identity} ∧ proj p modified_derivative_sequence g w_is_grade_zero (w_of_EE_identity * E) ∈ Ideal.span {w_is_grade_zero ^ p, w_of_EE_identity})

def proj_weighted_homogeneity : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a : ℕ) (eg e : ℤ) (g w_is_grade_zero u : general_block_matrix K),
  g.IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) eg → w_is_grade_zero.IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) (eg + a) →
  u.IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) e →
  (proj p (defining_derivation p K) g w_is_grade_zero u).IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) (e + 2 * p * eg)

def homogeneous_ideal_membership_decomposition_root_height_bounds_3 : Prop := ∀ (K : Type) [Field K] {σ ι : Type} [Fintype ι] (w : σ → ℕ) (g : ι → MvPolynomial σ K) (eg : ι → ℕ)
  (P : MvPolynomial σ K) (e : ℕ), (∀ i, (g i).IsWeightedHomogeneous w (eg i)) → P.IsWeightedHomogeneous w e →
  P ∈ Ideal.span (Set.range g) →
  ∃ c : ι → MvPolynomial σ K, P = ∑ i, c i * g i ∧ ∀ i, (c i).IsWeightedHomogeneous w (e - eg i) ∧ (e < eg i → c i = 0)

def bivariate_homogeneous_decomposition_root_height_bounds_3_3 : Prop := ∀ (K : Type) [Field K] (Δ : MvPolynomial (Fin 2) K) (δ T n L : ℕ), Δ.IsHomogeneous δ →
  MvPolynomial.eval ![0, 1] Δ ≠ 0 → T * δ + n ≤ L → ∀ F : MvPolynomial (Fin 2) K, F.IsHomogeneous L →
  ∃ A B : MvPolynomial (Fin 2) K, F = A * Δ ^ T + B * MvPolynomial.X 0 ^ (n + 1) ∧
    A.IsHomogeneous (L - T * δ) ∧ B.IsHomogeneous (L - (n + 1))

def main_hypothesis_conjunction_root_height_bounds_3 : Prop := auxiliary_weight_bounds → charpoly_coeff_degree_bound → matrix_column_space → existence_factorization_nondivisible → closure_properties_root_height_bounds_3 → nondivisibility_under_bound → nonvanishing_factorization → coefficient_congruence_refinement → weighted_homogeneous_coefficient_extraction → lift_implies_solution_existence → nonvanishing_under_lift → proj_properties → proj_weighted_homogeneity → homogeneous_ideal_membership_decomposition_root_height_bounds_3 → bivariate_homogeneous_decomposition_root_height_bounds_3_3 → p_adic_criterion_hypothesis_root_height_bounds_3_2

theorem main_theorem_root_height_bounds_3 (h0 : auxiliary_weight_bounds) (k_nonneg : charpoly_coeff_degree_bound) (h1 : matrix_column_space) (h2 : existence_factorization_nondivisible) (h3 : closure_properties_root_height_bounds_3) (h4 : nondivisibility_under_bound) (h5 : nonvanishing_factorization) (reduction_coordinate_height_dichotomy : coefficient_congruence_refinement) (h7 : weighted_homogeneous_coefficient_extraction)
    (z_sub_x_ne_zero : lift_implies_solution_existence) (h_sub_ne_zero : nonvanishing_under_lift) (eval_sum_result : proj_properties) (h_extra_hyp_4 : proj_weighted_homogeneity) (hd_one_one : homogeneous_ideal_membership_decomposition_root_height_bounds_3) (h_last_hyp_3 : bivariate_homogeneous_decomposition_root_height_bounds_3_3) (h12 : main_hypothesis_conjunction_root_height_bounds_3) : p_adic_criterion_hypothesis_root_height_bounds_3_2 :=
  h12 h0 k_nonneg h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result h_extra_hyp_4 hd_one_one h_last_hyp_3

end bounded_height_framework.D
