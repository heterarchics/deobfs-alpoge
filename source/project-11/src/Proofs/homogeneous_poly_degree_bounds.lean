import Proofs.probabilistic_independence_bounds_3
import Proofs.frobenius_lift_filtration
import Proofs.smooth_homogeneous_poly
import Proofs.height_data_and_rules
import Proofs.zmod_lattice_rank
import Proofs.expression_tree_distance_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open NumberField Polynomial entropy_decomposition_determinant bounded_height_framework.D entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section
variable {R : Type} [CommRing R]

def eval_rename_substitute_root_height_bound_homogenization (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)

def pair_of_polynomials (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![eval_rename_substitute_root_height_bound_homogenization G,
    MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]

end

structure monic_homogeneous_coeff_structure {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) :
    Prop where
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  coeff_homogeneous : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure irreducible_polynomial_factorization_bound {K : Type} [Field K] (a N : ℕ) (G : (analytic_growth_bounds K)[X]) (α β : K)
    (lam : analytic_growth_bounds K) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  monic_homog_deg_cond : monic_homogeneous_degree_condition a N G
  homogeneous_bound : lam.IsHomogeneous (a - 1)
  irreducible : Irreducible G
  factorization_bound : ∀ h : analytic_growth_bounds K, h ∣ project_x G (derivative G) →
    h ∣ project_x G (linear_combination_derivatives_root_height_bounds_3 G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def eight_a_n_squared (a N : ℕ) : ℕ := 8 * a * N ^ 2

def expanded_degree_bound (a N : ℕ) : ℕ := eight_a_n_squared a N * (a * N + 2) + 2 * a * (N - 1)

def final_degree_threshold (a N : ℕ) : ℕ := expanded_degree_bound a N + 100 * a ^ 2 * N ^ 4 + 5

def total_degree_bound_root_height_bound_homogenization (a N d : ℕ) : ℕ := 2 * (d + 1) * final_degree_threshold a N

def weight_vector_root_height_bound_homogenization (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]

abbrev constant_two_weight : Fin 5 → ℕ := fun _ => 2

def witt_constant_coeff_ring_hom {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K :=
  WittVector.constantCoeff

def p_adic_auxiliary_condition : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], final_degree_threshold a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))[X]) (m0 : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (ζ : Fin 5 → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (α β : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (lam : analytic_growth_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
    monic_homogeneous_coeff_structure a N G →
    irreducible_polynomial_factorization_bound a N (G.map (MvPolynomial.map witt_constant_coeff_ring_hom)) α β lam →
    MvPolynomial.eval ![0, 1] (project_x (G.map (MvPolynomial.map witt_constant_coeff_ring_hom))
      (derivative (G.map (MvPolynomial.map witt_constant_coeff_ring_hom)))) ≠ 0 →
    MvPolynomial.eval ![witt_constant_coeff_ring_hom (ζ 0), witt_constant_coeff_ring_hom (ζ 2)]
      (project_x (G.map (MvPolynomial.map witt_constant_coeff_ring_hom))
        (derivative (G.map (MvPolynomial.map witt_constant_coeff_ring_hom)))) ≠ 0 →
    witt_constant_coeff_ring_hom (ζ 0) ≠ 0 → witt_constant_coeff_ring_hom m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (pair_of_polynomials G m0 q) = 0) →
    ∃ P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) constant_two_weight, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (final_degree_threshold a N) ∧
      P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (weight_vector_root_height_bound_homogenization a) (expanded_degree_bound a N) ∧
      P ∈ (Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            {map_stab p constant_two_weight (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (MvPolynomial.X 0) ^ (expanded_degree_bound a N + 1)} ⊔
          bounded_height_framework.evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 (final_degree_threshold a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (teichm_ller_lift p constant_two_weight (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
              (pair_of_polynomials G m0 q))) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (final_degree_threshold a N) ∧
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) constant_two_weight ζ P ≠ 0

def global_auxiliary_condition : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (h_index_construction : ℝ), 0 ≤ h_index_construction →
    2 * d * final_degree_threshold a N ≤ k →
    (∀ i, ∃ P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) constant_two_weight, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (final_degree_threshold a N) ∧
      P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (weight_vector_root_height_bound_homogenization a) (expanded_degree_bound a N) ∧
      P ∈ (Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            {map_stab p constant_two_weight (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (MvPolynomial.X 0) ^ (expanded_degree_bound a N + 1)} ⊔
          bounded_height_framework.evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 (final_degree_threshold a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (teichm_ller_lift p constant_two_weight (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
              (pair_of_polynomials (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (final_degree_threshold a N) ∧
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) constant_two_weight (fun l => σ i (z l)) P ≠ 0) →
    ∃ quadruple_with_auxiliary_type ∈ bounded_height_framework.null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => teichm_ller_lift p (fun _ : Fin 5 × Fin d => 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q.2)) (pair_of_polynomials G m0 q.1))
        (fun q => (fun l => h_index_construction * weight_vector_root_height_bound_homogenization a l) q.1) (fun _ => d * expanded_degree_bound a N * h_index_construction)
        (fun j _ => (∏ i, map_stab p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^
          (fun _ : ℕ => expanded_degree_bound a N + 1) j) 1,
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) quadruple_with_auxiliary_type ≠ 0

def main_diophantine_approximation_property_root_height_bound_homogenization (sigma_embedding_s_component : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F), matrix_step_function_data_structure a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((sigma_embedding_s_component a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + height_of_poly_over_poly G + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lam +
          Real.log |(discr F : ℝ)|) < diophantine_approximation_height_bounds.ht t →
    ∃ (J : ℝ) (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (h_index_construction : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ h_index_construction ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ h_index_construction * weight_vector_root_height_bound_homogenization a l * J ∧
        h_index_construction * weight_vector_root_height_bound_homogenization a l ≤ 1 / 5) ∧
      (∀ i, (pair_of_polynomials index_type_b_index_type_construction m0 i).totalDegree ≤ total_degree_bound_root_height_bound_homogenization a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((pair_of_polynomials index_type_b_index_type_construction m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (pair_of_polynomials index_type_b_index_type_construction m0 i) = 0) ∧
      bounded_height_framework.negation_vector (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * expanded_degree_bound a N * h_index_construction : ℝ) + 1 / total_degree_bound_root_height_bound_homogenization a N d ≤
        (expanded_degree_bound a N + 1 : ℕ) * (bounded_height_framework.negation_vector (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ bounded_height_framework.negation_vector M ≤ total_degree_bound_root_height_bound_homogenization a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ¬ (p : ℤ) ∣ M →
        total_degree_bound_root_height_bound_homogenization a N d < p →
        ∃ (α' β' : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (h_poly_witness : analytic_growth_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
          monic_homogeneous_coeff_structure a N (index_type_b_index_type_construction.map (MvPolynomial.map σ)) ∧
          irreducible_polynomial_factorization_bound a N ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff_ring_hom))
            α' β' h_poly_witness ∧
          MvPolynomial.eval ![0, 1]
            (project_x ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff_ring_hom))
              (derivative ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff_ring_hom))))
                ≠ 0 ∧
          MvPolynomial.eval ![witt_constant_coeff_ring_hom (σ (z 0)), witt_constant_coeff_ring_hom (σ (z 2))]
            (project_x ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff_ring_hom))
              (derivative ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff_ring_hom))))
                ≠ 0 ∧
          witt_constant_coeff_ring_hom (σ (z 0)) ≠ 0 ∧ witt_constant_coeff_ring_hom (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l))
            (pair_of_polynomials (index_type_b_index_type_construction.map (MvPolynomial.map σ)) (σ m0) q) = 0

def squarefree_root_extraction_property (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
    (m = a * N ∨ m + 1 = a * N) → ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F), matrix_step_function_data_structure a N G α β lam ∧
        height_of_poly_over_poly G + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lam ≤
          cS N m * (1 + height_of_univariate_polynomial f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

def ratio_height_bound_property (integer_matrix_to_complex : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N → ∀ G : MvPolynomial (Fin 3) F,
    smooth_homogeneous N G →
    ∃ (G' : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F), matrix_step_function_data_structure 1 N G' α β lam ∧
      height_of_poly_over_poly G' + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lam ≤
        integer_matrix_to_complex N * (1 + height_of_mv_polynomial G) ∧
      ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
        diophantine_approximation_height_bounds.ht (P j / P i) ≤ integer_matrix_to_complex N * (1 + height_of_mv_polynomial G) ∨
        ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧
          diophantine_approximation_height_bounds.ht (P j / P i) ≤ integer_matrix_to_complex N * (1 + height_of_mv_polynomial G + diophantine_approximation_height_bounds.ht t)

end multivariate_polynomial_homogeneous.heights_valuations_kahler
