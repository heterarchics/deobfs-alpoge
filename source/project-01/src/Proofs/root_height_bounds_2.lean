import Proofs.smooth_homogeneous_poly
import Proofs.bounded_height_covering

noncomputable section
namespace bounded_height_framework_2.D
open NumberField Polynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure)

section
variable {R : Type} [CommRing R]
def extend_index_to_fin7 (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)
def sq_2 (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![extend_index_to_fin7 G, MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]
end

structure monic_homogeneous_degree_structure {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure hensel_type_irreducibility_structure {K : Type} [Field K] (a N : ℕ) (G : (tangent_space_structure K)[X]) (α β : K) (lam : tangent_space_structure K) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : complex_structure_matrix a N G
  is_homogeneous_5 : lam.IsHomogeneous (a - 1)
  join_adjoin_refinement : Irreducible G
  R : ∀ h : tangent_space_structure K, h ∣ project_x G (derivative G) → h ∣ project_x G (weighted_derivative_combination G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def spectral_decomposition_core (a N : ℕ) : ℕ := 8 * a * N ^ 2
def term_nat_zero (a N : ℕ) : ℕ := spectral_decomposition_core a N * (a * N + 2) + 2 * a * (N - 1)
def bound_upper_root_height_bounds_3 (a N : ℕ) : ℕ := term_nat_zero a N + 100 * a ^ 2 * N ^ 4 + 5
def bound_scaled_by_degree (a N d : ℕ) : ℕ := 2 * (d + 1) * bound_upper_root_height_bounds_3 a N
def wt (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]
abbrev uniform_degree_two : Fin 5 → ℕ := fun _ => 2
def witt_vector_constant_coeff {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K := WittVector.constantCoeff

def p_adic_criterion_hypothesis_root_height_bounds_3_2 : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], bound_upper_root_height_bounds_3 a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (alg_closure p)))[X]) (m0 : WittVector p (alg_closure p)) (ζ : Fin 5 → WittVector p (alg_closure p))
    (α β : alg_closure p) (lam : tangent_space_structure (alg_closure p)), monic_homogeneous_degree_structure a N G →
    hensel_type_irreducibility_structure a N (G.map (MvPolynomial.map witt_vector_constant_coeff)) α β lam →
    MvPolynomial.eval ![0, 1] (project_x (G.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (G.map (MvPolynomial.map witt_vector_constant_coeff)))) ≠ 0 →
    MvPolynomial.eval ![witt_vector_constant_coeff (ζ 0), witt_vector_constant_coeff (ζ 2)]
      (project_x (G.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (G.map (MvPolynomial.map witt_vector_constant_coeff)))) ≠ 0 →
    witt_vector_constant_coeff (ζ 0) ≠ 0 → witt_vector_constant_coeff m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (sq_2 G m0 q) = 0) →
    ∃ P : computable_with_exp_bound (alg_closure p) uniform_degree_two, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (alg_closure p) 1 (bound_upper_root_height_bounds_3 a N) ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (alg_closure p) (wt a) (term_nat_zero a N) ∧
      P ∈ (Submodule.span (alg_closure p) {d_minus p uniform_degree_two (alg_closure p) (MvPolynomial.X 0) ^ (term_nat_zero a N + 1)} ⊔
          evaluation_submodule_bounded_height_framework p (alg_closure p) 2 (bound_upper_root_height_bounds_3 a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (teichm_ller_lift p uniform_degree_two (alg_closure p)) (sq_2 G m0 q))) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (alg_closure p) 1 (bound_upper_root_height_bounds_3 a N) ∧
      ev (alg_closure p) uniform_degree_two ζ P ≠ 0

def multi_ring_hom_criterion : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (alg_closure p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (h_index_construction : ℝ), 0 ≤ h_index_construction → 2 * d * bound_upper_root_height_bounds_3 a N ≤ k →
    (∀ i, ∃ P : computable_with_exp_bound (alg_closure p) uniform_degree_two, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (alg_closure p) 1 (bound_upper_root_height_bounds_3 a N) ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (alg_closure p) (wt a) (term_nat_zero a N) ∧
      P ∈ (Submodule.span (alg_closure p) {d_minus p uniform_degree_two (alg_closure p) (MvPolynomial.X 0) ^ (term_nat_zero a N + 1)} ⊔
          evaluation_submodule_bounded_height_framework p (alg_closure p) 2 (bound_upper_root_height_bounds_3 a N) (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (teichm_ller_lift p uniform_degree_two (alg_closure p))
            (sq_2 (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (alg_closure p) 1 (bound_upper_root_height_bounds_3 a N) ∧
      ev (alg_closure p) uniform_degree_two (fun l => σ i (z l)) P ≠ 0) →
    ∃ full_data_transcendence_bounded_freeness ∈ null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (alg_closure p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => teichm_ller_lift p (fun _ : Fin 5 × Fin d => 2) (alg_closure p) (l, q.2)) (sq_2 G m0 q.1))
        (fun q => (fun l => h_index_construction * wt a l) q.1) (fun _ => d * term_nat_zero a N * h_index_construction)
        (fun j _ => (∏ i, d_minus p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^ (fun _ : ℕ => term_nat_zero a N + 1) j) 1,
      ev (alg_closure p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) full_data_transcendence_bounded_freeness ≠ 0

def main_reduction_property_root_height_bounds_3 (continuous_sum_fderiv_complex_part_sq : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (tangent_space_structure F)[X]) (α β : F) (lam : tangent_space_structure F), matrix_step_function_data_structure a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((continuous_sum_fderiv_complex_part_sq a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + polynomial_in_X_height G + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lam + Real.log |(discr F : ℝ)|) < diophantine_approximation_height_bounds.ht t →
    ∃ (J : ℝ) (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (h_index_construction : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ h_index_construction ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ h_index_construction * wt a l * J ∧ h_index_construction * wt a l ≤ 1 / 5) ∧
      (∀ i, (sq_2 index_type_b_index_type_construction m0 i).totalDegree ≤ bound_scaled_by_degree a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((sq_2 index_type_b_index_type_construction m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (sq_2 index_type_b_index_type_construction m0 i) = 0) ∧
      iterate_F_R (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * term_nat_zero a N * h_index_construction : ℝ) + 1 / bound_scaled_by_degree a N d ≤ (term_nat_zero a N + 1 : ℕ) * (iterate_F_R (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ iterate_F_R M ≤ bound_scaled_by_degree a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (alg_closure p)), ¬ (p : ℤ) ∣ M → bound_scaled_by_degree a N d < p →
        ∃ (α' β' : alg_closure p) (h_poly_witness : tangent_space_structure (alg_closure p)), monic_homogeneous_degree_structure a N (index_type_b_index_type_construction.map (MvPolynomial.map σ)) ∧
          hensel_type_irreducibility_structure a N ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_vector_constant_coeff)) α' β' h_poly_witness ∧
          MvPolynomial.eval ![0, 1] (project_x ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_vector_constant_coeff))
            (derivative ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_vector_constant_coeff)))) ≠ 0 ∧
          MvPolynomial.eval ![witt_vector_constant_coeff (σ (z 0)), witt_vector_constant_coeff (σ (z 2))]
            (project_x ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_vector_constant_coeff))
              (derivative ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_vector_constant_coeff)))) ≠ 0 ∧
          witt_vector_constant_coeff (σ (z 0)) ≠ 0 ∧ witt_vector_constant_coeff (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l)) (sq_2 (index_type_b_index_type_construction.map (MvPolynomial.map σ)) (σ m0) q) = 0

end bounded_height_framework_2.D
