import Proofs.smooth_homogeneous_poly
import Proofs.bounded_height_covering

noncomputable section
namespace bounded_height_framework.D
open NumberField Polynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set)

section
variable {R : Type} [CommRing R]
def extend_index_to_fin7 (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)
def t_pow_r_eq (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![extend_index_to_fin7 G, MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]
end

structure monic_homogeneous_degree_structure {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure hensel_type_irreducibility_structure {K : Type} [Field K] (a N : ℕ) (G : (symplectic_change_of_basis K)[X]) (α β : K) (lam : symplectic_change_of_basis K) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : complex_structure_matrix a N G
  is_homogeneous_2 : lam.IsHomogeneous (a - 1)
  divisor_x_is_variable : Irreducible G
  R : ∀ h : symplectic_change_of_basis K, h ∣ lift_zmod_equidistribution_approximation G (derivative G) → h ∣ lift_zmod_equidistribution_approximation G (weighted_derivative_combination G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def spectral_decomposition_core (a N : ℕ) : ℕ := 8 * a * N ^ 2
def d_scaler_nonzero (a N : ℕ) : ℕ := spectral_decomposition_core a N * (a * N + 2) + 2 * a * (N - 1)
def bound_upper_root_height_bounds_3 (a N : ℕ) : ℕ := d_scaler_nonzero a N + 100 * a ^ 2 * N ^ 4 + 5
def bound_scaled_by_degree (a N d : ℕ) : ℕ := 2 * (d + 1) * bound_upper_root_height_bounds_3 a N
def wt (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]
abbrev uniform_degree_two : Fin 5 → ℕ := fun _ => 2
def quotient_is_reduced {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K := WittVector.constantCoeff

def p_adic_criterion_hypothesis_root_height_bounds_3_2 : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], bound_upper_root_height_bounds_3 a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (positive_valuation_set p)))[X]) (m0 : WittVector p (positive_valuation_set p)) (ζ : Fin 5 → WittVector p (positive_valuation_set p))
    (α β : positive_valuation_set p) (lam : symplectic_change_of_basis (positive_valuation_set p)), monic_homogeneous_degree_structure a N G →
    hensel_type_irreducibility_structure a N (G.map (MvPolynomial.map quotient_is_reduced)) α β lam →
    MvPolynomial.eval ![0, 1] (lift_zmod_equidistribution_approximation (G.map (MvPolynomial.map quotient_is_reduced)) (derivative (G.map (MvPolynomial.map quotient_is_reduced)))) ≠ 0 →
    MvPolynomial.eval ![quotient_is_reduced (ζ 0), quotient_is_reduced (ζ 2)]
      (lift_zmod_equidistribution_approximation (G.map (MvPolynomial.map quotient_is_reduced)) (derivative (G.map (MvPolynomial.map quotient_is_reduced)))) ≠ 0 →
    quotient_is_reduced (ζ 0) ≠ 0 → quotient_is_reduced m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (t_pow_r_eq G m0 q) = 0) →
    ∃ P : main_hypotheses_bundle_automorphic_transfer_framework_2 (positive_valuation_set p) uniform_degree_two, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (positive_valuation_set p) 1 (bound_upper_root_height_bounds_3 a N) ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (positive_valuation_set p) (wt a) (d_scaler_nonzero a N) ∧
      P ∈ (Submodule.span (positive_valuation_set p) {conjugate_tau p uniform_degree_two (positive_valuation_set p) (MvPolynomial.X 0) ^ (d_scaler_nonzero a N + 1)} ⊔
          evaluation_submodule_bounded_height_framework p (positive_valuation_set p) 2 (bound_upper_root_height_bounds_3 a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (teichm_ller_lift p uniform_degree_two (positive_valuation_set p)) (t_pow_r_eq G m0 q))) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (positive_valuation_set p) 1 (bound_upper_root_height_bounds_3 a N) ∧
      ev (positive_valuation_set p) uniform_degree_two ζ P ≠ 0

def multi_ring_hom_criterion : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (positive_valuation_set p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (h_index_construction : ℝ), 0 ≤ h_index_construction → 2 * d * bound_upper_root_height_bounds_3 a N ≤ k →
    (∀ i, ∃ P : main_hypotheses_bundle_automorphic_transfer_framework_2 (positive_valuation_set p) uniform_degree_two, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (positive_valuation_set p) 1 (bound_upper_root_height_bounds_3 a N) ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (positive_valuation_set p) (wt a) (d_scaler_nonzero a N) ∧
      P ∈ (Submodule.span (positive_valuation_set p) {conjugate_tau p uniform_degree_two (positive_valuation_set p) (MvPolynomial.X 0) ^ (d_scaler_nonzero a N + 1)} ⊔
          evaluation_submodule_bounded_height_framework p (positive_valuation_set p) 2 (bound_upper_root_height_bounds_3 a N) (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (teichm_ller_lift p uniform_degree_two (positive_valuation_set p))
            (t_pow_r_eq (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (positive_valuation_set p) 1 (bound_upper_root_height_bounds_3 a N) ∧
      ev (positive_valuation_set p) uniform_degree_two (fun l => σ i (z l)) P ≠ 0) →
    ∃ hypothesis_structure_nonzero_weights ∈ null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (positive_valuation_set p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => teichm_ller_lift p (fun _ : Fin 5 × Fin d => 2) (positive_valuation_set p) (l, q.2)) (t_pow_r_eq G m0 q.1))
        (fun q => (fun l => h_index_construction * wt a l) q.1) (fun _ => d * d_scaler_nonzero a N * h_index_construction)
        (fun j _ => (∏ i, conjugate_tau p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^ (fun _ : ℕ => d_scaler_nonzero a N + 1) j) 1,
      ev (positive_valuation_set p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) hypothesis_structure_nonzero_weights ≠ 0

def main_reduction_property_root_height_bounds_3 (sigma_embedding_s_component : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (symplectic_change_of_basis F)[X]) (α β : F) (lam : symplectic_change_of_basis F), matrix_step_function_data_structure a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((sigma_embedding_s_component a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + polynomial_in_X_height G + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lam + Real.log |(discr F : ℝ)|) < diophantine_approximation_height_bounds.ht t →
    ∃ (J : ℝ) (lie_subalgebra_carrier_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (h_index_construction : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ h_index_construction ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ h_index_construction * wt a l * J ∧ h_index_construction * wt a l ≤ 1 / 5) ∧
      (∀ i, (t_pow_r_eq lie_subalgebra_carrier_condition m0 i).totalDegree ≤ bound_scaled_by_degree a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((t_pow_r_eq lie_subalgebra_carrier_condition m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (t_pow_r_eq lie_subalgebra_carrier_condition m0 i) = 0) ∧
      one_le_pow_2 (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * d_scaler_nonzero a N * h_index_construction : ℝ) + 1 / bound_scaled_by_degree a N d ≤ (d_scaler_nonzero a N + 1 : ℕ) * (one_le_pow_2 (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ one_le_pow_2 M ≤ bound_scaled_by_degree a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (positive_valuation_set p)), ¬ (p : ℤ) ∣ M → bound_scaled_by_degree a N d < p →
        ∃ (α' β' : positive_valuation_set p) (h_poly_witness : symplectic_change_of_basis (positive_valuation_set p)), monic_homogeneous_degree_structure a N (lie_subalgebra_carrier_condition.map (MvPolynomial.map σ)) ∧
          hensel_type_irreducibility_structure a N ((lie_subalgebra_carrier_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map quotient_is_reduced)) α' β' h_poly_witness ∧
          MvPolynomial.eval ![0, 1] (lift_zmod_equidistribution_approximation ((lie_subalgebra_carrier_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map quotient_is_reduced))
            (derivative ((lie_subalgebra_carrier_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map quotient_is_reduced)))) ≠ 0 ∧
          MvPolynomial.eval ![quotient_is_reduced (σ (z 0)), quotient_is_reduced (σ (z 2))]
            (lift_zmod_equidistribution_approximation ((lie_subalgebra_carrier_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map quotient_is_reduced))
              (derivative ((lie_subalgebra_carrier_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map quotient_is_reduced)))) ≠ 0 ∧
          quotient_is_reduced (σ (z 0)) ≠ 0 ∧ quotient_is_reduced (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l)) (t_pow_r_eq (lie_subalgebra_carrier_condition.map (MvPolynomial.map σ)) (σ m0) q) = 0

end bounded_height_framework.D
