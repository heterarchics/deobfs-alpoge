import Proofs.smooth_homogeneous_poly
import Proofs.bounded_height_covering

noncomputable section
namespace bounded_height_framework.D
open NumberField Polynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section
variable {R : Type} [CommRing R]
def extend_index_to_fin7 (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)
def valuation_subring_ring_hom_quadratic_adjoin_valuation (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![extend_index_to_fin7 G, MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]
end

structure monic_homogeneous_degree_structure {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure hensel_type_irreducibility_structure {K : Type} [Field K] (a N : ℕ) (G : (analytic_growth_bounds K)[X]) (α β : K) (lam : analytic_growth_bounds K) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : quotient_etale_pderiv_vanishing a N G
  is_homogeneous_2 : lam.IsHomogeneous (a - 1)
  irreducible_of_monic_mod_maximal : Irreducible G
  R : ∀ h : analytic_growth_bounds K, h ∣ residue_map_abbrev G (derivative G) → h ∣ residue_map_abbrev G (weighted_derivative_combination G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def spectral_decomposition_core (a N : ℕ) : ℕ := 8 * a * N ^ 2
def bound_intermediate (a N : ℕ) : ℕ := spectral_decomposition_core a N * (a * N + 2) + 2 * a * (N - 1)
def bound_upper_root_height_bounds_3 (a N : ℕ) : ℕ := bound_intermediate a N + 100 * a ^ 2 * N ^ 4 + 5
def bound_scaled_by_degree (a N d : ℕ) : ℕ := 2 * (d + 1) * bound_upper_root_height_bounds_3 a N
def wt (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]
abbrev uniform_degree_two : Fin 5 → ℕ := fun _ => 2
def witt_vector_constant_coeff {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K := WittVector.constantCoeff

def p_adic_criterion_hypothesis_root_height_bounds_3_2 : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], bound_upper_root_height_bounds_3 a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))[X]) (m0 : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ζ : Fin 5 → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (α β : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (lam : analytic_growth_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), monic_homogeneous_degree_structure a N G →
    hensel_type_irreducibility_structure a N (G.map (MvPolynomial.map witt_vector_constant_coeff)) α β lam →
    MvPolynomial.eval ![0, 1] (residue_map_abbrev (G.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (G.map (MvPolynomial.map witt_vector_constant_coeff)))) ≠ 0 →
    MvPolynomial.eval ![witt_vector_constant_coeff (ζ 0), witt_vector_constant_coeff (ζ 2)]
      (residue_map_abbrev (G.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (G.map (MvPolynomial.map witt_vector_constant_coeff)))) ≠ 0 →
    witt_vector_constant_coeff (ζ 0) ≠ 0 → witt_vector_constant_coeff m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (valuation_subring_ring_hom_quadratic_adjoin_valuation G m0 q) = 0) →
    ∃ P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) uniform_degree_two, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (bound_upper_root_height_bounds_3 a N) ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (wt a) (bound_intermediate a N) ∧
      P ∈ (Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (MvPolynomial.X 0) ^ (bound_intermediate a N + 1)} ⊔
          evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 (bound_upper_root_height_bounds_3 a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (teichm_ller_lift p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (valuation_subring_ring_hom_quadratic_adjoin_valuation G m0 q))) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (bound_upper_root_height_bounds_3 a N) ∧
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) uniform_degree_two ζ P ≠ 0

def multi_ring_hom_criterion : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (h_index_construction : ℝ), 0 ≤ h_index_construction → 2 * d * bound_upper_root_height_bounds_3 a N ≤ k →
    (∀ i, ∃ P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) uniform_degree_two, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (bound_upper_root_height_bounds_3 a N) ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (wt a) (bound_intermediate a N) ∧
      P ∈ (Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (MvPolynomial.X 0) ^ (bound_intermediate a N + 1)} ⊔
          evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 (bound_upper_root_height_bounds_3 a N) (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (teichm_ller_lift p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
            (valuation_subring_ring_hom_quadratic_adjoin_valuation (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (bound_upper_root_height_bounds_3 a N) ∧
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) uniform_degree_two (fun l => σ i (z l)) P ≠ 0) →
    ∃ is_valid_config ∈ null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => teichm_ller_lift p (fun _ : Fin 5 × Fin d => 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q.2)) (valuation_subring_ring_hom_quadratic_adjoin_valuation G m0 q.1))
        (fun q => (fun l => h_index_construction * wt a l) q.1) (fun _ => d * bound_intermediate a N * h_index_construction)
        (fun j _ => (∏ i, map_stab p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^ (fun _ : ℕ => bound_intermediate a N + 1) j) 1,
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) is_valid_config ≠ 0

def main_reduction_property_root_height_bounds_3 (sigma_embedding_s_component : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F), matrix_step_function_data_structure a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((sigma_embedding_s_component a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + polynomial_in_X_height G + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lam + Real.log |(discr F : ℝ)|) < diophantine_approximation_height_bounds.ht t →
    ∃ (J : ℝ) (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (h_index_construction : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ h_index_construction ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ h_index_construction * wt a l * J ∧ h_index_construction * wt a l ≤ 1 / 5) ∧
      (∀ i, (valuation_subring_ring_hom_quadratic_adjoin_valuation index_type_b_index_type_construction m0 i).totalDegree ≤ bound_scaled_by_degree a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((valuation_subring_ring_hom_quadratic_adjoin_valuation index_type_b_index_type_construction m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (valuation_subring_ring_hom_quadratic_adjoin_valuation index_type_b_index_type_construction m0 i) = 0) ∧
      negation_vector (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * bound_intermediate a N * h_index_construction : ℝ) + 1 / bound_scaled_by_degree a N d ≤ (bound_intermediate a N + 1 : ℕ) * (negation_vector (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ negation_vector M ≤ bound_scaled_by_degree a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ¬ (p : ℤ) ∣ M → bound_scaled_by_degree a N d < p →
        ∃ (α' β' : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (h_poly_witness : analytic_growth_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), monic_homogeneous_degree_structure a N (index_type_b_index_type_construction.map (MvPolynomial.map σ)) ∧
          hensel_type_irreducibility_structure a N ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_vector_constant_coeff)) α' β' h_poly_witness ∧
          MvPolynomial.eval ![0, 1] (residue_map_abbrev ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_vector_constant_coeff))
            (derivative ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_vector_constant_coeff)))) ≠ 0 ∧
          MvPolynomial.eval ![witt_vector_constant_coeff (σ (z 0)), witt_vector_constant_coeff (σ (z 2))]
            (residue_map_abbrev ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_vector_constant_coeff))
              (derivative ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_vector_constant_coeff)))) ≠ 0 ∧
          witt_vector_constant_coeff (σ (z 0)) ≠ 0 ∧ witt_vector_constant_coeff (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l)) (valuation_subring_ring_hom_quadratic_adjoin_valuation (index_type_b_index_type_construction.map (MvPolynomial.map σ)) (σ m0) q) = 0

end bounded_height_framework.D
