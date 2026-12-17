import Proofs.valuation_schanuel_definitions
import Proofs.descent_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density
open Matrix MvPolynomial
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local weight_distribution_existence is_p_adic_valuation_cond derivation_logarithmic_derivative_integrality dual_galois_extension_property schanuel_type_statement
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up)

def generic_point_dense_in_prime_variety_smoothness_elimination_density_2 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)), P.IsPrime → ∀ h ∉ P,
  zeroLocus ℂ P ⊆ closure {x ∈ zeroLocus ℂ P | eval x h ≠ 0}
def function_growth_property : Prop := ∀ (E B : Type) [TopologicalSpace E] [T2Space E] [TopologicalSpace B] [T2Space B] [LocallyConnectedSpace B]
  (p : E → B) (U : Set B) (G : Set (E → E)), Continuous p → IsOpen U → IsLocalHomeomorphOn p (p ⁻¹' U) →
  (∀ g ∈ G, Continuous g ∧ ∀ x, p (g x) = p x) →
  (∀ b ∈ U, ∃ K, IsCompact K ∧ ∀ᶠ b' in nhds b, ∀ x, p x = b' → ∃ g ∈ G, ∃ k ∈ K, x = g k) → IsCoveringMapOn p U
def derivations_extend_to_transcendence_basis : Prop := ∀ (R : Type) [CommRing R] (ι : R →+* ℂ) (d : R →+ ℂ), Function.Injective ι →
  (∀ a b, d (a * b) = ι a * d b + ι b * d a) → ∃ δ : Derivation ℚ ℂ ℂ, ∀ a, δ (ι a) = d a
def dense_nondegenerate_coefficients_smoothness_elimination_density_2 : Prop := ∀ (e r : ℕ) (Ω : Set (Fin e → ℂ)) (z : (Fin e → ℂ) → Fin r → ℂ), IsOpen Ω → DifferentiableOn ℂ z Ω →
  Dense {c : Fin e → Fin r → ℂ | ∀ v ∈ Ω, z v ≠ 0 → of c *ᵥ z v = 0 → ∀ ξ, of c *ᵥ fderiv ℂ z v ξ = 0 → ξ = 0}

section
variable (D : data_bundle_almost_complex_lattice_automorphic) (β : Fin (derivation_as_end D) → vec_2 D.n ℂ)
def saturation_set : Set (Fin (derivation_as_end D) → ℂ) := {v | ∑ i, v i • β i ∈ D.co D.y₀ '' D.X}
def scaled_y0 (v : Fin (derivation_as_end D) → ℂ) : vec_2 D.n ℝ := Function.invFunOn (D.co D.y₀) D.X (∑ i, v i • β i)
def special_element_condition_special_element_closure_congruence (M w : ℕ) (s : vec_2 D.n ℝ → Fin (derivation_as_end D + 1) → ℂ) (𝔇 : MvPolynomial (Fin (derivation_as_end D + 1)) ℂ) (h : vec_2 D.n ℝ → ℂ) : Prop := cartan_matrix_condition D β ∧
  (∃ m, D.symplectic_change_of_basis M m h ∧ m + (w * (derivation_as_end D + 1) + 1) = w * 𝔇.totalDegree) ∧ ∀ y ∈ D.X, eval (s y) 𝔇 = h y * taylor_determinant D β s y
end
def m_def_5 : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, (∃ β, cartan_matrix_condition D β) ∧ Set.InjOn (D.co D.y₀) D.X ∧ ∀ β, cartan_matrix_condition D β → IsOpen (saturation_set D β) ∧ Convex ℝ (saturation_set D β) ∧
  Bornology.IsBounded (saturation_set D β) ∧ ContinuousOn (scaled_y0 D β) (saturation_set D β) ∧
    ∃ cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ, ContinuousOn cd D.X ∧ ∀ y ∈ D.X, ∑ i, cd y i • β i = D.co D.y₀ y
def jacobian_determinant_bound_smoothness_elimination_density : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) β, cartan_matrix_condition D β → ∃ C : ℝ, ∀ φ : (Fin (derivation_as_end D) → ℂ) → Fin (derivation_as_end D) → ℂ,
  DifferentiableOn ℂ φ (Metric.ball 0 1) → Set.MapsTo φ (Metric.ball 0 1) (saturation_set D β) →
    ‖(fderiv ℂ φ 0).det‖ ^ 2 ≤ C * inner_product_of_Z_up D (scaled_y0 D β (φ 0))
def transfer_data_property : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) α (N : ℕ) β β', D'.matroid_isomorphism D α → (∀ i k, (α i k).den ∣ N) → 0 < N → cartan_matrix_condition D β → cartan_matrix_condition D' β' →
  Set.SurjOn (integrality_conditions_main α) D'.X D.X ∧ ∃ (h : derivation_as_end D' = derivation_as_end D) (J : vec_2 D'.n ℝ → Matrix (Fin (derivation_as_end D')) (Fin (derivation_as_end D')) ℂ),
    (∀ y ∈ D'.X, (J y).det ≠ 0) ∧ D'.smooth_decay_condition (fun y => (J y).det) ∧ (∀ f, D.smooth_decay_condition f → D'.smooth_decay_condition (fun x => f (integrality_conditions_main α x)) ∧ ∀ y ∈ D'.X, ∀ i,
      prime_span_is_prime D' (β' i) (fun x => f (integrality_conditions_main α x)) y = ∑ k, J y i k * prime_span_is_prime D (β (k.cast h)) f (integrality_conditions_main α y)) ∧ ∀ M k f, D.symplectic_change_of_basis M k f →
        D'.symplectic_change_of_basis (M * N ^ 2 * (transpose_relation D'.L ℤ).det.natAbs) k fun y => (J y).det ^ k * f (integrality_conditions_main α y)
def weight_distribution_existence : Prop := universal_tuple_predicate fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → transfer_structure_linear_algebra_transfer D M w z β lam ((Δ + 2) ^ c) B →
  ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, refined_local_solution_data D z Ξ ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ (∃ h, special_element_condition_special_element_closure_congruence D β M w s 𝔇 h) ∧
    ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) d ∧ structure_ambient_group_axioms D.X ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c)
      (w * (derivation_as_end D + 1) + 1) (fun y => d * (lam * taylor_determinant D β s y ^ w)) s
def parametric_transfer_property (S : zeta_measure_structure) : Prop := ∀ D₀, matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D₀ → ∀ n, ∃ (c : ℕ) (r : data_bundle_almost_complex_lattice_automorphic → ℕ → ℕ)
  (z : ∀ D M, vec_2 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, embedding_data_automorphic_transfer_framework D M w (z D M) ((X + 2) ^ c) ∧ definable_by_bounded_degree_polynomials D M w ((S.C D).θ M) (z D M) ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X →
    ∃ s 𝔇 β h, refined_local_solution_data D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ special_element_condition_special_element_closure_congruence D β M w s 𝔇 h) ∧
  ∀ D' ι' M', irreducibility_and_nonzero D' → theta_functoriality D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions ((X + Real.log N + 2) ^ c) d ∧ ∀ α, theta_functoriality D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.smooth_decay_condition j ∧ paired_relation_structure D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (integrality_conditions_main α y)) (z D' M')
theorem parametric_implies_namespace_transfer (S : zeta_measure_structure) (h : parametric_transfer_property S) : matrix_determinant_diophantine_approximation.parametric_transfer_property S := fun D₀ h₀ n => by
  obtain ⟨c, r, z, hz⟩ := h D₀ h₀ n
  refine ⟨c, r, z, fun D ι X M a b c d e f => ?_⟩
  obtain ⟨⟨w, h1, h2, h3⟩, h4⟩ := hz D ι X M a b c d e f
  exact ⟨⟨w, h1, h2⟩, fun Ξ h_stabilizer_15 => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ h_stabilizer_15; ⟨s, 𝔇, h5⟩, h4⟩
def goal_a : Prop := m_def_5 → auxiliary_linear_relation
def goal_b : Prop := m_def_5 → matrix_determinant_diophantine_approximation.compact_escape_bound → auxiliary_linear_relation → lam_power_invariance_axioms
def goal_c : Prop := m_def_5 → auxiliary_linear_relation → lift_property_through_extension
def goal_d : Prop := m_def_5 → transfer_data_property → lie_lattice_transfer_property_matrix_quadratic_form_bounds → homomorphism_compatibility → sl2_decomposition_existence → ∀ S, cross_domain_galois_bound S
def goal_e : Prop := divisibility_base_property → m_def_5 → matrix_determinant_diophantine_approximation.compact_escape_bound → generic_point_dense_in_prime_variety_smoothness_elimination_density_2 → function_growth_property → dense_nondegenerate_coefficients_smoothness_elimination_density_2 → weight_distribution_existence
def goal_f : Prop := divisibility_base_property → m_def_5 → matrix_determinant_diophantine_approximation.compact_escape_bound → generic_point_dense_in_prime_variety_smoothness_elimination_density_2 → derivations_extend_to_transcendence_basis → jacobian_determinant_bound_smoothness_elimination_density → transfer_data_property → multivariate_polynomial_perturbation → zero_set_measure_bound → polynomial_norm_bound_patching_and_fixed_points → derivative_ratio_bound_patching_and_fixed_points_3 → weight_distribution_existence → comparison_with_auxiliary_multiplier
def goal_g : Prop := ∀ S, m_def_5 → matrix_determinant_diophantine_approximation.extension_rank_statement → matrix_determinant_diophantine_approximation.vanishing_on_orbit_implies_zero → descent_approximation_framework.linear_independence_span_bound → matrix_determinant_diophantine_approximation.theta_condition S → cross_domain_galois_bound S → lam_power_invariance_axioms → weight_distribution_existence → comparison_with_auxiliary_multiplier → lift_property_through_extension → matrix_determinant_diophantine_approximation.transfer_property_matrix_determinant_diophantine_approximation → descent_approximation_framework.auxiliary_prop_b → descent_approximation_framework.auxiliary_prop_c → parametric_transfer_property S

end almost_complex_lattice_automorphic.smoothness_elimination_density
