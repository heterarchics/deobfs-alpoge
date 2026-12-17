import Proofs.group_action_analytic_solution
import Proofs.height_growth_bounded
import Proofs.cayley_transform_lie_algebra_2
import Proofs.uniformization_admissibility
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)

structure represented_structure (g : main_structure_unitary_approximation_setup) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : multiplicative_submultiplicative g →* Matrix p p ℤ
  K : upper_triangle_function g → Matrix p p ℝ
  H : upper_triangle_function g → Matrix p p ℝ
  analytic : matrix_analytic_on ℝ K g.X ∧ matrix_analytic_on ℝ H g.X
  pos : ∀ v ∈ g.X, (H v).PosDef ∧ ∀ w, matrix_fderiv ℝ H v w = H v * matrix_fderiv ℝ K v (I • w)
  inv : ∀ γ, ∀ v ∈ g.X, (int_to_real_matrix_map (ρ γ))ᵀ * H (extend_action γ v) * int_to_real_matrix_map (ρ γ) = H v
  grow_function : ∀ β, AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical → Set.MapsTo β bounded_coefficient_condition_bounded_growth_radical g.X → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ i j,
    |H (β u) i j| ≤ C * entropy_bound_function u ^ c ∧ |(H (β u))⁻¹ i j| ≤ C * entropy_bound_function u ^ c
structure chart_data_structure (D : data_bundle_almost_complex_lattice_automorphic) where
  N : ℕ
  B : Matrix (Fin D.n) (Fin N) ℂ
  Ω : Set (Fin N → ℂ)
  pt : (Fin N → ℂ) → vec_2 D.n ℝ
  cd : vec_2 D.n ℝ → Fin N → ℂ
  op : IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ Function.Injective B.mulVec ∧ D.pm D.y₀ * B = B
  bij : (∀ v ∈ Ω, pt v ∈ D.X ∧ cd (pt v) = v) ∧ ∀ y ∈ D.X, cd y ∈ Ω ∧ pt (cd y) = y ∧ B *ᵥ cd y = D.co D.y₀ y
  analytic : AnalyticOnNhd ℝ pt Ω ∧ ContinuousOn cd D.X
  cr : ∀ v ∈ Ω, ∀ w, fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w)
  jet_implies : ∀ γ, preserves_structure D.L D.y₀ γ → AnalyticOnNhd ℂ (fun v => cd (multiplicative_action_instance γ (pt v))) Ω
def compatible_polynomial_data {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) (M : ℕ) (a : D.tag_of M → (Fin c.N → ℂ) → Fin c.N → ℂ) (ρ : D.tag_of M →* sq_matrix D.n ℤ)
    (auxiliary_element_data bounded_degree_condition_witness_weighted_valuation : sq_matrix D.n (MvPolynomial (Fin c.N) ℂ)) : Prop := (∀ γ v, a γ v = c.cd (multiplicative_action_instance γ.1 (c.pt v)) ∧ ρ γ = γ.1.1) ∧
  ∀ v, auxiliary_element_data.map (MvPolynomial.eval v) = D.e2 (c.B *ᵥ v) ∧ bounded_degree_condition_witness_weighted_valuation.map (MvPolynomial.eval v) = D.e2 (-(c.B *ᵥ v))
def minimal_model_quantifier (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (g : main_structure_unitary_approximation_setup), (upper_triangle_function g → vec_2 D.n ℝ) → (multiplicative_submultiplicative g → D.tag_of M) → (sq_matrix D.n ℂ → matrix_over g ℂ) → Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) (c : chart_data_structure D) (M : ℕ) a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂, compatible_polynomial_data c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation →
    P D M ⟨Fin c.N, Fin D.n, D.tag_of M, c.Ω, a, ρ, auxiliary_element_data, bounded_degree_condition_witness_weighted_valuation, D.filter_add_step D.y₀, c.op.1, h₁, h₂⟩ c.pt id id
structure spanning_communicator_condition (D : data_bundle_almost_complex_lattice_automorphic) (B : Set (vec_2 D.n ℝ)) (Γ : Set (gl_int D.n)) (U : nat_le_mul_class D.n) : Prop where
  exists_intermediate_set : ∀ y ∈ B, D.stewart_theorem_identity U y ∧ B ⊆ D.shifted_set U y
  span : ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → gl_int D.n), (∀ i, γ i ∈ Γ) ∧ ∀ b : sq_matrix D.n ℚ,
    ad D.L ℚ x * b - b * ad D.L ℚ x = ∑ i, c i • ((γ i).1.map Int.cast * b * (γ i)⁻¹.1.map Int.cast - b)

def domain_topology_conditions : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : chart_data_structure D, ∀ M, ∃ a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation, compatible_polynomial_data c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation ∧ (∀ v ∈ c.Ω, a 1 v = v ∧ ∀ γ, a γ v ∈ c.Ω ∧
  AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)) ∧ bounded_degree_condition_witness_weighted_valuation * auxiliary_element_data = 1 ∧ D.filter_add_step D.y₀ * D.filter_add_step D.y₀ = D.filter_add_step D.y₀
def main_implication_to_good_charts : Prop := beta_representation_prop → Lie.main_structural_properties → Lie.coefficient_integral_formula → domain_topology_conditions
def degree_growth_transfer : Prop := ∀ (g : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point g d e)) Γ,
  good_set_conditions h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : represented_structure g p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ ∈ Γ, ∀ b ∈ Λ, R.ρ γ *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ, (R.K q.2.1 - R.K q'.2.1) *ᵥ (fun i => (b i : ℝ)) ∈
      Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
def implication_to_submodule_condition : Prop := beta_representation_prop → adjoin_range_T → local_diffeomorphism_consequences → invariant_function_constancy_good_uniformization_hypotheses → combined_property_def → degree_growth_transfer
def commutator_decomposition_condition : Prop := ∀ (g : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point g d e)) Γ,
  good_set_conditions h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : represented_structure g p), ∀ q ∈ S, ∀ q' ∈ S,
    ∃ (s : Finset (multiplicative_submultiplicative g)) (c : multiplicative_submultiplicative g → ℝ), (∀ γ ∈ s, γ ∈ Γ) ∧ ∀ b, (R.K q.2.1 - R.K q'.2.1) * b - b * (R.K q.2.1 - R.K q'.2.1) =
      ∑ γ ∈ s, c γ • (int_to_real_matrix_map (R.ρ γ) * b * int_to_real_matrix_map (R.ρ γ⁻¹) - b)
def implication_to_commutator_decomposition : Prop := beta_representation_prop → derivation_integrality → degree_growth_transfer → commutator_decomposition_condition
def pair_transition_existence : Prop := minimal_model_quantifier fun D _ g pt π _ => ∃ R : represented_structure g (Fin D.n), (∀ γ, R.ρ γ = (π γ).1.1) ∧ ∀ v, R.K v = (2 : ℝ) • ad D.L ℝ (pt v)
def implication_to_specialized_chart : Prop := matrix_entrywise_analytic_complex_structure_analytic_matrices.analytic_growth_bound_height_growth_analytic → pair_transition_existence
def analytic_selection_on_convex_set : Prop := minimal_model_quantifier fun D _ g pt π _ => ∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (full_point g d e)) Γ, good_set_conditions h S Γ → IsConnected S → ∃ U, spanning_communicator_condition D ((fun p => pt p.2.1) '' S) ((fun γ => (π γ).1) '' Γ) U
def analytic_continuation_implies_height_additivity : Prop := combined_property_def → commutator_decomposition_condition → pair_transition_existence → analytic_selection_on_convex_set
def goal_g : Prop := minimal_model_quantifier fun D _ g pt π ι => ∀ B (Γ : Subgroup (multiplicative_submultiplicative g)) U 𝔥 (E : Submodule ℂ (matrix_over g ℂ)), ∀ v ∈ g.X, pt v ∈ B →
  spanning_communicator_condition D B ((fun γ => (π γ).1) '' Γ) U → submodule_is_closed_under_commutator 𝔥 → (∀ γ ∈ Γ, inner_derivation_mod 𝔥 (conjugate_by_gamma_group_action_analytic_solution ℂ γ)) → (∀ b ∈ 𝔥, ev v b ∈ E) → ι 1 = 1 →
    D.product_height U (pt v) ≤ Module.finrank ℂ E
def analytic_disc_continuation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y t₀, D.is_good_embedding_p_adic_galois_framework y → t₀ ∈ ball (0 : ℂ) 1 → D.compatible_tau_lie U (y t₀) → (∀ᶠ t in 𝓝 t₀, y t ∈ D.shifted_set U (y t₀)) →
  D.compatible_tau_lie U (y 0) ∧ D.product_height U (y 0) = D.product_height U (y t₀) ∧ ∀ t ∈ ball (0 : ℂ) 1, y t ∈ D.shifted_set U (y 0)
def m_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (c : chart_data_structure D), ∃ 𝓗 : Subalgebra ℂ ((Fin c.N → ℂ) → ℂ),
  (∀ F, F ∈ 𝓗 ↔ (fun y => F (c.cd y)) ∈ D.tempered_analytic_functions) ∧ (∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧
    ∀ f, D.smooth_decay_condition f ↔ AnalyticOnNhd ℂ (fun v => f (c.pt v)) c.Ω
def implies_to_2 : Prop := differentiable_implies_analytic_good_uniformization_hypotheses → Lie.main_structural_properties → matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property → m_property
def jacobian_determinant_bound_group_action_analytic_solution : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (c : chart_data_structure D) (M k : ℕ) (f : Fin (c.N + 1) → vec_2 D.n ℝ → ℂ), (∀ i, D.symplectic_change_of_basis M k (f i)) →
  D.symplectic_change_of_basis M ((c.N + 1) * k + 1) fun y => (Matrix.of fun i => Fin.cons (f i y) fun p =>
    fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def jacobian_bound_from_structural : Prop := N.arc_relation_property → N.structural_axioms → N.spectral_data_statement → F.theta_abelian_variety_heights → matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property → m_property → jacobian_determinant_bound_group_action_analytic_solution
def derivation_approximation_framework : Prop := minimal_model_quantifier fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) 𝒯, 0 < M → D.Base M θ 𝒯 →
  ∀ T ∈ 𝒯, ∀ 𝒰, T ⊆ 𝒰 → ∀ c₀ ∈ 𝒰, ∃ U : proper_analytic_action_data g (Option κ), U.Γ = ⊤ ∧ U.Ω = g.X ∩ pt ⁻¹' nonvanishing_product_set D.X θ 𝒰 ∧
    (U.x = fun v => dx_ratio_eq_co_ratio θ c₀ 𝒰 (pt v)) ∧ good_element_structure_valuation_integral_closure_convergence U ∧ IsPreconnected U.Ω ∧ (U.Ω.Nonempty → ∃ P, ideal_is_prime_zero_locus U P) ∧
    ∀ v ∈ U.Ω, ∃ f : finset_inr_univ g → κ, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v)
def local_embedding_from_algebra : Prop := nonzero_set_preconnected → prime_ideal_zero_locus_existence → m_property → derivation_approximation_framework
def property_dimension_bound : Prop := ∀ (g : main_structure_unitary_approximation_setup) (m : Type) [Fintype m] (U : proper_analytic_action_data g m) P (f : finset_inr_univ g → m), ideal_is_prime_zero_locus U P →
  ∀ j, algebraic_dependence_symmetric_matrix_foundation U.Ω (fun v p => U.x v (f p)) fun v => U.x v j
def coordinate_separation_from_structural : Prop := prime_ideal_zero_locus_covering → lift_decomposition_property → property_dimension_bound
def jacobian_criterion_2 : Prop := minimal_model_quantifier fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) 𝒯 (U : proper_analytic_action_data g (Option κ)) P c₀
  (f : finset_inr_univ g → κ), 0 < M → 3 ∣ M → D.Base M θ 𝒯 → ideal_is_prime_zero_locus U P →
    (∀ v ∈ U.Ω, θ (pt v) c₀ ≠ 0 ∧ ∀ k, U.x v (some k) = matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (pt v) k) → ∀ v1 ∈ U.Ω,
      Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v1) → ∃ C : analytic_connection_data U v1, C.f = fun p => some (f p)
def hypotheses_h_implies_local_chart_const : Prop := beta_representation_prop → derivation_integrality → triangular_action_conditions → N.arc_relation_property → N.structural_axioms → matrix_entrywise_analytic_complex_structure_analytic_matrices.equivariance_of_matrix_family → m_property → jacobian_determinant_bound_group_action_analytic_solution → property_dimension_bound → jacobian_criterion_2
def main_theorem_hypothesis_conjunction : Prop := domain_topology_conditions → prime_ideal_divisibility_tools → nonempty_extension_existence_symmetric_matrix_foundation → nonempty_second_extension_existence → reduction_and_galois_descent → analytic_selection_on_convex_set → goal_g → analytic_disc_continuation → derivation_approximation_framework → jacobian_criterion_2 → good_uniformization_hypotheses
def alternative_conclusion : Prop := domain_topology_conditions → m_property → prime_ideal_zero_locus_existence → identity_principle_on_preconnected → prime_ideal_zero_locus_covering → analytic_selection_on_convex_set → derivation_approximation_framework → bounded_lattice_approximation
def separation_implies : Prop := F.theta_abelian_variety_heights → matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_matrix_properties → approximate_eigenvector_condition

end almost_complex_lattice_automorphic.group_action_analytic_solution
