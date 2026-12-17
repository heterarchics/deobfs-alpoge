import Proofs.algebraic_group_decomposition
import Proofs.height_growth_bounded
import Proofs.cayley_transform_lie_algebra_2
import Proofs.poincare_series_coequivariance

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
open Matrix Complex MvPolynomial
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level inner_product_of_Z_up shift_le_out)

section
variable (D : data_bundle_almost_complex_lattice_automorphic)
def hensel_structure (Γ : Subgroup (gl_int D.n)) (k : ℕ) (f : vec_2 D.n ℝ → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ y ∈ D.X, f (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * f y
def alternating_form (Γ : Subgroup (gl_int D.n)) : Set (vec_2 D.n ℝ → ℂ) := {f | ∃ k, D.smooth_decay_condition f ∧ hensel_structure D Γ k f ∧ shift_le_out D k f}
def symmetric_matrix_def (M : ℕ) (Λ : Subgroup (gl_int D.n)) : Prop := Λ ≤ D.tag_of M ∧ (Λ.subgroupOf (D.tag_of M)).FiniteIndex
def p_adic_condition (M : ℕ) {κ : Type} (θ : vec_2 D.n ℝ → κ → ℂ) (k : ℕ) : Prop := 0 < k ∧ ∀ j f, D.symplectic_change_of_basis M (k * j) f ↔
  ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
def special_theta_set (B₀ : period_domain_seminorm_axiom_bundle D.L D.y₀) (y : vec_2 D.n ℝ) : Matrix (Fin D.n) (Fin (good_dim D.L D.y₀)) ℂ := D.e2 (D.co D.y₀ y) * of B₀
end
def small_nats_distinct_mod_p_private {A κ : Type} (b : κ → ℕ) (u : A → κ → ℂ) (S : Set A) : Set (κ → ℂ) :=
  {x | ∃ s : ℂ, s ≠ 0 ∧ ∃ y ∈ S, ∀ i, x i = s ^ b i * u y i}
def finite_generation_bound {κ : Type} (S : Set (κ → ℂ)) (n : ℕ) : Prop := ∀ q : Fin (n + 1) → MvPolynomial κ ℂ,
  ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ S
def field_data_tuple (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ : ℕ) (κ : Type) [Fintype κ], (vec_2 D.n ℝ → κ → ℂ) → Finset (Finset κ) → Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ 𝒯

def realization_and_frame_condition : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ (B₀ : period_domain_seminorm_axiom_bundle D.L D.y₀) (T : period_domain_seminorm_axiom_bundle D.L D.y₀ → vec_2 D.n ℂ) (d : period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ) (c : ℝ), 0 < c ∧
  (∀ F, AnalyticAt ℂ d F ∧ (d F ≠ 0 → AnalyticAt ℂ T F)) ∧
  (∃ C : Matrix (Fin (good_dim D.L D.y₀)) (Fin D.n) ℂ, ∀ F, d F = (C * of F).det) ∧ ∀ y ∈ D.X, matrix_factorization_of_submodule D.L D.y₀ y (special_theta_set D B₀ y) ∧
    matrix_factorization_of_submodule D.L D.y₀ y (D.filter_add_step y * of B₀ :) ∧ ‖d (D.filter_add_step y * of B₀ :)‖ * inner_product_of_Z_up D y = 1 ∧
    ‖((special_theta_set D B₀ y)ᴴ * transpose_relation D.L ℂ * special_theta_set D B₀ y).det‖ = c * inner_product_of_Z_up D y ∧ (∀ g : sq_matrix D.n ℂ, d (g * special_theta_set D B₀ y :) = D.twisted_determinant g y) ∧
    ∀ F, matrix_factorization_of_submodule D.L D.y₀ y F → T F = D.co D.y₀ y ∧ ∃ u : Matrix _ _ ℂ, u.det ≠ 0 ∧ of F = special_theta_set D B₀ y * u ∧ d F = u.det
def lie_hypotheses_imply_frame : Prop := Lie.main_structural_properties → Lie.coefficient_integral_formula → realization_and_frame_condition
def domain_topology_conditions : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ContinuousOn (D.co D.y₀) D.X ∧ Bornology.IsBounded (D.co D.y₀ '' D.X) ∧ IsClosed D.X ∧
  (∃ O, IsOpen O ∧ D.co D.y₀ '' D.X = O ∩ LinearMap.range (D.pm D.y₀).mulVecLin) ∧
  ∃ ψ : vec_2 D.n ℂ → vec_2 D.n ℝ, ContinuousOn ψ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, ψ (D.co D.y₀ y) = y
def main_implication_to_good_charts : Prop := Lie.main_structural_properties → Lie.coefficient_integral_formula → realization_and_frame_condition → domain_topology_conditions
def automorphic_function_algebra : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, (∀ g, D.smooth_decay_condition (D.twisted_determinant g)) ∧ (∀ f, D.smooth_decay_condition f → ContinuousOn f D.X ∧
    (∃ φ, AnalyticOnNhd ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)) ∧
    ∀ γ, preserves_structure D.L D.y₀ γ → D.smooth_decay_condition fun y => f (multiplicative_action_instance γ y)) ∧
  ∀ (ι : Type) (f : ι → vec_2 D.n ℝ → ℂ), (∀ i, D.smooth_decay_condition (f i)) →
    (∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ y ∈ D.X, 1 + ‖y‖ ≤ R → ‖f i y‖ ≤ u i) → D.smooth_decay_condition fun y => ∑' i, f i y
def frame_topology_imply_algebra_automorphic_forms_approximation_2 : Prop := realization_and_frame_condition → domain_topology_conditions → automorphic_function_algebra
def holomorphic_chart_existence : Prop := field_data_tuple fun D _ _ _ θ _ => ∀ U y, D.compatible_tau_lie U y → ∃ (r : ℝ) (Φ : (Fin (D.product_height U y) → ℂ) → vec_2 D.n ℝ), 0 < r ∧
  Φ 0 = y ∧ (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.shifted_set U y) ∧
  (∀ f, D.smooth_decay_condition f → DifferentiableOn ℂ (fun w => f (Φ w)) (Metric.ball 0 r)) ∧ ∀ s : ℂ, s ≠ 0 →
    Function.Injective (fderiv ℂ (fun w : Fin (D.product_height U y + 1) → ℂ => (s + w 0) • θ (Φ (Fin.tail w))) 0)
def lie_hypotheses_imply_charts_automorphic_forms_approximation_2 : Prop := Lie.main_structural_properties → Lie.coefficient_integral_formula → F.gram_matrix_determinant → realization_and_frame_condition → domain_topology_conditions → holomorphic_chart_existence

def ackermann_growth_bounds_3 : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, (∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, 1 ≤ C * inner_product_of_Z_up D y * (1 + ‖y‖) ^ k) ∧ ∀ Γ ≤ D.tag_of 1,
  automorphic_forms.integer_matrix_properties.automorphic_data_axioms D.X (fun γ : Γ => multiplicative_action_instance γ.1) (fun γ => D.twisted_determinant (integer_cast_bound_at_level D γ.1)) (fun y => √(inner_product_of_Z_up D y)) fun y => 1 + ‖y‖
def growth_bound_implies_main_condition : Prop := F.theta_abelian_variety_heights → matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property → realization_and_frame_condition → ackermann_growth_bounds_3
def final_property (D : data_bundle_almost_complex_lattice_automorphic) (Γ : Subgroup (gl_int D.n)) (k : ℕ) (h : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) : ℂ :=
  ∑' γ : Γ, h (multiplicative_action_instance γ.1 y) / D.twisted_determinant (integer_cast_bound_at_level D γ.1) y ^ k
def series_convergence_and_nonvanishing : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∀ Γ ≤ D.tag_of 1, (∀ h ∈ D.tempered_analytic_functions, ∀ᶠ k in Filter.atTop, final_property D Γ k h ∈ D.tempered_analytic_functions ∧
    hensel_structure D Γ k (final_property D Γ k h) ∧ shift_le_out D k (final_property D Γ k h) ∧
      ∀ y ∈ D.X, Summable fun γ : Γ => h (multiplicative_action_instance γ.1 y) / D.twisted_determinant (integer_cast_bound_at_level D γ.1) y ^ k) ∧
  ∀ p ∈ D.X, ∃ Q ∈ D.tempered_analytic_functions, ∃ e : ℕ, 0 < e ∧ ∀ h ∈ D.tempered_analytic_functions, h * Q ∈ D.tempered_analytic_functions ∧
    (h p ≠ 0 → ∀ᶠ m in Filter.atTop, final_property D Γ (e * m) (h * Q) p ≠ 0)
def convergence_implies_main_condition : Prop := F.theta_abelian_variety_heights → domain_topology_conditions → automorphic_function_algebra → ackermann_growth_bounds_3 → series_convergence_and_nonvanishing
def automorphic_form_invariance_equiv : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∀ Γ ≤ D.tag_of 1, alternating_form D Γ ⊆ D.tempered_analytic_functions ∧
  (∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (alternating_form D Γ) W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions W ∧ jet_universe_contains_special_set Γ W = W) ∧
  ∀ y ∈ D.X, ∀ T ⊆ D.X, T.Finite → y ∉ jet_universe_contains_special_set Γ T → ∃ f ∈ alternating_form D Γ, f y ≠ 0 ∧ ∀ t ∈ T, f t = 0
def separation_implies_main_condition : Prop := F.theta_abelian_variety_heights → domain_topology_conditions → automorphic_function_algebra → ackermann_growth_bounds_3 → automorphic_form_invariance_equiv
def separation_implies : Prop := F.theta_abelian_variety_heights → automorphic_form_invariance_equiv → approximate_eigenvector_condition
def analytic_torsor_property : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∀ Γ ≤ D.tag_of 1, ∀ W, ring_like_structure_on_relation D.L D.y₀ Γ W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (alternating_form D Γ) W
def local_global_equivalence_theorem : Prop := F.theta_abelian_variety_heights → realization_and_frame_condition → automorphic_function_algebra → analytic_torsor_property

def jet_extension_local : Prop := field_data_tuple fun D M _ _ θ 𝒯 => ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ y ∈ D.X,
  ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖ → y ∈ jet_universe_contains_special_set (D.tag_of M) K
def to_p_adic_l_function_existence_3 : Prop := domain_topology_conditions → jet_extension_local
def neighborhood_growth_bound : Prop := def_inductive_property_over_bases fun D _ _ _ θ => ∀ U y, D.compatible_tau_lie U y → finite_generation_bound (small_nats_distinct_mod_p_private (fun _ => 1) θ (D.shifted_set U y)) (D.product_height U y + 1)
def neighborhood_bound_from_multiple_hypotheses : Prop := matrix_quadratic_form_bounds.F.adjoin_range_T → matrix_quadratic_form_bounds.F.subharmonic_constancy → matrix_quadratic_form_bounds.F.domain_regular_axiom → F.gram_matrix_determinant → master_axioms → neighborhood_growth_bound
def zilber_pink_proof : Prop := def_inductive_property_over_bases fun D M κ _ θ => ∀ k b Λ, ∀ u ∈ D.tempered_analytic_functions, p_adic_condition D M θ k → symmetric_matrix_def D M Λ → hensel_structure D Λ (k * b) u →
  ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧ ∀ s : ℂ, ∀ y ∈ D.X, (P.map (eval (s • θ y))).eval (s ^ b * u y) = 0
def polynomial_annihilation_theorem : Prop := F.theta_abelian_variety_heights → automorphic_function_algebra → ackermann_growth_bounds_3 → zilber_pink_proof
def prime_ideal_root_transfer : Prop := ∀ (κ : Type) [Fintype κ] (S : Set (κ ⊕ Unit → ℂ)) (n : ℕ) (P : Polynomial (MvPolynomial κ ℂ)),
  (vanishingIdeal ℂ S).IsPrime → P.Monic → (∀ x ∈ S, (P.map (eval (x ∘ Sum.inl))).eval (x (.inr ())) = 0) →
    finite_generation_bound ((· ∘ Sum.inl) '' S) n → finite_generation_bound S n
def refined_iterate_covering : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, (∀ M, 0 < M → symmetric_matrix_def D 1 (D.tag_of M)) ∧ ∀ Γ, galois_scheme_definitions D.L D.y₀ Γ → Γ ≤ D.tag_of 1 ∧
  ∃ Λ ≤ Γ, symmetric_matrix_def D 1 Λ ∧ symmetric_matrix_def D 3 Λ ∧ ∀ γ ∈ D.tag_of 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
def implies_subgroup_covering : Prop := F.theta_abelian_variety_heights → refined_iterate_covering
def stability_implies_membership : Prop := field_data_tuple fun D M _ _ θ 𝒯 => ∀ k b Λ U y, ∀ u ∈ D.tempered_analytic_functions, p_adic_condition D M θ k → symmetric_matrix_def D M Λ → hensel_structure D Λ (k * b) u → D.compatible_tau_lie U y →
  let A := small_nats_distinct_mod_p_private (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) (D.shifted_set U y)
  ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), x ∘ Sum.inl ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) → x ∈ A
def to_p_adic_l_function_existence_2 : Prop := matrix_quadratic_form_bounds.analytic_zariski_dense_extension → F.theta_abelian_variety_heights → F.gram_matrix_determinant → F.galois_gl_finite_fiber → F.axiom_compact_finiteness → refined_iterate_covering → domain_topology_conditions → automorphic_function_algebra → ackermann_growth_bounds_3 → holomorphic_chart_existence → jet_extension_local → neighborhood_growth_bound → zilber_pink_proof → prime_ideal_root_transfer → stability_implies_membership
def tate_curve_property : Prop := def_inductive_property_over_bases fun D M _ _ _ => ∀ Λ U y, symmetric_matrix_def D M Λ → D.compatible_tau_lie U y →
  matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (alternating_form D Λ) (jet_universe_contains_special_set Λ (D.shifted_set U y))
def hypotheses_implies_subgroup_bound : Prop := F.theta_abelian_variety_heights → F.gram_matrix_determinant → ackermann_growth_bounds_3 → automorphic_form_invariance_equiv → stability_implies_membership → tate_curve_property
def subgroup_order_bound : Prop := ∀ (n : ℕ) (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ special_mu_set L →
  galois_scheme_definitions L J₀ Γ → structural_properties L J₀ Γ
def main_conclusion_conjunction : Prop := matrix_quadratic_form_bounds.F.height_bound_implications → matrix_quadratic_form_bounds.F.range_el_three_inr → matrix_quadratic_form_bounds.F.group_action_dimension_transfer_irreducible_component_dimension_3 → matrix_quadratic_form_bounds.F.domain_regular_axiom → matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms → F.theta_abelian_variety_heights → F.gram_matrix_determinant → F.axiom_equivariance → master_axioms → approximate_eigenvector_condition → refined_iterate_covering → automorphic_function_algebra →
  automorphic_form_invariance_equiv → analytic_torsor_property → tate_curve_property → (divisibility_base_property → subgroup_order_bound) ∧ siegel_parabolic_covering

end almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
