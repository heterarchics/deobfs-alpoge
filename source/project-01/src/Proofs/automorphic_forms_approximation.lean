import Proofs.algebraic_group_decomposition
import Proofs.height_growth_bounded
import Proofs.cayley_transform_lie_algebra
import Proofs.poincare_series_coequivariance

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_compatible_data
open Matrix Complex MvPolynomial
open almost_complex_lattice_automorphic.height_growth_analytic (integer_matrix_cocycle quadratic_form_entry bounded_by_m)

section
variable (D : flatness_data)
def arithmetic_geometry_heights (Γ : Subgroup (gl_int D.n)) (k : ℕ) (f : vec_2 D.n ℝ → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ y ∈ D.X, f (H_det_one γ y) = D.twisted_determinant (integer_matrix_cocycle D γ) y ^ k * f y
def monomial_power_basis (Γ : Subgroup (gl_int D.n)) : Set (vec_2 D.n ℝ → ℂ) := {f | ∃ k, D.structure_differentiable_at_zero f ∧ arithmetic_geometry_heights D Γ k f ∧ bounded_by_m D k f}
def bounded_torsion_finiteness (M : ℕ) (Λ : Subgroup (gl_int D.n)) : Prop := Λ ≤ D.tag_of M ∧ (Λ.subgroupOf (D.tag_of M)).FiniteIndex
def weight_data (M : ℕ) {κ : Type} (θ : vec_2 D.n ℝ → κ → ℂ) (k : ℕ) : Prop := 0 < k ∧ ∀ j f, D.tangent_space_structure M (k * j) f ↔
  ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
def basis_matrix_construction (B₀ : dual_basis_structure_galois_valuation_descent D.L D.y₀) (y : vec_2 D.n ℝ) : Matrix (Fin D.n) (Fin (half_rank D.L D.y₀)) ℂ := D.e2 (D.co D.y₀ y) * of B₀
end
def count_ones {A κ : Type} (b : κ → ℕ) (u : A → κ → ℂ) (S : Set A) : Set (κ → ℂ) :=
  {x | ∃ s : ℂ, s ≠ 0 ∧ ∃ y ∈ S, ∀ i, x i = s ^ b i * u y i}
def finite_gen_and_algebraic_trivial {κ : Type} (S : Set (κ → ℂ)) (n : ℕ) : Prop := ∀ q : Fin (n + 1) → MvPolynomial κ ℂ,
  ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ S
def induction_on_multiples_of_three (P : ∀ (D : flatness_data) (_ : ℕ) (κ : Type) [Fintype κ], (vec_2 D.n ℝ → κ → ℂ) → Finset (Finset κ) → Prop) : Prop :=
  ∀ (D : flatness_data) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ 𝒯

def basis_change_with_height_control : Prop := ∀ D : flatness_data, ∃ (B₀ : dual_basis_structure_galois_valuation_descent D.L D.y₀) (T : dual_basis_structure_galois_valuation_descent D.L D.y₀ → vec_2 D.n ℂ) (d : dual_basis_structure_galois_valuation_descent D.L D.y₀ → ℂ) (c : ℝ), 0 < c ∧
  (∀ F, AnalyticAt ℂ d F ∧ (d F ≠ 0 → AnalyticAt ℂ T F)) ∧
  (∃ C : Matrix (Fin (half_rank D.L D.y₀)) (Fin D.n) ℂ, ∀ F, d F = (C * of F).det) ∧ ∀ y ∈ D.X, matrix_submodule_retraction D.L D.y₀ y (basis_matrix_construction D B₀ y) ∧
    matrix_submodule_retraction D.L D.y₀ y (D.prime_subgroup y * of B₀ :) ∧ ‖d (D.prime_subgroup y * of B₀ :)‖ * quadratic_form_entry D y = 1 ∧
    ‖((basis_matrix_construction D B₀ y)ᴴ * kernel_span_preserved D.L ℂ * basis_matrix_construction D B₀ y).det‖ = c * quadratic_form_entry D y ∧ (∀ g : sq_matrix D.n ℂ, d (g * basis_matrix_construction D B₀ y :) = D.twisted_determinant g y) ∧
    ∀ F, matrix_submodule_retraction D.L D.y₀ y F → T F = D.co D.y₀ y ∧ ∃ u : Matrix _ _ ℂ, u.det ≠ 0 ∧ of F = basis_matrix_construction D B₀ y * u ∧ d F = u.det
def lie_hypotheses_imply_frame : Prop := Lie.main_structural_properties → Lie.gaussian_integral_decomposition → basis_change_with_height_control
def stratification_existence : Prop := ∀ D : flatness_data, ContinuousOn (D.co D.y₀) D.X ∧ Bornology.IsBounded (D.co D.y₀ '' D.X) ∧ IsClosed D.X ∧
  (∃ O, IsOpen O ∧ D.co D.y₀ '' D.X = O ∩ LinearMap.range (D.pm D.y₀).mulVecLin) ∧
  ∃ ψ : vec_2 D.n ℂ → vec_2 D.n ℝ, ContinuousOn ψ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, ψ (D.co D.y₀ y) = y
def main_implication_to_good_charts : Prop := Lie.main_structural_properties → Lie.gaussian_integral_decomposition → basis_change_with_height_control → stratification_existence
def automorphic_function_algebra : Prop := ∀ D : flatness_data, (∀ g, D.structure_differentiable_at_zero (D.twisted_determinant g)) ∧ (∀ f, D.structure_differentiable_at_zero f → ContinuousOn f D.X ∧
    (∃ φ, AnalyticOnNhd ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)) ∧
    ∀ γ, preserves_structure D.L D.y₀ γ → D.structure_differentiable_at_zero fun y => f (H_det_one γ y)) ∧
  ∀ (ι : Type) (f : ι → vec_2 D.n ℝ → ℂ), (∀ i, D.structure_differentiable_at_zero (f i)) →
    (∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ y ∈ D.X, 1 + ‖y‖ ≤ R → ‖f i y‖ ≤ u i) → D.structure_differentiable_at_zero fun y => ∑' i, f i y
def frame_topology_imply_algebra_automorphic_forms_approximation_2 : Prop := basis_change_with_height_control → stratification_existence → automorphic_function_algebra
def holomorphic_chart_existence : Prop := induction_on_multiples_of_three fun D _ _ _ θ _ => ∀ U y, D.compatible_tau_lie U y → ∃ (r : ℝ) (Φ : (Fin (D.ex_mem_degree_sum U y) → ℂ) → vec_2 D.n ℝ), 0 < r ∧
  Φ 0 = y ∧ (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.shifted_set U y) ∧
  (∀ f, D.structure_differentiable_at_zero f → DifferentiableOn ℂ (fun w => f (Φ w)) (Metric.ball 0 r)) ∧ ∀ s : ℂ, s ≠ 0 →
    Function.Injective (fderiv ℂ (fun w : Fin (D.ex_mem_degree_sum U y + 1) → ℂ => (s + w 0) • θ (Φ (Fin.tail w))) 0)
def lie_hypotheses_imply_charts_automorphic_forms_approximation_2 : Prop := Lie.main_structural_properties → Lie.gaussian_integral_decomposition → F.gram_matrix_determinant → basis_change_with_height_control → stratification_existence → holomorphic_chart_existence

def ackermann_growth_bounds_3 : Prop := ∀ D : flatness_data, (∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, 1 ≤ C * quadratic_form_entry D y * (1 + ‖y‖) ^ k) ∧ ∀ Γ ≤ D.tag_of 1,
  automorphic_forms.T_structure.automorphic_data_axioms D.X (fun γ : Γ => H_det_one γ.1) (fun γ => D.twisted_determinant (integer_matrix_cocycle D γ.1)) (fun y => √(quadratic_form_entry D y)) fun y => 1 + ‖y‖
def growth_bound_implies_main_condition : Prop := F.theta_abelian_variety_heights → height_growth_analytic.master_hypothesis → basis_change_with_height_control → ackermann_growth_bounds_3
def eval_exponential_tensor (D : flatness_data) (Γ : Subgroup (gl_int D.n)) (k : ℕ) (h : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) : ℂ :=
  ∑' γ : Γ, h (H_det_one γ.1 y) / D.twisted_determinant (integer_matrix_cocycle D γ.1) y ^ k
def lattice_existence_bound_dim2 : Prop := ∀ D : flatness_data, ∀ Γ ≤ D.tag_of 1, (∀ h ∈ D.tempered_analytic_functions, ∀ᶠ k in Filter.atTop, eval_exponential_tensor D Γ k h ∈ D.tempered_analytic_functions ∧
    arithmetic_geometry_heights D Γ k (eval_exponential_tensor D Γ k h) ∧ bounded_by_m D k (eval_exponential_tensor D Γ k h) ∧
      ∀ y ∈ D.X, Summable fun γ : Γ => h (H_det_one γ.1 y) / D.twisted_determinant (integer_matrix_cocycle D γ.1) y ^ k) ∧
  ∀ p ∈ D.X, ∃ Q ∈ D.tempered_analytic_functions, ∃ e : ℕ, 0 < e ∧ ∀ h ∈ D.tempered_analytic_functions, h * Q ∈ D.tempered_analytic_functions ∧
    (h p ≠ 0 → ∀ᶠ m in Filter.atTop, eval_exponential_tensor D Γ (e * m) (h * Q) p ≠ 0)
def convergence_implies_main_condition : Prop := F.theta_abelian_variety_heights → stratification_existence → automorphic_function_algebra → ackermann_growth_bounds_3 → lattice_existence_bound_dim2
def function_space_separation_property : Prop := ∀ D : flatness_data, ∀ Γ ≤ D.tag_of 1, monomial_power_basis D Γ ⊆ D.tempered_analytic_functions ∧
  (∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (monomial_power_basis D Γ) W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions W ∧ orbit_action Γ W = W) ∧
  ∀ y ∈ D.X, ∀ T ⊆ D.X, T.Finite → y ∉ orbit_action Γ T → ∃ f ∈ monomial_power_basis D Γ, f y ≠ 0 ∧ ∀ t ∈ T, f t = 0
def separation_implies_main_condition : Prop := F.theta_abelian_variety_heights → stratification_existence → automorphic_function_algebra → ackermann_growth_bounds_3 → function_space_separation_property
def separation_implies : Prop := F.theta_abelian_variety_heights → function_space_separation_property → zero_set_volume_bound
def dense_implies_nonempty_extension : Prop := ∀ D : flatness_data, ∀ Γ ≤ D.tag_of 1, ∀ W, ring_like_structure_on_relation D.L D.y₀ Γ W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (monomial_power_basis D Γ) W
def local_global_equivalence_theorem : Prop := F.theta_abelian_variety_heights → basis_change_with_height_control → automorphic_function_algebra → dense_implies_nonempty_extension

def hypothesis_b_height_bound_dynamical_systems : Prop := induction_on_multiples_of_three fun D M _ _ θ 𝒯 => ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ y ∈ D.X,
  ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖ → y ∈ orbit_action (D.tag_of M) K
def assumption_chain_two : Prop := stratification_existence → hypothesis_b_height_bound_dynamical_systems
def neighborhood_growth_bound : Prop := def_inductive_property_over_bases fun D _ _ _ θ => ∀ U y, D.compatible_tau_lie U y → finite_gen_and_algebraic_trivial (count_ones (fun _ => 1) θ (D.shifted_set U y)) (D.ex_mem_degree_sum U y + 1)
def neighborhood_bound_from_multiple_hypotheses : Prop := matrix_quadratic_form_bounds.F.threshold_at_least_one_diophantine_approximation → matrix_quadratic_form_bounds.F.subharmonic_constancy → matrix_quadratic_form_bounds.F.dimension_equals_height → F.gram_matrix_determinant → master_axioms → neighborhood_growth_bound
def zilber_pink_proof : Prop := def_inductive_property_over_bases fun D M κ _ θ => ∀ k b Λ, ∀ u ∈ D.tempered_analytic_functions, weight_data D M θ k → bounded_torsion_finiteness D M Λ → arithmetic_geometry_heights D Λ (k * b) u →
  ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧ ∀ s : ℂ, ∀ y ∈ D.X, (P.map (eval (s • θ y))).eval (s ^ b * u y) = 0
def polynomial_annihilation_theorem : Prop := F.theta_abelian_variety_heights → automorphic_function_algebra → ackermann_growth_bounds_3 → zilber_pink_proof
def prime_ideal_root_transfer : Prop := ∀ (κ : Type) [Fintype κ] (S : Set (κ ⊕ Unit → ℂ)) (n : ℕ) (P : Polynomial (MvPolynomial κ ℂ)),
  (vanishingIdeal ℂ S).IsPrime → P.Monic → (∀ x ∈ S, (P.map (eval (x ∘ Sum.inl))).eval (x (.inr ())) = 0) →
    finite_gen_and_algebraic_trivial ((· ∘ Sum.inl) '' S) n → finite_gen_and_algebraic_trivial S n
def lattice_scaling_bound_dim2 : Prop := ∀ D : flatness_data, (∀ M, 0 < M → bounded_torsion_finiteness D 1 (D.tag_of M)) ∧ ∀ Γ, galois_scheme_definitions D.L D.y₀ Γ → Γ ≤ D.tag_of 1 ∧
  ∃ Λ ≤ Γ, bounded_torsion_finiteness D 1 Λ ∧ bounded_torsion_finiteness D 3 Λ ∧ ∀ γ ∈ D.tag_of 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
def f_conly_implies_diophantine_condition_automorphic_forms_approximation : Prop := F.theta_abelian_variety_heights → lattice_scaling_bound_dim2
def finite_dominating_set : Prop := induction_on_multiples_of_three fun D M _ _ θ 𝒯 => ∀ k b Λ U y, ∀ u ∈ D.tempered_analytic_functions, weight_data D M θ k → bounded_torsion_finiteness D M Λ → arithmetic_geometry_heights D Λ (k * b) u → D.compatible_tau_lie U y →
  let A := count_ones (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) (D.shifted_set U y)
  ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), x ∘ Sum.inl ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) → x ∈ A
def main_implication_chain_automorphic_forms_approximation : Prop := matrix_quadratic_form_bounds.analytic_zariski_dense_extension → F.theta_abelian_variety_heights → F.gram_matrix_determinant → F.galois_gl_finite_fiber → F.axiom_compact_finiteness → lattice_scaling_bound_dim2 → stratification_existence → automorphic_function_algebra → ackermann_growth_bounds_3 → holomorphic_chart_existence → hypothesis_b_height_bound_dynamical_systems → neighborhood_growth_bound → zilber_pink_proof → prime_ideal_root_transfer → finite_dominating_set
def subgroup_bound_via_pairing : Prop := def_inductive_property_over_bases fun D M _ _ _ => ∀ Λ U y, bounded_torsion_finiteness D M Λ → D.compatible_tau_lie U y →
  matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (monomial_power_basis D Λ) (orbit_action Λ (D.shifted_set U y))
def hypotheses_implies_subgroup_bound : Prop := F.theta_abelian_variety_heights → F.gram_matrix_determinant → ackermann_growth_bounds_3 → function_space_separation_property → finite_dominating_set → subgroup_bound_via_pairing
def subgroup_order_bound : Prop := ∀ (n : ℕ) (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ matrix_factorization_consequence L →
  galois_scheme_definitions L J₀ Γ → soundness_predicate L J₀ Γ
def main_conclusion_conjunction : Prop := matrix_quadratic_form_bounds.F.height_bound_implications → matrix_quadratic_form_bounds.F.axiomatization_bundle → matrix_quadratic_form_bounds.F.group_action_dimension_transfer_irreducible_component_dimension_3 → matrix_quadratic_form_bounds.F.dimension_equals_height → matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms → F.theta_abelian_variety_heights → F.gram_matrix_determinant → F.axiom_equivariance → master_axioms → zero_set_volume_bound → lattice_scaling_bound_dim2 → automorphic_function_algebra →
  function_space_separation_property → dense_implies_nonempty_extension → subgroup_bound_via_pairing → (base_transfer_along_lift → subgroup_order_bound) ∧ siegel_parabolic_covering

end almost_complex_lattice_automorphic.valuation_compatible_data
