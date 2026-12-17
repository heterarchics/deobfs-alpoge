import Mathlib
import Proofs.analytic_ode_continuation
import Proofs.bounded_homogeneous_matrix_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {g : ℕ}
def positive_definite_endomorphism (τ : valuation_ring_structure g) (y : dimension_type g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((fun j => (n j : ℂ) - y (.inr j)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) - y (.inr j)) / 2 +
    (fun j => (n j : ℂ) - y (.inr j)) ⬝ᵥ (fun j => y (.inl j)) + (fun j => y (.inr j)) ⬝ᵥ (fun j => y (.inl j)) / 2)
def base_scale_factor (τ : valuation_ring_structure g) (y : dimension_type g → ℂ) : ℂ := ∑' n, positive_definite_endomorphism τ y n
def tau_shifted_sum (τ : valuation_ring_structure g) (y : dimension_type g → ℂ) (j : Fin g) : ℂ := ∑' n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * positive_definite_endomorphism τ y n
def poly_bound_inductive (v : upper_triangle_function g) (X : ℝ) : Prop :=
  (∀ p, ‖v p‖ ≤ X) ∧ ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ X * (m ⬝ᵥ (sym v).map im *ᵥ m)
def modular_growth_bound (F : upper_triangle_function g → ℂ) : Prop := AnalyticOnNhd ℂ F (transcendence_flatness_framework g) ∧
  ∃ (C : ℝ) (n : ℕ), ∀ v ∈ transcendence_flatness_framework g, ∀ X : ℝ, 1 ≤ X → poly_bound_inductive v X → ‖F v‖ ≤ C * X ^ n
def product_finite_type (M : ℕ) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) : Set (upper_triangle_function g) :=
  {v ∈ transcendence_flatness_framework g | rational_theta_series M (sym v) c₀ ≠ 0 ∧ chi_extended M T (sym v) ≠ 0}
def coordinate_function_symmetric_matrix_foundation (M : ℕ) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) (v : upper_triangle_function g) (j : Option (extended_index_type_sieve_bilinear_intersection_axioms g M)) : ℂ :=
  j.elim (rational_theta_series M (sym v) c₀ ^ 4 ^ g / chi_extended M T (sym v)) (boltzmann_factor M c₀ (sym v))
def chart_data_spec {M : ℕ} (U : proper_analytic_action_data g (Option (extended_index_type_sieve_bilinear_intersection_axioms g M))) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) : Prop :=
  U.Γ = stab_u g M ∧ U.Ω = product_finite_type M c₀ T ∧ U.x = coordinate_function_symmetric_matrix_foundation M c₀ T
variable {m : Type} [Fintype m]
structure analytic_subalgebra_conditions (U : proper_analytic_action_data g m) (f : finset_inr_univ g → m) (𝓜 : Subalgebra ℂ (upper_triangle_function g → ℂ)) : Prop where
  and_of_pred : ∀ φ ∈ 𝓜, AnalyticOnNhd ℂ φ U.Ω
  shift_deriv : ∀ φ ∈ 𝓜, ∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓜
  co : ∀ p, (fun v => v p) ∈ 𝓜 ∧ (fun v => U.x v (f p)) ∈ 𝓜
  alg : ∀ φ ∈ 𝓜, (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (extend_action γ v) = φ v) → algebraic_dependence_symmetric_matrix_foundation U.Ω (fun v p => U.x v (f p)) φ
  etale_nonvanishing_coefficient : ∀ j, algebraic_dependence_symmetric_matrix_foundation U.Ω (fun v p => U.x v (f p)) fun v => U.x v j
structure field_structure_def (U : proper_analytic_action_data g m) (𝓜 : Subalgebra ℂ (upper_triangle_function g → ℂ)) (v1 : upper_triangle_function g) (X : finset_inr_univ g → upper_triangle_function g → upper_triangle_function g)
    (G : upper_triangle_function g → real_matrix g ℂ) : Prop where
  scalar_multiple_in_eigenspace : ∀ p q, (fun v => X p v q) ∈ 𝓜
  field_structure_def_2 : ∀ i j, (fun v => G v i j) ∈ 𝓜
  equivariant_frame : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (extend_action γ) v (X p v) = X p (extend_action γ v)
  r_equivariance_under_sl2z : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, G (extend_action γ v) = ε • (gamma_matrix_over_ring ℂ γ * G v)
  flag : ∀ v ∈ U.Ω, (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂
  ind : LinearIndependent ℂ fun p => X p v1
  det : (G v1).det ≠ 0
end

def analytic_sum_exp_series : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (ι : Type) (c : ι → ℂ) (ℓ : ι → E →L[ℂ] ℂ)
  (v : E) (r : ℝ), 0 < r → Summable (fun n => ‖c n‖ * Real.exp ((ℓ n v).re + r * ‖ℓ n‖)) →
    AnalyticAt ℂ (fun y => ∑' n, c n * exp (ℓ n y)) v ∧
    ∀ z, HasSum (fun n => c n * ℓ n z * exp (ℓ n v)) (fderiv ℂ (fun y => ∑' n, c n * exp (ℓ n y)) v z)
def theta_analyticity_and_derivative : Prop := ∀ g : ℕ, (∀ (τ : valuation_ring_structure g) (y : dimension_type g → ℚ), coefficient_true_branch τ y = base_scale_factor τ fun i => (y i : ℂ)) ∧
  ∀ v ∈ transcendence_flatness_framework g, ∀ y : dimension_type g → ℂ, AnalyticAt ℂ (fun p : upper_triangle_function g × (dimension_type g → ℂ) => base_scale_factor (sym p.1) p.2) (v, y) ∧
    (∀ j, AnalyticAt ℂ (fun p : upper_triangle_function g × (dimension_type g → ℂ) => tau_shifted_sum (sym p.1) p.2 j) (v, y)) ∧
    (∀ η, fderiv ℂ (base_scale_factor (sym v)) y η = -(2 * Real.pi * I) * (η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ
      (fromRows (sym v) (1 : valuation_ring_structure g) *ᵥ tau_shifted_sum (sym v) y + (base_scale_factor (sym v) y / 2) • y))) ∧
    ∀ t : Fin g → ℂ, ∃ κ : ℂ, κ ≠ 0 ∧
      tau_shifted_sum (sym v) (y + fromRows (sym v) (1 : valuation_ring_structure g) *ᵥ t) = κ • (tau_shifted_sum (sym v) y - base_scale_factor (sym v) y • t)
def implies_theta_analyticity : Prop := analytic_sum_exp_series → theta_analyticity_and_derivative
def rational_point_modular_growth : Prop := ∀ (g : ℕ) (y : dimension_type g → ℚ), modular_growth_bound (fun v : upper_triangle_function g => coefficient_true_branch (sym v) y) ∧
  ∀ j, modular_growth_bound fun v : upper_triangle_function g => tau_shifted_sum (sym v) (fun i => (y i : ℂ)) j
def implies_rational_modular_growth : Prop := theta_analyticity_and_derivative → rational_point_modular_growth
def analytic_rational_vanishing : Prop := ∀ (ι : Type) [Fintype ι] (f : (ι → ℂ) → ℂ), AnalyticOnNhd ℂ f Set.univ →
  (∀ y : ι → ℚ, f (fun i => (y i : ℂ)) = 0) → ∀ y, f y = 0
def modular_growth_subalgebra : Prop := ∀ g : ℕ, ∃ 𝓗 : Subalgebra ℂ (upper_triangle_function g → ℂ), (∀ F, F ∈ 𝓗 ↔ modular_growth_bound F) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧
  ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗
def implies_modular_growth_subalgebra : Prop := strip_domain_existence → modular_growth_subalgebra
def bounded_growth_and_height_bound : Prop := ∀ g : ℕ, (∀ γ : multiplicative_submultiplicative g, ∃ C : ℝ, ∀ v ∈ transcendence_flatness_framework g, ∀ X : ℝ, 1 ≤ X → poly_bound_inductive v X → poly_bound_inductive (extend_action γ v) (C * X ^ 6)) ∧
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ τ : valuation_ring_structure g, hermite_reduction_conditions c τ → poly_bound_inductive (main_result_3_2 τ) (C * (1 + sum_of_diagonal_imaginary_parts τ))
def growth_height_from_hypotheses : Prop := s_unit_equation_bound → strip_domain_existence → bounded_growth_and_height_bound
def commutator_relation_e_d : Prop := ∀ (g L : ℕ) (τ : valuation_ring_structure g) (y k : dimension_type g → ℤ), 0 < L →
  base_scale_factor τ (fun i => (y i : ℂ) / L + 2 * L * k i) = base_scale_factor τ (fun i => (y i : ℂ) / L) ∧
  tau_shifted_sum τ (fun i => (y i : ℂ) / L + 2 * L * k i) = tau_shifted_sum τ fun i => (y i : ℂ) / L
def commutator_relation_h_d : Prop := ∀ (g : ℕ) (γ : multiplicative_submultiplicative g), approx_mod_integer 4 γ.1 1 → ∀ v ∈ transcendence_flatness_framework g, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y : dimension_type g → ℂ,
  base_scale_factor (sym v) y = κ * base_scale_factor (sym (extend_action γ v)) (gamma_matrix_over_ring ℂ γ *ᵥ y) ∧
  den γ.1 (sym v) *ᵥ tau_shifted_sum (sym v) y = κ • tau_shifted_sum (sym (extend_action γ v)) (gamma_matrix_over_ring ℂ γ *ᵥ y)
def proportional_forms_from_hypotheses : Prop := automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds → s_unit_equation_bound → group_action_analytic_cocycle → theta_analyticity_and_derivative → analytic_rational_vanishing → commutator_relation_h_d
def commutator_relation_f_d : Prop := ∀ g : ℕ, ∀ v ∈ transcendence_flatness_framework g, (∃ y, coefficient_true_branch (sym v) y ≠ 0) →
  ∃ y : Fin g → dimension_type g → ℚ, (of fun j a => tau_shifted_sum (sym v) (fun i => (y a i : ℂ)) j).det ≠ 0
def nondegenerate_matrix_from_hypotheses_symmetric_matrix_foundation_2 : Prop := theta_analyticity_and_derivative → analytic_rational_vanishing → commutator_relation_f_d
def matrix_det_equals_24_times_scalar : Prop := ∀ (g : ℕ) (y₀ : dimension_type g → ℚ), ∀ v1 ∈ transcendence_flatness_framework g, coefficient_true_branch (sym v1) y₀ ≠ 0 → ∃ (L₁ : ℕ) (W : upper_triangle_function g → valuation_ring_structure g), 0 < L₁ ∧
  (∀ i j, modular_growth_bound fun v => W v i j) ∧ (W v1).det ≠ 0 ∧ ∀ γ : multiplicative_submultiplicative g, approx_mod_integer (2 * L₁) γ.1 1 ∨ approx_mod_integer (2 * L₁) γ.1 (-1) →
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ transcendence_flatness_framework g,
      coefficient_true_branch (sym v) y₀ • W (extend_action γ v) = (ε * coefficient_true_branch (sym (extend_action γ v)) y₀) • (den γ.1 (sym v) * W v)
def equivariant_matrix_from_hypotheses : Prop := theta_analyticity_and_derivative → rational_point_modular_growth → commutator_relation_e_d → commutator_relation_h_d → commutator_relation_f_d → matrix_det_equals_24_times_scalar
def determinant_power_identity_symmetric_matrix_foundation : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∃ n : ℕ, 0 < n ∧ ∀ γ ∈ stab_u g M, ∀ τ ∈ symm_implies g, ∀ c,
  rational_theta_series M (H_det_one γ.1 τ) c ^ (2 * n) = (den γ.1 τ).det ^ n * rational_theta_series M τ c ^ (2 * n)
def determinant_identity_from_hypothesis_symmetric_matrix_foundation_3 : Prop := matrix_quadratic_form_bounds.index_type_option → determinant_power_identity_symmetric_matrix_foundation
def limit_height_properties : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ c₀, ∀ v ∈ transcendence_flatness_framework g, rational_theta_series M (sym v) c₀ ≠ 0 → ∃ f : finset_inr_univ g → extended_index_type_sieve_bilinear_intersection_axioms g M,
  Function.Injective (fderiv ℂ (fun y p => boltzmann_factor M c₀ (sym y) (f p)) v)
def injective_fderiv_from_hypotheses_symmetric_matrix_foundation_2 : Prop := s_unit_equation_bound → rational_point_modular_growth → limit_height_properties
def int_2x2_matrix : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∃ U : proper_analytic_action_data g (Option (extended_index_type_sieve_bilinear_intersection_axioms g M)), chart_data_spec U c₀ T
def lifting_from_hypotheses_symmetric_matrix_foundation_3 : Prop := matrix_quadratic_form_bounds.index_type_option → hypothesis_b_height_bound_dynamical_systems → s_unit_equation_bound → group_action_analytic_cocycle → strip_domain_existence → rational_point_modular_growth → limit_height_properties → int_2x2_matrix
def gluing_property : Prop := ∀ g, ∀ τ ∈ symm_implies g, ∃ 𝔩 : Lie g, compatible_tau_lie 𝔩 τ ∧ shifted_set 𝔩 τ = symm_implies g ∧ ex_mem_degree_sum 𝔩 τ ≤ Fintype.card (finset_inr_univ g)
def main_hypotheses_a_implies_conclusion_a : Prop := galois_sum_bound → s_unit_equation_bound → uniform_nonvanishing_bound_abc_approximation_bounds_2 → linear_map_preserves_structures → real_submodule_complex_dim_bound → gluing_property
def valuation_integral_closure_convergence : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ (b : ℕ) (u : valuation_ring_structure g → ℂ) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (f : finset_inr_univ g → extended_index_type_sieve_bilinear_intersection_axioms g M), bounded_homogeneous_function_structure M b u →
  algebraic_dependence_symmetric_matrix_foundation {v ∈ transcendence_flatness_framework g | rational_theta_series M (sym v) c₀ ≠ 0} (fun v p => boltzmann_factor M c₀ (sym v) (f p)) fun v => u (sym v) / rational_theta_series M (sym v) c₀ ^ b
def hypotheses_b_implies_divisibility_condition : Prop := matrix_quadratic_form_bounds.index_type_option → holomorphic_approximation → gluing_property → valuation_integral_closure_convergence
def transfer_structure_and_integral_closure : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ T ∈ 𝒯, ∀ (k : ℕ) (F : upper_triangle_function g → ℂ), modular_growth_bound F →
  (∀ γ ∈ stab_u g M, ∀ v ∈ transcendence_flatness_framework g, ∀ s : ℂ, rational_theta_series M (sym (extend_action γ v)) = s • rational_theta_series M (sym v) → chi_extended M T (sym v) ≠ 0 →
    F (extend_action γ v) = s ^ k * F v) → bounded_homogeneous_function_structure M (k + 4 ^ g) fun τ => chi_extended M T τ * F (main_result_3_2 τ)
def hypotheses_c_implies_eigenvalue_scaling : Prop := matrix_quadratic_form_bounds.index_type_option → s_unit_equation_bound → group_action_analytic_cocycle → bounded_growth_and_height_bound → transfer_structure_and_integral_closure
def function_class_existence : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∀ U : proper_analytic_action_data g (Option (extended_index_type_sieve_bilinear_intersection_axioms g M)), chart_data_spec U c₀ T →
  ∀ f : finset_inr_univ g → extended_index_type_sieve_bilinear_intersection_axioms g M, ∃ 𝓜, analytic_subalgebra_conditions U (fun p => some (f p)) 𝓜 ∧ (∀ F, modular_growth_bound F → F ∈ 𝓜) ∧
    (fun v => (rational_theta_series M (sym v) c₀)⁻¹) ∈ 𝓜
def hypotheses_d_implies_function_class_existence : Prop := matrix_quadratic_form_bounds.index_type_option → s_unit_equation_bound → theta_nonvanishing_bound → rational_point_modular_growth → modular_growth_subalgebra → valuation_integral_closure_convergence → transfer_structure_and_integral_closure → function_class_existence
def fderiv_denominator_identity : Prop := ∀ (g : ℕ) (γ : multiplicative_submultiplicative g) (v z : upper_triangle_function g), (den γ.1 (sym v)).det ≠ 0 →
  (den γ.1 (sym v))ᵀ * sym (fderiv ℂ (extend_action γ) v z) * den γ.1 (sym v) = sym z
def hypotheses_e_implies_fderiv_identity : Prop := subfield_containment_prop → group_action_analytic_cocycle → fderiv_denominator_identity
def existence_of_X_G : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : proper_analytic_action_data g m) (f : finset_inr_univ g → m) 𝓜, analytic_subalgebra_conditions U f 𝓜 → ∀ v1 ∈ U.Ω,
  ∀ (W : upper_triangle_function g → valuation_ring_structure g) (ι : upper_triangle_function g → ℂ) (n : ℕ), 0 < n → (∀ i j, (fun v => W v i j) ∈ 𝓜) → ι ∈ 𝓜 →
    (W v1).det ≠ 0 → ι v1 ≠ 0 → (∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (extend_action γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (extend_action γ v) * (den γ.1 (sym v)).det ^ n = ι v) →
    ∃ X G, field_structure_def U 𝓜 v1 X G
def hypotheses_f_implies_existence_of_X_G : Prop := subfield_containment_prop → s_unit_equation_bound → group_action_analytic_cocycle → fderiv_denominator_identity → existence_of_X_G
def uniqueness_of_chart : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : proper_analytic_action_data g m) (f : finset_inr_univ g → m) 𝓜, analytic_subalgebra_conditions U f 𝓜 → ∀ v1 ∈ U.Ω,
  Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1) → ∀ X G, field_structure_def U 𝓜 v1 X G →
    ∃ C : analytic_connection_data U v1, C.f = f ∧ C.tower_fixed_subgroup = G ∧ C.μ = 1
def hypotheses_g_implies_uniqueness_of_chart : Prop := subfield_containment_prop → group_action_analytic_cocycle → theta_nonvanishing_bound → uniqueness_of_chart
def local_chart_construction : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ c₀, ∀ v1 ∈ transcendence_flatness_framework g, rational_theta_series M (sym v1) c₀ ≠ 0 →
  ∃ (L : ℕ) (U : proper_analytic_action_data g (Option (extended_index_type_sieve_bilinear_intersection_axioms g L))) (C : analytic_connection_data U v1) (f : finset_inr_univ g → extended_index_type_sieve_bilinear_intersection_axioms g M), U.Ω ⊆ transcendence_flatness_framework g ∧
    ∀ v p, U.x v (C.f p) = boltzmann_factor M c₀ (sym v) (f p)
def hypotheses_h_implies_local_chart_const : Prop := forall_g_exists_base → s_unit_equation_bound → group_action_analytic_cocycle → matrix_det_equals_24_times_scalar → determinant_power_identity_symmetric_matrix_foundation → int_2x2_matrix → limit_height_properties → function_class_existence → existence_of_X_G → uniqueness_of_chart → local_chart_construction
def main_theorem_hypothesis_conjunction : Prop := forall_g_exists_base → s_unit_equation_bound → lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2 → approximation_hypotheses_valuation_definitions → local_chart_construction → main_rank_bound_statement → matrix_quadratic_form_bounds.good_uniformization_hypotheses

theorem large_conjunction_conclusion (implies_4 : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) (fin_prod_embedding : forall_g_exists_base) (a2 : matrix_quadratic_form_bounds.index_type_option) (a7 : holomorphic_approximation) (loc : hypothesis_b_height_bound_dynamical_systems) (u1 : subfield_containment_prop) (aeval_ring_hom_transcendence_composite_result : galois_sum_bound) (j_cusp_form_discriminant_decay : s_unit_equation_bound)
    (prove_group_action_analyticity : group_action_analytic_cocycle) (h_main_implication : strip_domain_existence) (nonvanishing_bound_abc : uniform_nonvanishing_bound_abc_approximation_bounds_2) (preserves_structure_2 : linear_map_preserves_structures) (dim_bound_implication_2 : real_submodule_complex_dim_bound) (n0 : theta_nonvanishing_bound) (analytic_exp_series : analytic_sum_exp_series) (implies_theta_analyticity_2 : implies_theta_analyticity) (rational_modular_growth : implies_rational_modular_growth)
    (analytic_rat_vanishing : analytic_rational_vanishing) (implies_modular_growth : implies_modular_growth_subalgebra) (height_bound_4 : growth_height_from_hypotheses) (commutator_e_d : commutator_relation_e_d) (proportional_forms : proportional_forms_from_hypotheses) (nondeg_matrix : nondegenerate_matrix_from_hypotheses_symmetric_matrix_foundation_2) (h_equivariant_matrix : equivariant_matrix_from_hypotheses)
    (det_identity_hypothesis : determinant_identity_from_hypothesis_symmetric_matrix_foundation_3) (implication_chain_14 : injective_fderiv_from_hypotheses_symmetric_matrix_foundation_2) (rho_inv_mul_eq_one : lifting_from_hypotheses_symmetric_matrix_foundation_3) (full : main_hypotheses_a_implies_conclusion_a) (galois_division_valuation : hypotheses_b_implies_divisibility_condition) (transfer_integral_closure : hypotheses_c_implies_eigenvalue_scaling) (stabilizer_axioms : hypotheses_d_implies_function_class_existence)
    (group_action_hyp : hypotheses_e_implies_fderiv_identity) (h_impl_chain_3 : hypotheses_f_implies_existence_of_X_G) (hypothesis_ref_2 : hypotheses_g_implies_uniqueness_of_chart) (conn : hypotheses_h_implies_local_chart_const) : local_chart_construction ∧ int_2x2_matrix ∧ rational_point_modular_growth :=
  have b := implies_theta_analyticity_2 analytic_exp_series
  have c := rational_modular_growth b
  have h_mem_lattice_4 := rho_inv_mul_eq_one a2 loc j_cusp_form_discriminant_decay prove_group_action_analyticity h_main_implication c (implication_chain_14 j_cusp_form_discriminant_decay c)
  ⟨conn fin_prod_embedding j_cusp_form_discriminant_decay prove_group_action_analyticity (h_equivariant_matrix b c commutator_e_d (proportional_forms implies_4 j_cusp_form_discriminant_decay prove_group_action_analyticity b analytic_rat_vanishing) (nondeg_matrix b analytic_rat_vanishing)) (det_identity_hypothesis a2) h_mem_lattice_4 (implication_chain_14 j_cusp_form_discriminant_decay c)
    (stabilizer_axioms a2 j_cusp_form_discriminant_decay n0 c (implies_modular_growth h_main_implication) (galois_division_valuation a2 a7 (full aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay nonvanishing_bound_abc preserves_structure_2 dim_bound_implication_2)) (transfer_integral_closure a2 j_cusp_form_discriminant_decay prove_group_action_analyticity (height_bound_4 j_cusp_form_discriminant_decay h_main_implication)))
    (h_impl_chain_3 u1 j_cusp_form_discriminant_decay prove_group_action_analyticity (group_action_hyp u1 prove_group_action_analyticity)) (hypothesis_ref_2 u1 prove_group_action_analyticity n0), h_mem_lattice_4, c⟩
end matrix_quadratic_form_bounds.good_uniformization_hypotheses
