import Mathlib
import Proofs.cocycle_fixed_point_data
import Proofs.lie_module_prime_filter
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {g r : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure lifted_set_structure (h : MvPolynomial d ℂ) (S : Set (product_formula_admissible (g + r) d e)) (Γ : Subgroup (multiplicative_submultiplicative (g + r))) : Prop where
  val_compatibility : good_set_conditions h S Γ
  conn : IsConnected S
  h_fixes_low_vectors : ∀ γ ∈ Γ, fixes_low_vectors γ
  mem : ∀ p ∈ S, sym p.2.1 ∈ extended_siegel_domain g r
  grow_function : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ upper_half_plane_abc_analytic_foundation, ∀ i j, |(d_tau_bound_inequality (sym (β u).2.1) i j).im| ≤ C * (1 + u.im)
def lifted_set_compatibility {h : MvPolynomial d ℂ} {S : Set (product_formula_admissible (g + r) d e)} {Γ : Subgroup (multiplicative_submultiplicative (g + r))} (X : extended_data_structure h S Γ g r) : Prop :=
  (∀ x, X.pr x = main_result_3_2 (moment_matrix (sym x)) ∧ X.v x = second_projection_is_family (sym x) ∧ X.s₁ x = (d_tau_bound_inequality (sym x)).map re ∧ X.s₂ x = (d_tau_bound_inequality (sym x)).map im) ∧
  ∀ γ : Γ, (X.π γ).1 = submatrix_top_left_sum_type γ.1.1 ∧ int_to_rat_matrix γ.1.1 = exp_image (gamma_matrix_over_ring ℚ (X.π γ)) (X.b γ) (X.c γ)
def lie_algebra_span_condition (Γ : Subgroup (multiplicative_submultiplicative (g + r))) (A : real_matrix (g + r) ℚ) : Prop := ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → multiplicative_submultiplicative (g + r)),
  (∀ i, γ i ∈ Γ) ∧ ∀ Y, is_block_upper_triangular Y → A * Y - Y * A = ∑ i, c i • (int_to_rat_matrix (γ i).1 * Y * int_to_rat_matrix (γ i)⁻¹.1 - Y)
structure good_period_domain_structure (B : Set (valuation_ring_structure (g + r))) (Γ : Subgroup (multiplicative_submultiplicative (g + r))) (𝔩 : Lie (g + r)) (𝔫 : Lie g) : Prop where
  nilpotent_ideal_membership : ∀ T ∈ B, theta_series_lie_algebra.compatible_tau_lie 𝔩 T ∧ B ⊆ theta_series_lie_algebra.shifted_set 𝔩 T ∧ stewart_theorem_identity 𝔫 (moment_matrix T) ∧ ∀ T' ∈ B, moment_matrix T' ∈ matrix_quadratic_form_bounds.shifted_set 𝔫 (moment_matrix T)
  span : ∀ A ∈ 𝔩, lie_algebra_span_condition Γ A
  shape : ∃ (v₀ : index_type_full_coefficient_valuation_bounds g r ℚ) (s₀ : degree_bound_structure r ℚ) (B₁ : Submodule ℚ (index_type_full_coefficient_valuation_bounds g r ℚ)) (L : Sub r), s₀.IsSymm ∧ derivation_on_polynomial_ring 𝔫 B₁ L ∧
    galois_descent_data_galois_descent_framework (exp_image 1 v₀ s₀) (mk false 𝔫 B₁ L) 𝔩
  residue_field_is_perfect : ∀ a ∈ 𝔫, a ∈ commutator_span (𝔫 : Set (real_matrix g ℚ))
  E_element_sum_zero : ∀ γ ∈ Γ, fixes_low_vectors γ ∧ (∀ T ∈ B, H_det_one γ.1 T ∈ B) ∧ galois_descent_data_galois_descent_framework (int_to_rat_matrix (submatrix_top_left_sum_type γ.1)) 𝔫 𝔫
  least : ∀ 𝔪 : Lie g, (∀ T ∈ B, ∀ T' ∈ B, cast_to_complex (moment_matrix T') - cast_to_complex (moment_matrix T) ∈ real_span_lie 𝔪) → 𝔫 ≤ 𝔪
def natural_params_struct {G : ℕ} (Γ : Subgroup (multiplicative_submultiplicative G)) (𝒵 : Set (real_matrix G ℂ × ℂ)) : Prop :=
  ∀ (k : ℕ) (Φ : MvPolynomial (dimension_type G × dimension_type G) ℂ), Φ.IsHomogeneous (2 * k) →
    (∀ z ∈ 𝒵, ∀ γ ∈ Γ, MvPolynomial.eval (fun x => (z.1 * gamma_matrix_over_ring ℂ γ) x.1 x.2) Φ = MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ) →
    ∀ z ∈ 𝒵, MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ =
      z.2 ^ (2 * k) * MvPolynomial.eval (fun x => (1 : real_matrix G ℂ) x.1 x.2) Φ
def eval_separating_set {n : Type} (c : (d → ℂ) → Matrix n n ℂ) (a : d → ℂ) : Prop := ∀ ψ : (d → ℂ) → ℂ, AnalyticAt ℂ ψ a →
  (∃ D ∈ 𝓝 a, algebraic_dependence_identity D ψ) → (∀ᶠ w in 𝓝 a, ∀ z, matrix_fderiv ℂ c w z = 0 → fderiv ℂ ψ w z = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a
def lie_algebra_slice_axioms_bundle (γ : real_matrix g ℂ) (𝔫 : Lie g) : Prop := (∀ z : real_matrix g ℚ, (∀ a ∈ 𝔫, z * a = a * z) → γ * theta_series_lie_algebra.toC z = theta_series_lie_algebra.toC z * γ) ∧
  ∀ a ∈ theta_series_lie_algebra.cons_bit 𝔫, γ * a * γ⁻¹ ∈ theta_series_lie_algebra.cons_bit 𝔫
def symplectic_preserving_condition (𝔫 : Lie g) (c : real_matrix (g + r) ℂ) : Prop := c ∈ symplecticGroup (Fin (g + r)) ℂ ∧
  (∀ j, c *ᵥ low ℂ g j = low ℂ g j ∨ c *ᵥ low ℂ g j = -low ℂ g j) ∧ lie_algebra_slice_axioms_bundle (submatrix_top_left_sum_type c) 𝔫
def le_pow_two (𝔫 : Lie g) (A : real_matrix (g + r) ℂ) : Prop := ∃ a v S, subring_second_projection_condition a ∧ S.IsSymm ∧ A = sum_elim_preserves_family 0 a v S ∧
  (∀ z : real_matrix g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * theta_series_lie_algebra.toC z = theta_series_lie_algebra.toC z * a) ∧ ∀ b ∈ theta_series_lie_algebra.cons_bit 𝔫, a * b - b * a ∈ theta_series_lie_algebra.cons_bit 𝔫
end

def period_map_analyticity : Prop := ∀ (g r : ℕ) (x : upper_triangle_function (g + r)), sym x ∈ extended_siegel_domain g r → AnalyticAt ℂ (fun y => main_result_3_2 (moment_matrix (sym y))) x ∧
  matrix_analytic_on ℝ (fun y => second_projection_is_family (sym y)) {x} ∧ matrix_analytic_on ℝ (fun y => (d_tau_bound_inequality (sym y)).map re) {x} ∧ matrix_analytic_on ℝ (fun y => (d_tau_bound_inequality (sym y)).map im) {x} ∧
  ∀ z, matrix_fderiv ℝ (fun y => second_projection_is_family (sym y)) x (I • z) = -(cast_to_complex (moment_matrix (sym x)) * matrix_fderiv ℝ (fun y => second_projection_is_family (sym y)) x z) ∧
    matrix_fderiv ℝ (fun y => (d_tau_bound_inequality (sym y)).map im) x (I • z) = matrix_fderiv ℝ (fun y => (d_tau_bound_inequality (sym y)).map re) x z -
      (2 : ℝ)⁻¹ • make_tuple (second_projection_is_family (sym x)) (matrix_fderiv ℝ (fun y => second_projection_is_family (sym y)) x z)
def period_map_main_implication : Prop := subfield_containment_prop → derivation_integrality → period_map_analyticity
def trace_inequality_bound_good_uniformization_hypotheses : Prop := ∀ (g r : ℕ), ∀ T ∈ symm_implies (g + r),
  trace_quadratic_form_good_uniformization_hypotheses (neg_j_times_tau (moment_matrix T)) (second_projection_is_family T) (second_projection_is_family T) ≤ -((cast_to_complex T).toBlocks₁₂).trace
def existence_of_special_element_good_uniformization_hypotheses : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (product_formula_admissible (g + r) d e)) Γ,
  lifted_set_structure h S Γ → ∃ X : extended_data_structure h S Γ g r, lifted_set_compatibility X
def main_theorem_chain_one_good_uniformization_hypotheses : Prop := inductive_hypothesis → symplectic_embedding_axioms → orbit_decomposition_axioms → group_action_analytic_cocycle → matrix_entry_growth_bound → period_map_analyticity → trace_inequality_bound_good_uniformization_hypotheses → existence_of_special_element_good_uniformization_hypotheses
def existence_of_good_structure : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (product_formula_admissible (g + r) d e)) Γ,
  lifted_set_structure h S Γ → ∃ 𝔩 𝔫, good_period_domain_structure ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫
def main_theorem_chain_two_good_uniformization_hypotheses : Prop := inductive_hypothesis → axiom_equivariance → seminorm_axioms → symplectic_embedding_axioms → orbit_decomposition_axioms → complex_conjugation_axioms → symplectic_action_axioms_theta_series_lie_algebra → stabilizer_classification_axioms → group_action_analytic_cocycle → height_bound_period → lie_subalgebra_prime_chain → main_conclusion_two → ideal_membership_and_gamma_invariance → existence_of_special_element_good_uniformization_hypotheses → tau_le_W → matrix_determinant_diophantine_approximation →
  normal_subgroup_with_representation_property → existence_of_good_structure
def minimality_of_lie_algebra : Prop := ∀ (g r : ℕ) (B : Set (valuation_ring_structure (g + r))) Γ 𝔩 𝔫, good_period_domain_structure B Γ 𝔩 𝔫 → ∀ T ∈ B, ∀ coset_elem, B ⊆ theta_series_lie_algebra.shifted_set coset_elem T → 𝔩 ≤ coset_elem
def main_theorem_chain_three : Prop := inductive_hypothesis → pade_approximation_main → axiom_equivariance → seminorm_axioms → symplectic_embedding_axioms → complex_conjugation_axioms → symplectic_action_axioms_theta_series_lie_algebra → stabilizer_classification_axioms → minimality_of_lie_algebra
def analytic_continuation_in_centralizer : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (T : valuation_ring_structure (g + r)),
  (∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (product_formula_admissible (g + r) d e)) Γ, lifted_set_structure h S Γ →
    (∃ kronecker_delta_index σ, ContinuousAt σ kronecker_delta_index ∧ ∀ᶠ w in 𝓝 kronecker_delta_index, (w, σ w) ∈ S ∧ sym (σ w).1 ∈ theta_series_lie_algebra.shifted_set 𝔩 T) →
      ∀ q ∈ S, sym q.2.1 ∈ theta_series_lie_algebra.shifted_set 𝔩 T) ∧
  ∀ (α : ℂ → upper_triangle_function (g + r)) (Δ : Set ℂ), IsPreconnected Δ → AnalyticOnNhd ℂ α Δ → (∀ u ∈ Δ, sym (α u) ∈ extended_siegel_domain g r) →
    ∀ u ∈ Δ, (∀ᶠ t in 𝓝 u, sym (α t) ∈ theta_series_lie_algebra.shifted_set 𝔩 T) → ∀ t ∈ Δ, sym (α t) ∈ theta_series_lie_algebra.shifted_set 𝔩 T
def hypothesis_chain_a_to_period_map_consequence : Prop := strip_domain_existence → lattice_fundamental_domain_bound → complex_conjugation_axioms → period_map_analyticity → analytic_continuation_in_centralizer
def analytic_sym_deriv_in_lie : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (α : ℂ → upper_triangle_function (g + r)), AnalyticAt ℂ α 0 →
  (∀ᶠ t in 𝓝 0, sym (α t) ∈ theta_series_lie_algebra.shifted_set 𝔩 (sym (α 0))) → sym (deriv α 0) ∈ lie_tangent_space 𝔩 (sym (α 0))
def hypothesis_chain_b_to_charpoly_equality : Prop := strip_domain_existence → complex_conjugation_axioms → period_map_analyticity → analytic_sym_deriv_in_lie
def unique_fixed_point_nearby : Prop := ∀ (g r : ℕ) (B : Set (valuation_ring_structure (g + r))) Γ 𝔩 𝔫, good_period_domain_structure B Γ 𝔩 𝔫 → B.Nonempty → ∀ γ ∈ Γ,
  approx_mod_integer 4 (submatrix_top_left_sum_type γ.1) 1 ∨ approx_mod_integer 4 (submatrix_top_left_sum_type γ.1) (-1) → lie_algebra_slice_axioms_bundle (submatrix_top_left_sum_type (gamma_matrix_over_ring ℂ γ)) 𝔫
def hypothesis_chain_c_to_parametric_algebraicity : Prop := inductive_hypothesis → galois_gl_finite_fiber → axiom_equivariance → matrix_quadratic_form_bounds.main_rank_bound → symplectic_embedding_axioms → orbit_decomposition_axioms → unique_fixed_point_nearby
def multivariable_analytic_lift_property : Prop := ∀ (G : ℕ) (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (S : Set (product_formula_admissible G d (dimension_type G × dimension_type G))) Γ
  (tower_fixed_subgroup : upper_triangle_function G → real_matrix G ℂ) (s : (d → ℂ) → upper_triangle_function G) (block_map : (d → ℂ) → real_matrix G ℂ) (a : d → ℂ), good_set_conditions h S Γ → IsPreconnected S →
    (∀ p ∈ S, matrix_analytic_on ℂ tower_fixed_subgroup {p.2.1} ∧ ∀ γ ∈ Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ tower_fixed_subgroup (extend_action γ p.2.1) = ε • (gamma_matrix_over_ring ℂ γ * tower_fixed_subgroup p.2.1)) →
    (∀ β, Lift h S β → ∀ i j, has_exponential_bound (fun u => tower_fixed_subgroup (β u).2.1 i j) ∧ has_exponential_bound fun u => (β u).2.2 (i, j)) →
    AnalyticAt ℂ s a → matrix_analytic_on ℂ block_map {a} → block_map a = tower_fixed_subgroup (s a) → (block_map a).det ≠ 0 →
    (∀ᶠ w in 𝓝 a, (w, s w, fun x : dimension_type G × dimension_type G => block_map w x.1 x.2) ∈ S) → eval_separating_set (fun w => block_map w * (tower_fixed_subgroup (s w))⁻¹) a →
    natural_params_struct Γ ((fun p : product_formula_admissible G d (dimension_type G × dimension_type G) => ((of fun i j => p.2.2 (i, j)) * (tower_fixed_subgroup p.2.1).adjugate, (tower_fixed_subgroup p.2.1).det)) '' S)
def multivariable_analytic_lift_hypothesis_chain : Prop := subfield_containment_prop → theta_nonvanishing_bound → lattice_fundamental_domain_bound → invariant_function_dependence → multivariable_analytic_lift_property
def subgroup_action_scalar_nonzero : Prop := ∀ (g r : ℕ) (Γ : Subgroup (multiplicative_submultiplicative (g + r))) 𝒵 (𝔫 : Lie g) τ, natural_params_struct Γ 𝒵 → matrix_quadratic_form_bounds.compatible_tau_lie 𝔫 τ →
  (∀ γ ∈ Γ, fixes_low_vectors γ ∧ lie_algebra_slice_axioms_bundle (submatrix_top_left_sum_type (gamma_matrix_over_ring ℂ γ)) 𝔫) → ∀ z ∈ 𝒵, z.2 ≠ 0 → symplectic_preserving_condition 𝔫 (z.2⁻¹ • z.1)
def lie_algebra_scalar_nonzero_hypothesis_chain : Prop := pade_approximation_main → gram_matrix_determinant → symplectic_embedding_axioms → subgroup_action_scalar_nonzero
def span_range_lie_membership : Prop := ∀ (g r : ℕ) (d : Type) [Fintype d] [DecidableEq d] (𝔫 : Lie g) (c : (d → ℂ) → real_matrix (g + r) ℂ) a,
  matrix_analytic_on ℂ c {a} → c a = 1 → (∀ᶠ w in 𝓝 a, symplectic_preserving_condition 𝔫 (c w)) → ∀ A ∈ Submodule.span ℂ (Set.range fun i => sigma_ratio c i a), le_pow_two 𝔫 A
def span_range_lie_membership_hypothesis_chain : Prop := subfield_containment_prop → derivation_integrality → seminorm_axioms → span_range_lie_membership
def eventual_degree_stabilization : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) τ (N : Submodule ℂ (index_type_full_coefficient_valuation_bounds g r ℂ)) (x : index_type_full_coefficient_valuation_bounds g r ℂ), matrix_quadratic_form_bounds.compatible_tau_lie 𝔫 τ →
  (∀ a ∈ theta_series_lie_algebra.cons_bit 𝔫, a * x ∈ N ∧ ∀ y ∈ N, a * y ∈ N) → ∃ y, x - y ∈ N ∧ ∀ a ∈ theta_series_lie_algebra.cons_bit 𝔫, a * y = 0
def fixed_point_implication : Prop := inverse_sq_list → gram_matrix_determinant → eventual_degree_stabilization
def central_element_decomposition : Prop := ∀ (g : ℕ) (𝔫 : Lie g) τ (a : real_matrix g ℂ), matrix_quadratic_form_bounds.compatible_tau_lie 𝔫 τ → subring_second_projection_condition a →
  (∀ z : real_matrix g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * theta_series_lie_algebra.toC z = theta_series_lie_algebra.toC z * a) → (∀ b ∈ theta_series_lie_algebra.cons_bit 𝔫, a * b - b * a ∈ theta_series_lie_algebra.cons_bit 𝔫) →
    ∃ ζ, a - ζ ∈ theta_series_lie_algebra.cons_bit 𝔫 ∧ subring_second_projection_condition ζ ∧ ζ * frobenius_power_apply (cast_to_complex τ) = frobenius_power_apply (cast_to_complex τ) * ζ ∧ (∀ b ∈ theta_series_lie_algebra.cons_bit 𝔫, ζ * b = b * ζ) ∧
      (∀ z, (∀ b ∈ theta_series_lie_algebra.cons_bit 𝔫, z * b = b * z) → ζ * z = z * ζ) ∧ ∀ y, (∀ b ∈ theta_series_lie_algebra.cons_bit 𝔫, b *ᵥ y = 0) → ζ *ᵥ y = 0
def central_element_decomposition_hypothesis_chain : Prop := pade_approximation_main → gram_matrix_determinant → central_element_decomposition
def evaluation_agreement_submodule : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) (B : Submodule ℚ (index_type_full_coefficient_valuation_bounds g r ℚ)) (L : Sub r) (T : valuation_ring_structure (g + r))
  (H : Submodule ℂ (real_matrix (g + r) ℂ)), derivation_on_polynomial_ring 𝔫 B L → theta_series_lie_algebra.compatible_tau_lie (mk false 𝔫 B L) T → (∀ a ∈ 𝔫, a ∈ commutator_span (𝔫 : Set (real_matrix g ℚ))) →
    submodule_is_closed_under_commutator H → (∀ A ∈ H, le_pow_two 𝔫 A) → (∀ A ∈ mk false 𝔫 B L, ∀ (V : Submodule ℂ (real_matrix (g + r) ℂ)) t a v S, subring_second_projection_condition a → S.IsSymm →
      (∀ x ∈ H, ∀ z ∈ V, x * z - z * x ∈ V) → (∀ x ∈ H, x * sum_elim_preserves_family t a v S - sum_elim_preserves_family t a v S * x ∈ V) →
      theta_series_lie_algebra.toC A * sum_elim_preserves_family t a v S - sum_elim_preserves_family t a v S * theta_series_lie_algebra.toC A ∈ V) →
    ∀ A ∈ mk false 𝔫 B L, ∃ x ∈ H, ev T (theta_series_lie_algebra.toC A) = ev T x
def evaluation_agreement_hypothesis_chain : Prop := seminorm_axioms → complex_conjugation_axioms → stabilizer_classification_axioms → eventual_degree_stabilization → central_element_decomposition → evaluation_agreement_submodule
def final_contradiction : Prop := ∀ (g r : ℕ) (B : Set (valuation_ring_structure (g + r))) Γ 𝔩 𝔫 (H : Submodule ℂ (real_matrix (g + r) ℂ)), good_period_domain_structure B Γ 𝔩 𝔫 →
  submodule_is_closed_under_commutator H → (∀ γ ∈ Γ, inner_derivation_mod H (conjugate_by_gamma_group_action_analytic_solution ℂ γ)) → (∀ A ∈ H, le_pow_two 𝔫 A) → ∀ T ∈ B, ∀ A ∈ 𝔩, ∃ x ∈ H, ev T (theta_series_lie_algebra.toC A) = ev T x
def symplectic_action_hypothesis_chain : Prop := seminorm_axioms → symplectic_embedding_axioms → complex_conjugation_axioms → symplectic_action_axioms_theta_series_lie_algebra → evaluation_agreement_submodule → final_contradiction

end theta_series_lie_algebra.good_uniformization_hypotheses
