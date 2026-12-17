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
structure lifted_set_structure (h : MvPolynomial d ℂ) (S : Set (full_point (g + r) d e)) (Γ : Subgroup (multiplicative_submultiplicative (g + r))) : Prop where
  block_to_move_alt : good_set_conditions h S Γ
  conn : IsConnected S
  h_fixes_low_vectors : ∀ γ ∈ Γ, fixes_low_vectors γ
  mem : ∀ p ∈ S, sym p.2.1 ∈ extended_siegel_domain g r
  grow_function : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ i j, |(at_5 (sym (β u).2.1) i j).im| ≤ C * (1 + u.im)
def lifted_set_compatibility {h : MvPolynomial d ℂ} {S : Set (full_point (g + r) d e)} {Γ : Subgroup (multiplicative_submultiplicative (g + r))} (X : extended_data_structure h S Γ g r) : Prop :=
  (∀ x, X.pr x = restrict_upper (delta_i (sym x)) ∧ X.v x = abs_ev (sym x) ∧ X.s₁ x = (at_5 (sym x)).map re ∧ X.s₂ x = (at_5 (sym x)).map im) ∧
  ∀ γ : Γ, (X.π γ).1 = submatrix_top_left_sum_type γ.1.1 ∧ omega_is_good γ.1.1 = six_zero_instance (coord_is_special ℚ (X.π γ)) (X.b γ) (X.c γ)
def admissible_ring_structure (Γ : Subgroup (multiplicative_submultiplicative (g + r))) (A : matrix_over (g + r) ℚ) : Prop := ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → multiplicative_submultiplicative (g + r)),
  (∀ i, γ i ∈ Γ) ∧ ∀ Y, is_block_upper_triangular Y → A * Y - Y * A = ∑ i, c i • (omega_is_good (γ i).1 * Y * omega_is_good (γ i)⁻¹.1 - Y)
structure good_period_domain_structure (B : Set (triplet_structure (g + r))) (Γ : Subgroup (multiplicative_submultiplicative (g + r))) (𝔩 : Lie (g + r)) (𝔫 : Lie g) : Prop where
  top_divides_y0 : ∀ T ∈ B, theta_series_lie_algebra.compatible_tau_lie 𝔩 T ∧ B ⊆ theta_series_lie_algebra.shifted_set 𝔩 T ∧ stewart_theorem_identity 𝔫 (delta_i T) ∧ ∀ T' ∈ B, delta_i T' ∈ matrix_quadratic_form_bounds.shifted_set 𝔫 (delta_i T)
  span : ∀ A ∈ 𝔩, admissible_ring_structure Γ A
  shape : ∃ (v₀ : is_product_function g r ℚ) (s₀ : neighborhood_structure r ℚ) (B₁ : Submodule ℚ (is_product_function g r ℚ)) (L : Sub r), s₀.IsSymm ∧ principal_element_conditions 𝔫 B₁ L ∧
    compatible_data (six_zero_instance 1 v₀ s₀) (mk false 𝔫 B₁ L) 𝔩
  lift_uniqueness_mod_p : ∀ a ∈ 𝔫, a ∈ commutator_span (𝔫 : Set (matrix_over g ℚ))
  u_range_countable : ∀ γ ∈ Γ, fixes_low_vectors γ ∧ (∀ T ∈ B, multiplicative_action_instance γ.1 T ∈ B) ∧ compatible_data (omega_is_good (submatrix_top_left_sum_type γ.1)) 𝔫 𝔫
  least : ∀ 𝔪 : Lie g, (∀ T ∈ B, ∀ T' ∈ B, cast_to_complex (delta_i T') - cast_to_complex (delta_i T) ∈ real_span_lie 𝔪) → 𝔫 ≤ 𝔪
def natural_params_struct {G : ℕ} (Γ : Subgroup (multiplicative_submultiplicative G)) (𝒵 : Set (matrix_over G ℂ × ℂ)) : Prop :=
  ∀ (k : ℕ) (Φ : MvPolynomial (topologically_generates G × topologically_generates G) ℂ), Φ.IsHomogeneous (2 * k) →
    (∀ z ∈ 𝒵, ∀ γ ∈ Γ, MvPolynomial.eval (fun x => (z.1 * coord_is_special ℂ γ) x.1 x.2) Φ = MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ) →
    ∀ z ∈ 𝒵, MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ =
      z.2 ^ (2 * k) * MvPolynomial.eval (fun x => (1 : matrix_over G ℂ) x.1 x.2) Φ
def good_subalgebra_structure {n : Type} (c : (d → ℂ) → Matrix n n ℂ) (a : d → ℂ) : Prop := ∀ ψ : (d → ℂ) → ℂ, AnalyticAt ℂ ψ a →
  (∃ D ∈ 𝓝 a, algebraic_dependence_identity D ψ) → (∀ᶠ w in 𝓝 a, ∀ z, matrix_fderiv ℂ c w z = 0 → fderiv ℂ ψ w z = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a
def symplectic_structure (γ : matrix_over g ℂ) (𝔫 : Lie g) : Prop := (∀ z : matrix_over g ℚ, (∀ a ∈ 𝔫, z * a = a * z) → γ * theta_series_lie_algebra.toC z = theta_series_lie_algebra.toC z * γ) ∧
  ∀ a ∈ theta_series_lie_algebra.cons_bit 𝔫, γ * a * γ⁻¹ ∈ theta_series_lie_algebra.cons_bit 𝔫
def symplectic_preserving_condition (𝔫 : Lie g) (c : matrix_over (g + r) ℂ) : Prop := c ∈ symplecticGroup (Fin (g + r)) ℂ ∧
  (∀ j, c *ᵥ low ℂ g j = low ℂ g j ∨ c *ᵥ low ℂ g j = -low ℂ g j) ∧ symplectic_structure (submatrix_top_left_sum_type c) 𝔫
def p_adic_field_data (𝔫 : Lie g) (A : matrix_over (g + r) ℂ) : Prop := ∃ a v S, anti_commutes_with_J a ∧ S.IsSymm ∧ A = submodule_of_sub 0 a v S ∧
  (∀ z : matrix_over g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * theta_series_lie_algebra.toC z = theta_series_lie_algebra.toC z * a) ∧ ∀ b ∈ theta_series_lie_algebra.cons_bit 𝔫, a * b - b * a ∈ theta_series_lie_algebra.cons_bit 𝔫
end

def period_map_analyticity : Prop := ∀ (g r : ℕ) (x : upper_triangle_function (g + r)), sym x ∈ extended_siegel_domain g r → AnalyticAt ℂ (fun y => restrict_upper (delta_i (sym y))) x ∧
  matrix_analytic_on ℝ (fun y => abs_ev (sym y)) {x} ∧ matrix_analytic_on ℝ (fun y => (at_5 (sym y)).map re) {x} ∧ matrix_analytic_on ℝ (fun y => (at_5 (sym y)).map im) {x} ∧
  ∀ z, matrix_fderiv ℝ (fun y => abs_ev (sym y)) x (I • z) = -(cast_to_complex (delta_i (sym x)) * matrix_fderiv ℝ (fun y => abs_ev (sym y)) x z) ∧
    matrix_fderiv ℝ (fun y => (at_5 (sym y)).map im) x (I • z) = matrix_fderiv ℝ (fun y => (at_5 (sym y)).map re) x z -
      (2 : ℝ)⁻¹ • make_tuple (abs_ev (sym x)) (matrix_fderiv ℝ (fun y => abs_ev (sym y)) x z)
def period_map_main_implication : Prop := beta_representation_prop → derivation_integrality → period_map_analyticity
def trace_inequality_bound_good_uniformization_hypotheses : Prop := ∀ (g r : ℕ), ∀ T ∈ symm_implies (g + r),
  trace_quadratic_form_good_uniformization_hypotheses (neg_j_times_tau (delta_i T)) (abs_ev T) (abs_ev T) ≤ -((cast_to_complex T).toBlocks₁₂).trace
def existence_of_special_element_good_uniformization_hypotheses : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point (g + r) d e)) Γ,
  lifted_set_structure h S Γ → ∃ X : extended_data_structure h S Γ g r, lifted_set_compatibility X
def main_theorem_chain_one_good_uniformization_hypotheses : Prop := symplectic_action_axiom → symplectic_embedding_axioms → orbit_decomposition_axioms → group_action_analytic_cocycle → matrix_entry_growth_bound → period_map_analyticity → trace_inequality_bound_good_uniformization_hypotheses → existence_of_special_element_good_uniformization_hypotheses
def existence_of_good_structure : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point (g + r) d e)) Γ,
  lifted_set_structure h S Γ → ∃ 𝔩 𝔫, good_period_domain_structure ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫
def main_theorem_chain_two_good_uniformization_hypotheses : Prop := symplectic_action_axiom → axiom_equivariance → seminorm_axioms → symplectic_embedding_axioms → orbit_decomposition_axioms → complex_conjugation_axioms → symplectic_action_axioms_theta_series_lie_algebra → stabilizer_classification_axioms → group_action_analytic_cocycle → analytic_selection_on_convex_set → lie_subalgebra_prime_chain → rational_and_real_valuation_conditions → ideal_membership_and_gamma_invariance → existence_of_special_element_good_uniformization_hypotheses → ax_schining_main → matrix_determinant_diophantine_approximation →
  hypothesis_pairwise → existence_of_good_structure
def minimality_of_lie_algebra : Prop := ∀ (g r : ℕ) (B : Set (triplet_structure (g + r))) Γ 𝔩 𝔫, good_period_domain_structure B Γ 𝔩 𝔫 → ∀ T ∈ B, ∀ coset_elem, B ⊆ theta_series_lie_algebra.shifted_set coset_elem T → 𝔩 ≤ coset_elem
def main_theorem_chain_three : Prop := symplectic_action_axiom → pade_approximation_main → axiom_equivariance → seminorm_axioms → symplectic_embedding_axioms → complex_conjugation_axioms → symplectic_action_axioms_theta_series_lie_algebra → stabilizer_classification_axioms → minimality_of_lie_algebra
def germ_existence_statement : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (T : triplet_structure (g + r)),
  (∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point (g + r) d e)) Γ, lifted_set_structure h S Γ →
    (∃ w_is_grade_zero σ, ContinuousAt σ w_is_grade_zero ∧ ∀ᶠ w in 𝓝 w_is_grade_zero, (w, σ w) ∈ S ∧ sym (σ w).1 ∈ theta_series_lie_algebra.shifted_set 𝔩 T) →
      ∀ q ∈ S, sym q.2.1 ∈ theta_series_lie_algebra.shifted_set 𝔩 T) ∧
  ∀ (α : ℂ → upper_triangle_function (g + r)) (Δ : Set ℂ), IsPreconnected Δ → AnalyticOnNhd ℂ α Δ → (∀ u ∈ Δ, sym (α u) ∈ extended_siegel_domain g r) →
    ∀ u ∈ Δ, (∀ᶠ t in 𝓝 u, sym (α t) ∈ theta_series_lie_algebra.shifted_set 𝔩 T) → ∀ t ∈ Δ, sym (α t) ∈ theta_series_lie_algebra.shifted_set 𝔩 T
def hypothesis_chain_a_to_period_map_consequence : Prop := strip_domain_existence → lattice_fundamental_domain_bound → complex_conjugation_axioms → period_map_analyticity → germ_existence_statement
def auxiliary_condition_b : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (α : ℂ → upper_triangle_function (g + r)), AnalyticAt ℂ α 0 →
  (∀ᶠ t in 𝓝 0, sym (α t) ∈ theta_series_lie_algebra.shifted_set 𝔩 (sym (α 0))) → sym (deriv α 0) ∈ idempotent_trace_decomposition 𝔩 (sym (α 0))
def hypothesis_chain_b_to_charpoly_equality : Prop := strip_domain_existence → complex_conjugation_axioms → period_map_analyticity → auxiliary_condition_b
def unique_fixed_point_nearby : Prop := ∀ (g r : ℕ) (B : Set (triplet_structure (g + r))) Γ 𝔩 𝔫, good_period_domain_structure B Γ 𝔩 𝔫 → B.Nonempty → ∀ γ ∈ Γ,
  approx_mod_integer 4 (submatrix_top_left_sum_type γ.1) 1 ∨ approx_mod_integer 4 (submatrix_top_left_sum_type γ.1) (-1) → symplectic_structure (submatrix_top_left_sum_type (coord_is_special ℂ γ)) 𝔫
def hypothesis_chain_c_to_parametric_algebraicity : Prop := symplectic_action_axiom → galois_gl_finite_fiber → axiom_equivariance → matrix_quadratic_form_bounds.main_rank_bound → symplectic_embedding_axioms → orbit_decomposition_axioms → unique_fixed_point_nearby
def multivariable_analytic_lift_property : Prop := ∀ (G : ℕ) (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (S : Set (full_point G d (topologically_generates G × topologically_generates G))) Γ
  (tower_fixed_subgroup : upper_triangle_function G → matrix_over G ℂ) (s : (d → ℂ) → upper_triangle_function G) (gl_int_to_matrix_R : (d → ℂ) → matrix_over G ℂ) (a : d → ℂ), good_set_conditions h S Γ → IsPreconnected S →
    (∀ p ∈ S, matrix_analytic_on ℂ tower_fixed_subgroup {p.2.1} ∧ ∀ γ ∈ Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ tower_fixed_subgroup (extend_action γ p.2.1) = ε • (coord_is_special ℂ γ * tower_fixed_subgroup p.2.1)) →
    (∀ β, Lift h S β → ∀ i j, has_exponential_bound (fun u => tower_fixed_subgroup (β u).2.1 i j) ∧ has_exponential_bound fun u => (β u).2.2 (i, j)) →
    AnalyticAt ℂ s a → matrix_analytic_on ℂ gl_int_to_matrix_R {a} → gl_int_to_matrix_R a = tower_fixed_subgroup (s a) → (gl_int_to_matrix_R a).det ≠ 0 →
    (∀ᶠ w in 𝓝 a, (w, s w, fun x : topologically_generates G × topologically_generates G => gl_int_to_matrix_R w x.1 x.2) ∈ S) → good_subalgebra_structure (fun w => gl_int_to_matrix_R w * (tower_fixed_subgroup (s w))⁻¹) a →
    natural_params_struct Γ ((fun p : full_point G d (topologically_generates G × topologically_generates G) => ((of fun i j => p.2.2 (i, j)) * (tower_fixed_subgroup p.2.1).adjugate, (tower_fixed_subgroup p.2.1).det)) '' S)
def multivariable_analytic_lift_hypothesis_chain : Prop := beta_representation_prop → triangular_action_conditions → lattice_fundamental_domain_bound → invariant_function_dependence → multivariable_analytic_lift_property
def subgroup_action_scalar_nonzero : Prop := ∀ (g r : ℕ) (Γ : Subgroup (multiplicative_submultiplicative (g + r))) 𝒵 (𝔫 : Lie g) τ, natural_params_struct Γ 𝒵 → matrix_quadratic_form_bounds.compatible_tau_lie 𝔫 τ →
  (∀ γ ∈ Γ, fixes_low_vectors γ ∧ symplectic_structure (submatrix_top_left_sum_type (coord_is_special ℂ γ)) 𝔫) → ∀ z ∈ 𝒵, z.2 ≠ 0 → symplectic_preserving_condition 𝔫 (z.2⁻¹ • z.1)
def lie_algebra_scalar_nonzero_hypothesis_chain : Prop := pade_approximation_main → gram_matrix_determinant → symplectic_embedding_axioms → subgroup_action_scalar_nonzero
def span_range_lie_membership : Prop := ∀ (g r : ℕ) (d : Type) [Fintype d] [DecidableEq d] (𝔫 : Lie g) (c : (d → ℂ) → matrix_over (g + r) ℂ) a,
  matrix_analytic_on ℂ c {a} → c a = 1 → (∀ᶠ w in 𝓝 a, symplectic_preserving_condition 𝔫 (c w)) → ∀ A ∈ Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i a), p_adic_field_data 𝔫 A
def span_range_lie_membership_hypothesis_chain : Prop := beta_representation_prop → derivation_integrality → seminorm_axioms → span_range_lie_membership
def step_2_commutator_property : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) τ (N : Submodule ℂ (is_product_function g r ℂ)) (x : is_product_function g r ℂ), matrix_quadratic_form_bounds.compatible_tau_lie 𝔫 τ →
  (∀ a ∈ theta_series_lie_algebra.cons_bit 𝔫, a * x ∈ N ∧ ∀ y ∈ N, a * y ∈ N) → ∃ y, x - y ∈ N ∧ ∀ a ∈ theta_series_lie_algebra.cons_bit 𝔫, a * y = 0
def fixed_point_implication : Prop := inverse_sq_list → gram_matrix_determinant → step_2_commutator_property
def central_element_decomposition : Prop := ∀ (g : ℕ) (𝔫 : Lie g) τ (a : matrix_over g ℂ), matrix_quadratic_form_bounds.compatible_tau_lie 𝔫 τ → anti_commutes_with_J a →
  (∀ z : matrix_over g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * theta_series_lie_algebra.toC z = theta_series_lie_algebra.toC z * a) → (∀ b ∈ theta_series_lie_algebra.cons_bit 𝔫, a * b - b * a ∈ theta_series_lie_algebra.cons_bit 𝔫) →
    ∃ ζ, a - ζ ∈ theta_series_lie_algebra.cons_bit 𝔫 ∧ anti_commutes_with_J ζ ∧ ζ * real_cast_bound_at_level (cast_to_complex τ) = real_cast_bound_at_level (cast_to_complex τ) * ζ ∧ (∀ b ∈ theta_series_lie_algebra.cons_bit 𝔫, ζ * b = b * ζ) ∧
      (∀ z, (∀ b ∈ theta_series_lie_algebra.cons_bit 𝔫, z * b = b * z) → ζ * z = z * ζ) ∧ ∀ y, (∀ b ∈ theta_series_lie_algebra.cons_bit 𝔫, b *ᵥ y = 0) → ζ *ᵥ y = 0
def central_element_decomposition_hypothesis_chain : Prop := pade_approximation_main → gram_matrix_determinant → central_element_decomposition
def evaluation_agreement_submodule : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) (B : Submodule ℚ (is_product_function g r ℚ)) (L : Sub r) (T : triplet_structure (g + r))
  (H : Submodule ℂ (matrix_over (g + r) ℂ)), principal_element_conditions 𝔫 B L → theta_series_lie_algebra.compatible_tau_lie (mk false 𝔫 B L) T → (∀ a ∈ 𝔫, a ∈ commutator_span (𝔫 : Set (matrix_over g ℚ))) →
    submodule_is_closed_under_commutator H → (∀ A ∈ H, p_adic_field_data 𝔫 A) → (∀ A ∈ mk false 𝔫 B L, ∀ (V : Submodule ℂ (matrix_over (g + r) ℂ)) t a v S, anti_commutes_with_J a → S.IsSymm →
      (∀ x ∈ H, ∀ z ∈ V, x * z - z * x ∈ V) → (∀ x ∈ H, x * submodule_of_sub t a v S - submodule_of_sub t a v S * x ∈ V) →
      theta_series_lie_algebra.toC A * submodule_of_sub t a v S - submodule_of_sub t a v S * theta_series_lie_algebra.toC A ∈ V) →
    ∀ A ∈ mk false 𝔫 B L, ∃ x ∈ H, ev T (theta_series_lie_algebra.toC A) = ev T x
def evaluation_agreement_hypothesis_chain : Prop := seminorm_axioms → complex_conjugation_axioms → stabilizer_classification_axioms → step_2_commutator_property → central_element_decomposition → evaluation_agreement_submodule
def goal_g : Prop := ∀ (g r : ℕ) (B : Set (triplet_structure (g + r))) Γ 𝔩 𝔫 (H : Submodule ℂ (matrix_over (g + r) ℂ)), good_period_domain_structure B Γ 𝔩 𝔫 →
  submodule_is_closed_under_commutator H → (∀ γ ∈ Γ, inner_derivation_mod H (conjugate_by_gamma_group_action_analytic_solution ℂ γ)) → (∀ A ∈ H, p_adic_field_data 𝔫 A) → ∀ T ∈ B, ∀ A ∈ 𝔩, ∃ x ∈ H, ev T (theta_series_lie_algebra.toC A) = ev T x
def symplectic_action_hypothesis_chain : Prop := seminorm_axioms → symplectic_embedding_axioms → complex_conjugation_axioms → symplectic_action_axioms_theta_series_lie_algebra → evaluation_agreement_submodule → goal_g

end theta_series_lie_algebra.good_uniformization_hypotheses
