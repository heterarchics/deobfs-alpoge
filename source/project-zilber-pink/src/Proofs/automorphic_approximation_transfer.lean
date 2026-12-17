import Proofs.automorphic_transfer_hypotheses_3
import Proofs.diophantine_approximation_11

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open Matrix almost_complex_lattice_automorphic augmented_filter_structure
open matrix_quadratic_form_bounds.F (theta_specialization)
def finite_epsilon_approximation_property : Prop := main_conclusion_scheme fun _ r B => ∀ P (c : ℝ), 0 < c → ∃ (c' : ℝ) (F : Set (gl_int B.E.n × B.D.cone_data_approximation_admissibility)), 0 < c' ∧ F.Finite ∧
  ∀ x : B.P r, theta_series_lie_algebra.bounded_element_condition c x.1 → B.D.approximable_by_witness P c x.2 → ∃ p ∈ F, approximable_by_witness p.1 p.2 c' x
def approximation_transfer_property_automorphic_transfer_framework : Prop := transfer_structure_congruence.property_holds_on_set fun D D' E e => ∀ P P' (c : ℝ), 0 < c → ∃ (Q : gl_int E.n) (c' : ℝ), 0 < c' ∧
  ∀ y y', D.approximable_by_witness P c y → D'.approximable_by_witness P' c y' → E.approximable_by_witness Q c' (transfer_structure_congruence.probability_x e y y')
def base_change_equivalence_automorphic_transfer_framework : Prop := ∀ g, matrix_quadratic_form_bounds.chain_threshold_structure fun M => 3 ∣ M → ∀ L M', 0 < L → M ∣ L → 0 < M' → M ∣ M' → ∀ r (B : augmented_filter_structure g) (κ κ' : Type) [Fintype κ] [Fintype κ']
  (θ : vec_2 B.D.n ℝ → κ → ℂ) (θ' : vec_2 B.D.n ℝ → κ' → ℂ) 𝒯 hl_bound, B.D.Base M θ 𝒯 → B.D.Base M' θ' hl_bound → ∀ W,
    matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co L) θ')) W ∧ jet_universe_contains_special_set M W = W
def equivariance_criterion : Prop := uniform_property_wrapper fun _ D μ₀ => ∀ Γ W, galois_scheme_definitions D μ₀ Γ → (matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) W ↔
  matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D.bot_2 μ₀ Γ) W ∧ theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) W = W)
def stability_under_conjugation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) y, ∀ γ ∈ D.tag_of 3, (∀ (n : ℕ) (x : Fin n → sq_matrix D.n ℤ) V, D.stewart_theorem_identity V y → group_action_analytic_chart_data.Stab (group_action_analytic_chart_data.diophantine_approx_class y y) (Set.range x) →
    (∀ a ∈ D.pp y, a ∈ real_span_lie V ↔ ∀ z : sq_matrix D.n ℝ, (∀ i, Commute (group_action_analytic_chart_data.int_to_real_matrix (x i)) z) → group_action_analytic_chart_data.diophantine_approx_class a a z = 0) →
    (∀ i, group_action_analytic_chart_data.int_to_real_matrix (γ.1 * x i * (γ⁻¹).1) ∈ group_action_analytic_chart_data.span_of_integer_set (Set.range x)) → V.map (int_vec_to_rat γ).mulVecLin = V) ∧
  ∀ v w, lie_bracket_decomposition D y v w → lie_bracket_decomposition D (multiplicative_action_instance γ y) (γ.1 * v * (γ⁻¹).1) (γ.1 * w * (γ⁻¹).1)
end automorphic_transfer_framework
