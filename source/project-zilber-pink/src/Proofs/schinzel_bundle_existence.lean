import Proofs.analytic_equiv_bounds
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical)
open MvPolynomial (eval)

section
variable {G G' : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure analytic_equivariance_structure (S : Set (full_point G d e)) (Γ : Subgroup (multiplicative_submultiplicative G)) (f : upper_triangle_function G → upper_triangle_function G') (π : Γ →* multiplicative_submultiplicative G') (R : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ f Set.univ
  mem : ∀ p ∈ S, ‖p.1‖ ≤ R → f p.2.1 ∈ transcendence_flatness_framework G'
  r_equivariance_under_sl2z : ∀ γ : Γ, ∀ p ∈ S, f (extend_action γ.1 p.2.1) = extend_action (π γ) (f p.2.1)
structure schinzel_bundle_structure (h : MvPolynomial (Option d) ℂ) (S : Set (full_point G (Option d) e)) (Γ : Subgroup (multiplicative_submultiplicative G)) (X s : ℝ)
    (y : d → ℂ) (n : ℕ) (β : Fin n → ℂ → approximation_structure_probabilistic_independence_bounds G e) (affine_transform : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < s
  ne : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, eval (zero_t s y u) h ≠ 0
  card : (n : ℝ) ≤ X
  commutator_x : ∀ i, analytic_section_into_set S s y (β i)
  all : ∀ β', analytic_section_into_set S s y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β' u = fiber_action_on_point γ (β i u)
  bounded_iff_threshold : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ q, (zero_t s y u, q) ∈ S → ∃ β', analytic_section_into_set S s y β' ∧ β' u = q
  affine_transform : ∀ i, 0 < affine_transform i ∧ (affine_transform i : ℝ) ≤ X ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β i (u + affine_transform i) = fiber_action_on_point (T i).1 (β i u)
end
def main_existence_statement_height_bounds_and_theta_series_approximation_4 : Prop := ∃ c : ℕ, ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (X : ℝ) (h : MvPolynomial (Option d) ℤ)
  (S : Set (full_point G (Option d) e)) (Γ : Subgroup (multiplicative_submultiplicative G)) (f : upper_triangle_function G → upper_triangle_function G') (π : Γ →* multiplicative_submultiplicative G'), 2 ≤ X → size_bound_class X h →
  MvPolynomial.X none ∣ h → good_set_conditions (int_to_complex_polynomial h) S Γ → IsConnected S → finite_covering_number X S Γ → analytic_equivariance_structure S Γ f π (Real.exp (X ^ c)) →
  ∃ s y n β affine_transform T, ∃ (A : Set Γ) (b o : Option d → ℂ) (σ : ℂ → approximation_structure_probabilistic_independence_bounds G e) (a : bounded_by_iterated G') (k : ℕ),
    schinzel_bundle_structure (int_to_complex_polynomial h) S Γ X s y n β affine_transform T ∧ (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖zero_t s y u‖ ≤ Real.exp (X ^ c)) ∧ X ≤ X ^ c ∧
    a.integral_at_top ∧ a.c = 0 ∧ Real.exp (-X ^ c) ≤ a.R ∧ (∀ t, a.β t = f (σ t).1) ∧
    (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ Real.exp (X ^ c)) ∧
    (∀ m Q : ℕ, 0 < Q → m ≤ Q → bounded_rational_point (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)) ∧
    Submonoid.closure A = ⊤ ∧ (k : ℝ) ≤ X ^ c ∧ (∀ γ ∈ A, relation_path_of_length weight_split_data k a (a.map (extend_action (π γ)))) ∧
    ∀ i (G'' : ℕ) (F : upper_triangle_function G' → upper_triangle_function G''), AnalyticOnNhd ℂ F (transcendence_flatness_framework G') → Set.MapsTo F (transcendence_flatness_framework G') (transcendence_flatness_framework G'') →
      Eqv (Real.exp (X ^ c)) (sym (F (a.β 0))) (sym (F (f (β i I).1)))
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
