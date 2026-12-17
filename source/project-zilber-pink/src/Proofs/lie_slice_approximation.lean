import Proofs.schmidt_subspace_approximation

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds
open matrix_quadratic_form_bounds MvPolynomial
structure symplectic_structure : Prop where
  gram_det_bounds : matrix_quadratic_form_bounds.symplectic_action_axiom
  gram_matrix_det : matrix_quadratic_form_bounds.gram_matrix_determinant
  galois_gl_finite_fiber_2 : matrix_quadratic_form_bounds.galois_gl_finite_fiber
  lie_decomp_2 : matrix_quadratic_form_bounds.axiom_dimension_formula
  equivariance_axiom : matrix_quadratic_form_bounds.axiom_equivariance
  lie_condition_matrix : matrix_quadratic_form_bounds.integrality_implies_lie_condition_matrix_quadratic_form_bounds_2
  lie_approx_prop : matrix_quadratic_form_bounds.def_integral_approximation_bound
  diff_order_2 : matrix_quadratic_form_bounds.differential_order
  forall_g_base : matrix_quadratic_form_bounds.self_referential_minimal_divisor_alt
  nonzero_divisor_lifting : matrix_quadratic_form_bounds.F.sl2_decomposition_existence
  smoothness_lifted_2 : matrix_quadratic_form_bounds.F.adjoin_range_T
  clifford_identities : matrix_quadratic_form_bounds.F.subharmonic_constancy
  valuation_bounds_3 : matrix_quadratic_form_bounds.F.base_case_prop
  dimension_equals_height : matrix_quadratic_form_bounds.F.domain_regular_axiom
  height_bound_implies_2 : matrix_quadratic_form_bounds.F.height_bound_implications
  lie_adjoint_bilinear_forms : matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms
  gaussian_sum_period_domain_2 : matrix_quadratic_form_bounds.F.gaussian_sum_period_domain
  discriminant_bounds : matrix_quadratic_form_bounds.F.main_quantitative_result
  subfield_automorphism_ext : matrix_quadratic_form_bounds.F.structural_axioms
  galois_irred_dim : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3
  exists_reduction : matrix_quadratic_form_bounds.m_property
  spec_condition_b_2 : matrix_quadratic_form_bounds.spec_condition_b
  iterated_tower_bounds_2 : matrix_quadratic_form_bounds.iterated_tower_bounds
  irreducible_triple : matrix_quadratic_form_bounds.irreducible_triple_structure
  analytic_class_char_2 : matrix_quadratic_form_bounds.analytic_class_characterization
  linearization_hypotheses : matrix_quadratic_form_bounds.hypotheses_structure_linearization_hypotheses

variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)

def definable_set_via_polynomials (K : Set ℂ) (δ : ℕ) (V : Set A) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ P ∈ 𝒢, complex_structure_matrix K δ P) ∧ V = {τ ∈ X | ∀ P ∈ 𝒢, eval (θ τ) P = 0}
def bounded_rank_condition_approximation_growth_bounds (sp : A → Set A) (bound_predicate : Set A → ℕ → Prop) (δ n C : ℕ) : Prop := ∀ V, definable_set_via_polynomials X θ Set.univ δ V →
  ∀ (r T : ℕ) (S : Finset A), 1 ≤ T → (∀ p ∈ S, p ∈ V ∧ F.dim X (F.theta_specialization θ) (sp p) = r ∧ ∃ N ≤ T, bound_predicate (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, valid_params_probabilistic_independence_bounds (θ p) (θ q) → p = q) → (∀ p ∈ S, ¬ F.level_relation X θ sp V p) → S.card ^ n ≤ C ^ n * T

variable {X θ}
theorem definable_set_via_polynomials.root_map_closed_map {K K' : Set ℂ} {δ : ℕ} {V : Set A} (h : definable_set_via_polynomials X θ K δ V) (hK : K ⊆ K') :
    F.ring_like_structure_on_relation X (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K') V := by
  obtain ⟨𝒢, h1, rfl⟩ := h
  refine ⟨(fun P τ => eval (θ τ) P) '' 𝒢, ?_, by simp⟩
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨⟨k, -, hk⟩, hc⟩ := h1 P hP
  exact ⟨k, P, hk, fun m => hK (hc m), rfl⟩

theorem definable_set_via_polynomials.lead_from_matrix {K : Set ℂ} {δ : ℕ} {V : Set A} (h : definable_set_via_polynomials X θ K δ V) (E : Subfield ℂ) (hK : K ⊆ E) (c₀ : κ) {w : ℕ}
    (j : Fin w → κ) (t : Fin w → ℂ) (ht : ∀ i, t i ∈ E) : definable_set_via_polynomials X θ E (δ + 1) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  obtain ⟨𝒢, h1, rfl⟩ := h
  refine ⟨𝒢 ∪ Set.range fun i => MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, ?_, ?_⟩
  · rintro P (hP | ⟨i, rfl⟩)
    · obtain ⟨⟨k, hk, hk'⟩, hc⟩ := h1 P hP
      exact ⟨⟨k, by omega, hk'⟩, fun m => hK (hc m)⟩
    · refine ⟨⟨1, by omega, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _)⟩, fun m => ?_⟩
      rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
      refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
      all_goals first | exact E.one_mem | exact E.zero_mem
  · ext τ
    simp [or_imp, forall_and, sub_eq_zero, and_assoc]

end approximation_growth_bounds
