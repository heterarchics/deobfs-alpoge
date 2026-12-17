import Proofs.schmidt_subspace_approximation

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds
open matrix_quadratic_form_bounds MvPolynomial
structure lie_algebra_slice_axioms_bundle : Prop where
  gram_det_bounds : matrix_quadratic_form_bounds.inductive_hypothesis
  gram_matrix_det : matrix_quadratic_form_bounds.gram_matrix_determinant
  galois_gl_finite_fiber_2 : matrix_quadratic_form_bounds.galois_gl_finite_fiber
  lie_decomp_2 : matrix_quadratic_form_bounds.axiom_dimension_formula
  equivariance_axiom : matrix_quadratic_form_bounds.axiom_equivariance
  lie_condition_matrix : matrix_quadratic_form_bounds.integrality_implies_lie_condition_matrix_quadratic_form_bounds_2
  lie_approx_prop : matrix_quadratic_form_bounds.def_integral_approximation_bound
  diff_order : matrix_quadratic_form_bounds.index_type_option
  forall_g_base : matrix_quadratic_form_bounds.forall_g_exists_base
  nonzero_divisor_lifting : matrix_quadratic_form_bounds.F.galois_characterization
  smoothness_lifted : matrix_quadratic_form_bounds.F.threshold_at_least_one_diophantine_approximation
  clifford_identities : matrix_quadratic_form_bounds.F.subharmonic_constancy
  valuation_bounds_4 : matrix_quadratic_form_bounds.F.base_case_prop
  dimension_equals_height_2 : matrix_quadratic_form_bounds.F.dimension_equals_height
  height_bound_implies_2 : matrix_quadratic_form_bounds.F.height_bound_implications
  lie_adjoint_bilinear_forms : matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms
  gaussian_sum_period_domain : matrix_quadratic_form_bounds.F.matrix_bound_from_data
  discriminant_bounds : matrix_quadratic_form_bounds.F.main_quantitative_result
  subfield_automorphism_ext : matrix_quadratic_form_bounds.F.structural_axioms
  galois_irred_dim : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3
  exists_reduction : matrix_quadratic_form_bounds.exists_reduction_family
  spec_condition_b_2 : matrix_quadratic_form_bounds.spec_condition_b
  iterated_tower_bounds_2 : matrix_quadratic_form_bounds.iterated_tower_bounds
  irreducible_triple : matrix_quadratic_form_bounds.approximation_hypotheses_valuation_definitions
  analytic_class_char_2 : matrix_quadratic_form_bounds.analytic_class_characterization
  linearization_hypotheses : matrix_quadratic_form_bounds.spec_condition_c

variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)

def definable_set_via_polynomials (K : Set ℂ) (δ : ℕ) (V : Set A) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ P ∈ 𝒢, complex_structure_matrix K δ P) ∧ V = {τ ∈ X | ∀ P ∈ 𝒢, eval (θ τ) P = 0}
def bounded_rank_condition_approximation_growth_bounds (sp : A → Set A) (low_rank_decomposition_circuit_complexity_encoding_3 : Set A → ℕ → Prop) (δ n C : ℕ) : Prop := ∀ V, definable_set_via_polynomials X θ Set.univ δ V →
  ∀ (r T : ℕ) (S : Finset A), 1 ≤ T → (∀ p ∈ S, p ∈ V ∧ F.dim X (F.G_composition θ) (sp p) = r ∧ ∃ N ≤ T, low_rank_decomposition_circuit_complexity_encoding_3 (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, sieve_parameter_conditions (θ p) (θ q) → p = q) → (∀ p ∈ S, ¬ F.level_relation X θ sp V p) → S.card ^ n ≤ C ^ n * T

variable {X θ}
theorem definable_set_via_polynomials.implies_alg_closed {K K' : Set ℂ} {δ : ℕ} {V : Set A} (h : definable_set_via_polynomials X θ K δ V) (hK : K ⊆ K') :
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
