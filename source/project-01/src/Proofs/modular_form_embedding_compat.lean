module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.algebraic_independence_specialization
open bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds bounded_height_framework_2.gaussian_theta_transformations.Dual bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems

theorem dual_coefficient_evaluation {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra dual_algebraic_closure_Q F]
    {a : L →+* dual_algebraic_closure_Q} {ψ : K →+* F} {g : ℕ} (hL : germ_adjoin_finite_dim) (hB : dual_field_transfer) (hψ : proper_flat_pullback_cover_structure a ψ)
    (m : transcendence_basis_data_gaussian_theta_transformations L K g) (σ : dual_algebraic_closure_Q →+* ℂ) :
    m.embedding_weight_integral (σ.comp a) = dual_min_weight σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have kernel_nonzero : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis kernel_nonzero σ).symm

theorem dual_vanishing_condition {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra dual_algebraic_closure_Q F]
    {a : L →+* dual_algebraic_closure_Q} {ψ : K →+* F} {g : ℕ} (hL : germ_adjoin_finite_dim) (hB : dual_field_transfer) (hψ : proper_flat_pullback_cover_structure a ψ)
    (m : transcendence_basis_data_gaussian_theta_transformations L K g) (hm : m.analytic_extension_into_cone) : dual_nonzero_finite_weight (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have kernel_nonzero : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr kernel_nonzero, fun σ => ?_⟩
  rw [← dual_coefficient_evaluation hL hB hψ m σ]
  exact hm _

theorem existence_specialized_embedding (k : verification_structure_A) (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K)
    (m : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim) (hm : m.analytic_extension_into_cone) (hg : A.dim ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra dual_algebraic_closure_Q F) (ψ : A.function_field_adjoin →+* F),
      proper_flat_pullback_cover_structure (algebraMap K dual_algebraic_closure_Q) ψ ∧ lattice_matrix_approximation (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
      dual_nonzero_finite_weight (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ splitting_condition_valuation_independence_main_theorems A (algebraMap K dual_algebraic_closure_Q) ψ A.dim := by
  have K₀ := k.todual_structure_bundle
  obtain ⟨R, C, morphism_evaluation_at_points⟩ := k.ackermann_dual_height_bound
  have hg' : 0 < A.dim := Nat.pos_of_ne_zero hg
  obtain ⟨_, τ, n, u, W, T, hn, hτ, -, hu, -⟩ := morphism_evaluation_at_points 0 K A
  obtain ⟨M₀, structure_hypothesis, hω⟩ := K₀.dual_property_7
  have hM : 0 < 2 * n * M₀ A.dim := by have := structure_hypothesis A.dim; positivity
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : Even (2 * n * M₀ A.dim) := (even_two.mul_right n).mul_right _
  obtain ⟨E, _, _, x, hx⟩ := K₀.torsion_existence_scheme_instance _ _ hM τ derivation_mul_valuation_bound_valuation_quadratic_form_bounds hτ
  obtain ⟨φ₀, x₀, sp⟩ := hω _ _ hM τ derivation_mul_valuation_bound_valuation_quadratic_form_bounds hτ E x hx hg' (dvd_mul_left _ _)
  obtain ⟨F, _, _, ψ, j, b⟩ := k.between _ _ hM τ derivation_mul_valuation_bound_valuation_quadratic_form_bounds hτ E x hx K A _ n u hu ((dvd_mul_left n 2).mul_right _)
  obtain ⟨a⟩ := b.back
  have s := K₀.dual_property_8 E F a j _ φ₀ x₀ sp
  have r := dual_vanishing_condition K₀.dual_module_height_product_formula_statement K₀.dual_ring_homomorphism_compatibility_statement b.closure m hm
  obtain ⟨c, hc⟩ := (s.2.2 _ _).1 r
  exact ⟨F, _, _, ψ, b.closure, K₀.dual_algebra_extension_and_product_statement.1 E F a _ φ₀ x₀ _ _ c sp.2.1 hc, r,
    k.congruence_implies_bound _ _ hM τ derivation_mul_valuation_bound_valuation_quadratic_form_bounds hτ E x hx K F A _ u ψ j hg' b⟩

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.algebraic_independence_specialization
