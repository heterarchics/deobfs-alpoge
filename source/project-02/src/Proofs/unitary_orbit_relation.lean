import Proofs.valuation_algebraic_props
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.valuation_algebraic_properties
open MvPolynomial reduced_basis_valuation

abbrev Z {K : Type} [Field K] [Algebra ℂ K] (u v : K) : Prop := ∃ P : valuation_subring_data_reduced_basis_valuation ℂ K, P.upper_tail_sup 1 u ∧ P.upper_tail_sup 1 v

theorem same_unitary_orbit_pullback {Γ : reduction_problem_data} {W V : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} (h : is_section_with_fiber Γ W a)
    (f : ∀ π, V π → W π) : is_section_with_fiber Γ V fun π x v => a π x (f π v) :=
  is_section_with_fiber.intro fun _ ρ j => h.forget_2 ρ fun π => f _ (j π)

theorem same_unitary_orbit_of_valid_data (dl : forcing_relation_axioms) (drop_prefix_x : definable_complex_functions_axioms) (rel : integral_degree_bound) (kl : extended_defining_structure) {Γ : reduction_problem_data}
    {C : ∀ π, Γ.X π → two_generator_field_structure} {u v : ∀ π x, (C π x).K} (hc : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (hu : bounded_and_interpolates Γ C u)
    (frame_derivative_formula : bounded_and_interpolates Γ C v) : norm_decomposition Γ fun π x => Z (u π x) (v π x) := by
  obtain ⟨exists_derivative_operator, h_exists_deriv_op, h_u_distinct⟩ := hu.1
  obtain ⟨ev, h_eval_3, homogeneous_form_eval_diophantine_approximation_main_2⟩ := frame_derivative_formula.1
  have cubic_expansion_param : admissible_growth fun π => exists_derivative_operator π + ev π + 1 := (h_exists_deriv_op.add h_eval_3).add (.const 1)
  refine norm_decomposition.congr (R := fun π x => ∀ y : ℕ × ℕ → ℂ,
      aeval ![u π x, v π x] (q_cross_term (exists_derivative_operator π + ev π + 1) y) = 0 → y (0, 0) = 0) ?_ fun π x =>
    (rel (C π x).K (u π x) (v π x) _ (by have := h_u_distinct π x; omega) (by have := homogeneous_form_eval_diophantine_approximation_main_2 π x; omega)).1
  refine dl.h_wide_submodule fun Γ' ρ a ha => dl.imp ?_ ?_
  · exact kl.eq (hc.pull ρ) (kl.q_cross_term (hc.pull ρ) (cubic_expansion_param.comp ρ.chain_from_atTop_convergence) (hu.pull ρ) (frame_derivative_formula.pull ρ) ha)
      (kl.zero (hc.pull ρ))
  · exact drop_prefix_x.eq (ha.forget_2 (Hom.id_2 Γ') fun _ => ((0, 0) : ℕ × ℕ)) drop_prefix_x.zero

end bounded_height_framework.algebraic_independence_bounding.valuation_algebraic_properties
