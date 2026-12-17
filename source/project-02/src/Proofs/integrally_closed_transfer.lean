import Proofs.jacobian_chart_compatibility
import Proofs.alg_hom_field_dimension
import Proofs.laurent_series_quotients
import Proofs.curve_generator_basis
import Proofs.augmentation_ideal_derivation

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

open smooth_approximation_tools_2.ideal_integral_closure.dimension_one_integral_closure smooth_approximation_tools_2.ideal_integral_closure.noetherian_quotient_finiteness smooth_approximation_tools_2.ideal_integral_closure.curve_generators_and_smoothness
open smooth_approximation_tools_2.ideal_integral_closure.augmentation_ideal_structure

theorem cond_a_implies_q : cond_a_implies_q_2 := by
  intro s g
  have hfin : ∀ (L : Type) [Field L] (C : step_function_structure_matrix_step_filtration_foundations L g), C.good_hypotheses → ∀ x : C.ring, x ≠ 0 →
      Module.Finite L (C.ring ⧸ Ideal.span {x}) := fun L _ C hC x hx =>
    (quotient_finite_over_k s.h_order_valuation C hC x hx).1
  have asymptotic_coefficient_limit : ∀ (L : Type) [Field L] [IsAlgClosed L] (C : step_function_structure_matrix_step_filtration_foundations L g), C.good_hypotheses →
      (IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ y ∈ RingHom.ker χ,
        RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2) := by
    intro L _ _ C hC
    have := noetherian_ring_instance s.ring_span_char C hC
    exact integrally_closed_iff_ker_generated_mod_sq (hfin L C hC) (not_is_field_under_conditions s.h_order_valuation C hC)
  refine ⟨fun L _ _ C hC => ⟨asymptotic_coefficient_limit L C hC, fun χ => ?_, fun a y hy hya => ?_⟩, ?_⟩
  · have := noetherian_ring_instance s.ring_span_char C hC
    exact ker_not_contained_in_ker_sq (not_is_field_under_conditions s.h_order_valuation C hC) χ
  · obtain ⟨h1, h2⟩ := quotient_finite_over_k s.h_order_valuation C hC y hy
    rw [hya, neg_neg, Int.toNat_natCast] at h2
    exact vanishing_hom_encard_bound y a h2
  · intro R _ C hC hS L _ _ ρ
    have hC' : (C.map ρ).good_hypotheses := ((s.ring_span_char R g C hC).2.2.2.2.2.1 L ρ).1
    have : Algebra.FormallySmooth R C.ring := hS.formallySmooth
    have := formally_smooth_map C hC ρ
    refine (asymptotic_coefficient_limit L (C.map ρ) hC').2 fun χ => ?_
    obtain ⟨x, hx, hx0, hxo⟩ := exists_kernel_element_with_given_order s.ring_span_char (C.map ρ) hC' χ
    refine principal_generator_of_ker χ x hx (2 * g + 1) fun N _ => ?_
    obtain ⟨h1, h2⟩ := quotient_finite_over_k s.h_order_valuation (C.map ρ) hC' (x ^ N) (pow_ne_zero N hx0)
    refine ⟨h1, h2.trans (le_of_eq ?_)⟩
    have house_pow_le_pow_house : (x ^ N).1.order = N • x.1.order := by
      rw [SubmonoidClass.coe_pow]; exact HahnSeries.order_pow _ _
    have h3 : -(N • -(((2 * g + 1 : ℕ) : ℤ))) = ((N * (2 * g + 1) : ℕ) : ℤ) := by
      rw [nsmul_eq_mul]; push_cast; ring
    rw [house_pow_le_pow_house, hxo, h3, Int.toNat_natCast]

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
