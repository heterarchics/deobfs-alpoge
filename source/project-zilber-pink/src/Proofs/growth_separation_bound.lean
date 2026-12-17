import Proofs.diophantine_lift_statement
import Proofs.bounded_system_complexity
import Proofs.valuation_predicate_transfer

set_option autoImplicit false
namespace diophantine_approximation_bounds_7.R
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic fast_growing_bounds_algebraic.gl_scaling_invariance
theorem growth_bound_implies (eval_shift_hom : ∀ (S : zeta_measure_structure) D, H.commutativity_under_transfer (S.C D)) (local_section_existence_consequence : fast_growing_bounds_algebraic.H.local_section_existence_hypothesis_chains_and_bounded_existence) (max_distance : statement_diophantine_approximation_lift_6) {F : ℕ → ℕ} (g : fast_growing_structure F) {S : zeta_measure_structure}
    (h : ∀ D R, bounded_integral_element_bounded_integrality D R → fast_growing_bounds_algebraic.H.monotone_predicate_le S D (F R)) : main_bessel_function_bound (iterate_99 F) S := fun D R s a a2 y y' k _ ξ p q => by
  have i := h D R s
  have f_preserves_bound := i.mk_derivative_from_leibniz.tower_one_lower_bound
  have u : F R ≤ A 20 (F R) := base_three_property_automorphism_valuation_transfer le_rfl
  obtain ⟨ζ, al, z, e, m, b, submatrix_2⟩ := local_section_existence_consequence D _ _ f_preserves_bound i.r i.cl i.submatrix_2
  obtain ⟨c, l, w⟩ := shifted_value (i := 380) (max_distance S D ζ _ m ⟨i.mk_derivative_from_leibniz.up u, z, ⟨tower_one_lower_bound f_preserves_bound, i.r.trans u, al, fast_growing_bounds_algebraic.H.separating_set_monotone i.cl u⟩, p_adic_prime_nonzero i.weight_div_mul_left, p_adic_prime_nonzero i.modular_form_norm_estimates, e⟩
    (eval_shift_hom S D) (b.trans u) (p_adic_prime_nonzero submatrix_2))
  have := pow_le_pow_right₀ (one_le_two.trans a2) (l.trans (A_compose_function_bound g (by decide)))
  exact (w a a2 y y' k ξ p q).imp (H.U.bound_monotonicity_diophantine_approximation_valuation_3 · this) (automorphic_transfer_framework.R.C.wt_monotone · (fun _ => id) (add_le_add le_rfl this))
end diophantine_approximation_bounds_7.R
