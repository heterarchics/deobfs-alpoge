import Proofs.inductive_fiber_predicates
import Proofs.automorphic_form_structure_2

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.all false
noncomputable section
namespace automorphic_transfer_framework.theta_operator_algebra
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S automorphic_transfer_framework.analytic_coordinate_subalgebra
open matrix_quadratic_form_bounds (fin_g_coproduct matrix_over triplet_structure anti_commutes_with_J symm_implies cast_to_complex inverse_sq_list tau_matrix extract_row_from_torus)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (restrict_upper sym)
open theta_series_lie_algebra (submodule_of_sub make_tuple seminorm_axioms orbit_decomposition_axioms complex_conjugation_axioms real_cast_bound_at_level delta_i abs_ev at_5 extended_siegel_domain is_product_function neighborhood_structure g_inverse_lipschitz)
variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {χ χ' : vec_2 n ℚ} {φ φ' : vec_2 n ℂ → ℂ}
variable (property_N : structural_axioms) (h₀ : μ₀ ∈ special_mu_set D)
include property_N h₀
variable {g r : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses)
include a x
omit h₀ in
theorem _root_.diophantine_height_bound.measurable_set_inclusion_from_theta_theta_operator_algebra_3 {infinite_place_coefficient_data : ℕ} : diophantine_height_bound.theta_function_space_inclusion infinite_place_coefficient_data := fun g M _ r 𝔲 𝒟 _ B κ _ θ 𝒯 b n D μ₀ e Γ h₀ _ W ⟨T, s, h_finset_exists⟩ => ⟨T, fun F m => by
  classical
  obtain ⟨k, P, hP, -, rfl⟩ := s m
  obtain ⟨χ, G, t⟩ : ∃ χ : Fin 𝒟.n × κ → vec_2 n ℚ, (∀ i, hypothesis_structure_nonzero_weights D μ₀ (χ i) fun μ => augmented_filter_structure.slice_by_index 𝒟.θ θ (e.σ μ) i) ∧
      ∀ y ∈ D.u, ∀ i j, χ i ⬝ᵥ y = χ j ⬝ᵥ y := by
    refine ⟨_, fun i => (hypothesis_structure_nonzero_weights.monomial_two_var (coefficient_satisfies_relation property_N h₀ e a x M) (𝒟.α i.1) _).mul (theta_in_B_satisfies_relation property_N h₀ e a x (b.jet_implies i.2)), fun y m i j => ?_⟩
    obtain ⟨S, hS, q⟩ := ((a.l.seminorm_axioms_2 g r).2.2.1 𝔲 _).1 ((e.witt_trunc_lift.2 _).2 ⟨y, m, rfl⟩)
    have := fun v => quadratic_form_scalar_extension_identity e v y
    simp only [vec_map_rat_cast_rat, lift_agrees_with_rho_on_rationals, q, block_extract_lower_right_recovers_original] at this
    simp only [add_zero, sum_dotProduct, smul_dotProduct, this]
    simp only [nsmul_eq_mul, ← mul_div_assoc, mul_neg, ← Finset.sum_div, Finset.sum_neg_distrib]
    exact congrArg (-· / 2) ((𝒟.hom _ _).2 S hS)
  let ι := fun β : Fin 𝒟.n × κ →₀ ℕ => 0 + ∑ i ∈ β.support, β i • χ i
  choose f p q using fun c => (hypothesis_structure_nonzero_weights.height_sum_le_bounded_arithmetic_instances_3 (χ := c) (P.support.filter (ι · = c))
    (φ := fun β μ => P.coeff β * ∏ i ∈ β.support, augmented_filter_structure.slice_by_index 𝒟.θ θ (e.σ μ) i ^ β i) fun β m => by
      rw [← (Finset.mem_filter.1 m).2]; exact (hypothesis_structure_nonzero_weights.c _).mul (hypothesis_structure_nonzero_weights.monomial_two_var G β β.support)).ring_hom_agreement_mod_J property_N h₀
  refine ⟨0, P.support.image ι, f, fun c m => ⟨p c, fun c' m' y u => ?_⟩, fun μ F h => ?_⟩
  · obtain ⟨τ, z⟩ : ∃ τ, ∀ i, χ i ⬝ᵥ y = τ := (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => t y u i j⟩
    suffices ∀ c ∈ P.support.image ι, c ⬝ᵥ y = k • τ from (this c m).trans (this c' m').symm
    refine Finset.forall_mem_image.2 fun β m => ?_
    simp only [ι, zero_add, sum_dotProduct, smul_dotProduct, z, ← Finset.sum_smul, ← hP.degree_eq_sum_deg_support m]
  · simp only [fun c => q c μ F h]
    rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem ι m, MvPolynomial.eval_eq], h_finset_exists⟩
end automorphic_transfer_framework.theta_operator_algebra
end
