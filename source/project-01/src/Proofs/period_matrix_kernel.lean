import Proofs.eight_fold_decomposition_transfer
import Proofs.lattice_basis_function
import Proofs.theta_weighted_homogeneity
import Proofs.eigenvalue_period_relation

namespace matrix_quadratic_forms_2.field_jacobian_criterion_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module shimura_data_matrix_quadratic_forms height_approximation_main bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open scoped Polynomial AlgebraicGeometry

namespace quadratic_form_kernel_proportionality

variable {G : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem quadratic_form_identity_quadratic_form_kernel_proportionality {Ω : Matrix (Fin G) (Fin G) ℂ} (h : symmetric_positive_definite_imaginary Ω) (a : V (Fin G)) :
    evaluate_period_matrix Ω a = ex ((4 : ℕ) ^ 2 * (cast_to_complex a.1 ⬝ᵥ affine_transform Ω a)) • discrete_gaussian_lattice 4 Ω (affine_transform Ω a) := by
  rw [← h.gaussian_power_formula]
  funext i
  exact theta_shift_identity_matrix_quadratic_forms_2 h _ i

theorem proportional_vectors_differ_by_lattice (W : shimura_data_matrix_quadratic_forms G 1 Γ) {a a' : V (Fin G)} {κ : ℂ}
    (e : evaluate_period_matrix W.Ω a = κ • evaluate_period_matrix W.Ω a') : a - a' ∈ W.lattice_from_period_matrix_abelian_variety_classification := by
  have E := module_property_of_basis_function W.symm_implies (by decide : Even 4) four_ne_zero
  rw [quadratic_form_identity_quadratic_form_kernel_proportionality W.symm_implies, quadratic_form_identity_quadratic_form_kernel_proportionality W.symm_implies, smul_smul] at e
  obtain ⟨l, hl⟩ := eigenvalue_membership_char.1 ((E.fibre (affine_transform W.Ω a) (affine_transform W.Ω a')).1
    ⟨_, by rw [mul_smul, ← e, inv_smul_smul₀ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _)]⟩)
  obtain ⟨P, hP⟩ := W.symm_implies.lift_equiv_from_images
  rw [← hP, ← map_sub, P.injective.eq_iff] at hl
  refine shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization.2 ⟨pair_to_element_conversion l, ?_, by rw [eval_pair_to_element, hl]⟩
  simpa using W.exponent _ (pair_maps_into_lattice l)

end quadratic_form_kernel_proportionality

open quadratic_form_kernel_proportionality in
theorem trivial_proposition_holds_eight_fold_decomposition_main : relation_transfer_via_period := by
  intro G Γ W σ b b' hk
  obtain ⟨d, -, hd⟩ := hk
  have form (i) : is_periodic_function_matrix_quadratic_forms W.Ω W.lattice (4 ^ 2) (cone_eval_at_scaled_point 4 W.Ω i) :=
    lattice_torsion_normal_core.lattice_index_bound four_ne_zero (by decide) i
  have fwd (c) (hs : W.equivariant_ratio_condition σ b c) : bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.equivariant_ratio_condition (evaluate_period_matrix W.Ω) σ.1 b c := by
    obtain ⟨κ, -, hκ⟩ := hs 4 four_ne_zero (by decide)
    refine ⟨κ * d, funext fun i => ?_⟩
    have root_string_dot_product_identity : is_periodic_function_matrix_quadratic_forms W.Ω W.lattice (4 ^ 2) (d • cone_eval_at_scaled_point 4 W.Ω i) :=
      (eigenvalue_eigenspace_submodule W.Ω W.lattice (4 ^ 2)).smul_mem d (form i)
    have k := hκ _ _ (form i) root_string_dot_product_identity (hd i)
    simp only [Pi.smul_apply, smul_eq_mul] at k ⊢
    rw [k]
    ring
  refine ⟨fwd b', fun ⟨infinite_place_coefficient_data, h₀⟩ => ?_⟩
  obtain ⟨c, hc⟩ := main_implication_height_approximation_main main_result_74 G 1 Γ W σ b
  obtain ⟨κ₁, h₁⟩ := fwd c hc
  obtain ⟨i, hi⟩ := (adjoined_subfield G 1 Γ W 4 four_ne_zero (by decide)).2.1 b
  have h_ne_zero_15 : infinite_place_coefficient_data ≠ 0 := by
    rintro rfl
    have k := congrFun h₀ i
    simp only [zero_smul, Pi.zero_apply, map_eq_zero] at k
    exact hi k
  have e : evaluate_period_matrix W.Ω b' = (infinite_place_coefficient_data⁻¹ * κ₁) • evaluate_period_matrix W.Ω c := by
    rw [mul_smul, ← h₁, h₀, inv_smul_smul₀ h_ne_zero_15]
  refine ((implies_main_property_height_approximation_main main_result_74 G 1 Γ W σ).1 b c b b' hc (by rw [sub_self]; exact zero_mem _)).2 ?_
  exact proportional_vectors_differ_by_lattice W e

end matrix_quadratic_forms_2.field_jacobian_criterion_main
