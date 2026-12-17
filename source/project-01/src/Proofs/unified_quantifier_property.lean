import Proofs.abelian_variety_heights_2
import Proofs.characteristic_transfer
import Proofs.homogeneous_eval_chain
import Proofs.integral_extension_degree
import Proofs.nonsingular_submatrix_existence
import Proofs.gaussian_class_analytic
import Proofs.teichmuller_polarization
set_option autoImplicit false

open MvPolynomial ring_automorphism_lifting.K matrix_quadratic_forms_2 matrix_quadratic_forms_2.homogeneous_vanishing_height theta_abelian_variety_heights.P.multivariate_eval_chain in
theorem theta_abelian_variety_heights.P.unified_property_quantifier_holds : theta_abelian_variety_heights.unified_property_via_partial_derivative_reduction := by
  intro g e W c ε θ ex_mem_degree_sum T _ x τ ρ P y residual_vector H
  have sg := ex_mem_degree_sum.sg
  have ev : Even 4 := ⟨2, rfl⟩
  obtain ⟨Λ, -, joint_vanishing_ideal⟩ := group_action_lifting.T.exists_perfect_closure_with_property sg
  obtain ⟨π, hπ⟩ := sg.lift_equiv_from_images
  have option_elim_selector : ∀ v, evaluation_2 4 W (((4 : ℕ) : ℝ) • v) = to_int_finsupp 4 W v := fun v => _root_.funext (theta_shift_identity_matrix_quadratic_forms_2 sg _)
  have inv_fun_decode : ∀ v, to_int_finsupp 4 W v ≠ 0 := fun v => option_elim_selector v ▸ nonvanishing_of_nonzero_coefficients sg ev four_ne_zero _
  have poly_f : ∀ v, ∃ s : ℂ, s ≠ 0 ∧ to_int_finsupp 4 W v = s • discrete_gaussian_lattice 4 W (π v) := fun v =>
    ⟨_, left_ne_zero_of_smul ((sg.gaussian_power_formula 4 v).symm.trans_ne (inv_fun_decode v)), (sg.gaussian_power_formula 4 v).trans (by rw [hπ])⟩
  have r1 : ∀ z, ∃ (a : _) (s : ℂ), s ≠ 0 ∧ evaluation_2 4 W a = s • discrete_gaussian_lattice 4 W z := fun z => by
    obtain ⟨v, rfl⟩ := π.surjective z
    obtain ⟨s, a, b⟩ := poly_f v
    exact ⟨_, s, a, (option_elim_selector v).trans b⟩
  have r2 : ∀ a, ∃ (z : _) (s : ℂ), s ≠ 0 ∧ evaluation_2 4 W a = s • discrete_gaussian_lattice 4 W z := fun a => by
    obtain ⟨s, p, q⟩ := poly_f (((4 : ℕ) : ℝ)⁻¹ • a)
    rw [← option_elim_selector, smul_inv_smul₀ (Nat.cast_ne_zero.2 four_ne_zero)] at q
    exact ⟨_, s, p, q⟩
  have cp : noetherian_property_homogeneous_vanishing_height (evaluation_2 4 W) := injective_map_on_support sg ev id
  obtain ⟨F, nat_index_eq, pair_two_eq_add⟩ := main_result_6_2 joint_vanishing_ideal.diff joint_vanishing_ideal.ne joint_vanishing_ideal.injective_linear_preserves_rank r1 r2
  obtain ⟨f, free⟩ := free_extension_exists F cp nat_index_eq fun a => full_rank_matrix_has_nonsingular_submatrix (pair_two_eq_add a)
  have dep : ∀ L : (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4 → ℂ) →ₗ[ℂ] Option (Option (Fin g)) → ℂ, ∃ Q : MvPolynomial (Option (Option (Fin g))) ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (tower_exponent_bound_matrix_quadratic_forms g 4) ∧ ∀ a, eval (L (evaluation_2 4 W a)) Q = 0 := fun L => by
    obtain ⟨R, h1, h2⟩ := linear_independent_homogeneous_option_polynomials (κ := Option (Fin g)) (((g + 1) * 4 ^ 2) ^ g)
    rw [Fintype.card_option, Fintype.card_fin] at h1
    have s : ∀ k, periodic_eigenform_structure 4 W 1 fun a => L (evaluation_2 4 W a) k := fun k => by
      obtain ⟨S, a, b⟩ := linear_map_preserves_reduction L k
      simp only [b]
      exact periodic_eigenform_structure.eval (w := 1) (theta_weighted_homogeneous sg ev) a
    exact dependent_eval_yields_common_vanishing_polynomial (fun a => L (evaluation_2 4 W a)) h1 h2 fun i =>
      homogeneous_independent_count_bound g (periodic_eigenform_structure.nat_exp_growth_bound sg ev four_ne_zero (by positivity) (fun u => periodic_eigenform_structure.eval (w := 1) s (h1 u)) i)
  have n0 : e ∘ y ≠ 0 := fun z => residual_vector (_root_.funext fun i => (map_eq_zero e).1 (congrFun z i))
  obtain ⟨z, a, ha⟩ := joint_vanishing_ideal.implies_alg_closed n0 fun R d hR vanishing_lifting => by_contra fun n => by
    obtain ⟨Q, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := homogeneous_nonvanishing_existence (p := evaluation_2 4 W) 0 (height_one_ideal fun H => cp Bool H) free dep (y := e ∘ y) hR (fun a => by
      obtain ⟨z, s, -, q⟩ := r2 a
      have u : eval (discrete_gaussian_lattice 4 W z) R = 0 := vanishing_lifting z
      rw [q, lie_tangent_space hR, u, mul_zero]) n
    obtain ⟨r, hr⟩ := homogeneous_coefficient_decomposition _ Q field_extension_valuation_closure
    refine ev_negation_identity ?_
    rw [hr, theta_abelian_variety_heights.P.multivariate_eval_chain.to_function]
    refine field_extension_height_bound_main e r (fun t => theta_abelian_variety_heights.product_powers _ (x t)) (theta_abelian_variety_heights.product_powers _ y) H fun t => ?_
    obtain ⟨v, ratio_le_sum_cross⟩ := QuotientAddGroup.mk_surjective (ρ t)
    obtain ⟨s, hs⟩ := P.val t v ratio_le_sum_cross.symm
    have u := existence_of_t_and_pi (((4 : ℕ) : ℝ) • v)
    rw [option_elim_selector, hs, lie_tangent_space field_extension_valuation_closure] at u
    have w := (mul_eq_zero.1 u).resolve_left (pow_ne_zero _ (left_ne_zero_of_smul (hs.symm.trans_ne (inv_fun_decode v))))
    rw [hr, theta_abelian_variety_heights.P.multivariate_eval_chain.to_function] at w
    exact w
  obtain ⟨v, rfl⟩ := π.surjective z
  obtain ⟨s, s0, hs⟩ := poly_f v
  have a0 : a ≠ 0 := left_ne_zero_of_smul (ha.symm.trans_ne n0)
  have q : to_int_finsupp 4 W v = (s / a) • (e ∘ y) := by rw [ha, smul_smul, div_mul_cancel₀ _ a0, hs]
  obtain ⟨t, ht⟩ := P.all v _ y q
  obtain ⟨b, hb⟩ := P.val t v ht
  exact ⟨t, theta_abelian_variety_heights.P.exponential_proportionality_density.reduction_map_lift_addMonoidHom e (div_ne_zero s0 a0) (left_ne_zero_of_smul (hb.symm.trans_ne (inv_fun_decode v))) (congrFun (q.symm.trans hb))⟩
