import Mathlib
import Proofs.isogeny_rational_function_weierstrass
import Proofs.rational_function_eval
import Proofs.wronskian_squarefree
import Proofs.derivation_extension_ratfunc
import Proofs.elliptic_derivation_id

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.V.derivation_extension

open Polynomial

noncomputable section

theorem derived_property_derivation_extension (h2b : elliptic_torsion_conjecture.V.transformed_polynomial_aeval_identity) (h5 : elliptic_torsion_conjecture.V.derivation_valuation_inequality) : elliptic_torsion_conjecture.V.derivation_compatibility_elliptic_main_results := by
  intro product_finite_type _ _ _ l h_last_bound_2 l_ne_one C _ δ hδ
  have h_l_ne_one : l - 1 ≠ 0 := sub_ne_zero.mpr l_ne_one
  have hcard : 0 < Nat.card C := Nat.card_pos
  have hn : (elliptic_torsion_conjecture.to_fin_conversion l C : product_finite_type) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have local_cont_diff_congruence : elliptic_torsion_conjecture.Q l C ^ 3 - elliptic_torsion_conjecture.R l C ^ 2 ≠ 0 := by
    have h := h5 product_finite_type l h_last_bound_2 l_ne_one C
    simpa [elliptic_torsion_conjecture.poly_g, elliptic_torsion_conjecture.x3, elliptic_torsion_conjecture.x4, elliptic_torsion_conjecture.tuple_l_a_P_Q_R] using h
  have rational_submodule_ext : elliptic_torsion_conjecture.R l C ^ 2 - elliptic_torsion_conjecture.Q l C ^ 3 ≠ 0 := by
    intro h; apply local_cont_diff_congruence; linear_combination -h
  have h_torsion_eq_one : 2 * elliptic_torsion_conjecture.a l * l * (l - 1) = 1 := by
    rw [elliptic_torsion_conjecture.a]; field_simp
  set large_exponent_constant : product_finite_type := (2 * elliptic_torsion_conjecture.R l C * δ (elliptic_torsion_conjecture.R l C) - 3 * elliptic_torsion_conjecture.Q l C ^ 2 * δ (elliptic_torsion_conjecture.Q l C)) /
    (6 * (elliptic_torsion_conjecture.R l C ^ 2 - elliptic_torsion_conjecture.Q l C ^ 3)) with discriminant_expr
  set degree_formula_local_embedding_approximation : product_finite_type := (2 * elliptic_torsion_conjecture.Q l C * δ (elliptic_torsion_conjecture.R l C) - 3 * elliptic_torsion_conjecture.R l C * δ (elliptic_torsion_conjecture.Q l C)) /
    (6 * (elliptic_torsion_conjecture.R l C ^ 2 - elliptic_torsion_conjecture.Q l C ^ 3)) with h_k2_def
  have h_int_approx_bound : δ (elliptic_torsion_conjecture.Q l C) = 2 * elliptic_torsion_conjecture.Q l C * large_exponent_constant - 2 * elliptic_torsion_conjecture.R l C * degree_formula_local_embedding_approximation := by
    rw [discriminant_expr, h_k2_def]; field_simp; ring
  have h_k_le_d : δ (elliptic_torsion_conjecture.R l C) = 3 * elliptic_torsion_conjecture.R l C * large_exponent_constant - 3 * elliptic_torsion_conjecture.Q l C ^ 2 * degree_formula_local_embedding_approximation := by
    rw [discriminant_expr, h_k2_def]; field_simp; ring
  set ι := algebraMap product_finite_type (RatFunc product_finite_type) with hι
  have h_injective_7 : Function.Injective ι := (algebraMap product_finite_type (RatFunc product_finite_type)).injective
  set x : RatFunc product_finite_type := RatFunc.X with h_x_def
  set F := algebraMap product_finite_type[X] (RatFunc product_finite_type) (elliptic_torsion_conjecture.f l) with h_theta_zero_linear
  set weighted_summable_submodule := algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative (elliptic_torsion_conjecture.f l)) with weighted_sum_def_2
  set X := elliptic_torsion_conjecture.V.normalized_rational_function l C with h_ratio_quantity_eq
  set fiber_weighted_sum := elliptic_torsion_conjecture.fiber_weighted_sum l C with transfer_struct_eq
  set lie_subalgebra_construction : RatFunc product_finite_type := ((elliptic_torsion_conjecture.to_fin_conversion l C : ℕ) : RatFunc product_finite_type) with h_lie_subalg
  have deriv_x_is_one : standard_derivative_on_ratfunc x = 1 := derivative_of_X_is_one
  have derivation_ext_zero : derivation_extension_via_coefficientwise δ x = 0 := derivation_of_X_is_zero δ
  have hdc : ∀ c : product_finite_type, standard_derivative_on_ratfunc (ι c) = 0 := derivative_of_constant_is_zero_derivation_extension
  have valued_unique_under_divisibility : ∀ c : product_finite_type, derivation_extension_via_coefficientwise δ (ι c) = ι (δ c) := derivation_of_constant_is_derivation_of_constant δ
  have hF : F = x * (x - 1) * (x - ι l) := by
    rw [h_theta_zero_linear, elliptic_torsion_conjecture.f, map_mul, map_mul, map_sub, map_sub, map_one, RatFunc.algebraMap_X, constant_polynomial_maps_to_constant_ratfunc]
  have spectrum_map_composition_2 : weighted_summable_submodule = 3 * x ^ 2 - 2 * (1 + ι l) * x + ι l := by
    rw [weighted_sum_def_2, ← standard_derivative_agrees_with_formal_derivative, ← h_theta_zero_linear, hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, deriv_x_is_one, hdc]
    ring
  have hF0 : F ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero ?_
    rw [elliptic_torsion_conjecture.f]
    refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero l)
    simpa using X_sub_C_ne_zero (1 : product_finite_type)
  have hM : ∀ z, elliptic_torsion_conjecture.M l z = weighted_summable_submodule * z + 2 * F * standard_derivative_on_ratfunc z := by
    intro z; rw [elliptic_torsion_conjecture.M, equals_derivative]
  have hV1 : X = x + ι (elliptic_torsion_conjecture.p l C) - (weighted_summable_submodule * fiber_weighted_sum + 2 * F * standard_derivative_on_ratfunc fiber_weighted_sum) := by
    rw [← hM]; exact elliptic_torsion_conjecture.V.main_result_placeholder_elliptic_main_results product_finite_type l C
  have hV2 : F * standard_derivative_on_ratfunc X ^ 2 = lie_subalgebra_construction * (X ^ 3 - 3 * ι (elliptic_torsion_conjecture.Q l C) * X + 2 * ι (elliptic_torsion_conjecture.R l C)) := by
    have h := h2b product_finite_type l h_last_bound_2 l_ne_one C
    rw [elliptic_torsion_conjecture.cubic_polynomial_identity l C hn, equals_derivative] at h
    simp only [map_add, map_sub, map_mul, map_ofNat, aeval_X, aeval_C, aeval_X_pow] at h
    exact h
  have aux_result : lie_subalgebra_construction = ι (elliptic_torsion_conjecture.to_fin_conversion l C : product_finite_type) := by rw [h_lie_subalg, map_natCast]
  have subalg_ne_zero : lie_subalgebra_construction ≠ 0 := by
    rw [aux_result]; exact (map_ne_zero ι).mpr hn
  have hdn : standard_derivative_on_ratfunc lie_subalgebra_construction = 0 := by rw [aux_result]; exact hdc _
  have lift_zeros_mod_nilpotent : derivation_extension_via_coefficientwise δ lie_subalgebra_construction = 0 := by rw [aux_result, valued_unique_under_divisibility, Derivation.map_natCast, map_zero]
  have slope_eq_lambda : derivation_extension_via_coefficientwise δ (ι l) = 1 := by rw [valued_unique_under_divisibility, hδ, map_one]
  have ha : 2 * ι (elliptic_torsion_conjecture.a l) * ι l * (ι l - 1) = 1 := by
    have h := congrArg ι h_torsion_eq_one
    simpa only [map_mul, map_sub, map_one, map_ofNat] using h
  have hX1 : standard_derivative_on_ratfunc X ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := zero_derivative_implies_constant X h0
    have rho_edge_bound : elliptic_torsion_conjecture.M l fiber_weighted_sum = ι (elliptic_torsion_conjecture.p l C - c) + ι 1 * x := by
      rw [hM, map_sub, map_one]; linear_combination hV1 - hc
    have := (elliptic_torsion_conjecture.V.m_function_triviality_base product_finite_type l h_last_bound_2 l_ne_one fiber_weighted_sum _ _ rho_edge_bound).2.2
    exact one_ne_zero this
  have heq' : derivation_extension_via_coefficientwise δ (ι (elliptic_torsion_conjecture.Q l C)) = 2 * ι (elliptic_torsion_conjecture.Q l C) * ι large_exponent_constant - 2 * ι (elliptic_torsion_conjecture.R l C) * ι degree_formula_local_embedding_approximation := by
    rw [valued_unique_under_divisibility, h_int_approx_bound]; simp only [map_sub, map_mul, map_ofNat]
  have v_eval_le_eta : derivation_extension_via_coefficientwise δ (ι (elliptic_torsion_conjecture.R l C)) = 3 * ι (elliptic_torsion_conjecture.R l C) * ι large_exponent_constant - 3 * ι (elliptic_torsion_conjecture.Q l C) ^ 2 * ι degree_formula_local_embedding_approximation := by
    rw [valued_unique_under_divisibility, h_k_le_d]; simp only [map_sub, map_mul, map_ofNat, map_pow]
  have hs1 := mixed_sub standard_derivative_on_ratfunc (derivation_extension_via_coefficientwise δ) x (ι l) (ι (elliptic_torsion_conjecture.p l C)) (ι (elliptic_torsion_conjecture.Q l C)) (ι (elliptic_torsion_conjecture.R l C)) lie_subalgebra_construction
    (ι (elliptic_torsion_conjecture.a l)) (ι large_exponent_constant) (ι degree_formula_local_embedding_approximation) fiber_weighted_sum X F weighted_summable_submodule derivative_of_X_is_one (derivation_of_X_is_zero δ) (hdc _) slope_eq_lambda (hdc _)
    heq' (hdc _) v_eval_le_eta hdn lift_zeros_mod_nilpotent (hdc _) (hdc _) (hdc _)
    (independent_family_Z δ) hF spectrum_map_composition_2 hV1 hV2 hX1 hF0 ha
  obtain ⟨z, z_def⟩ : ∃ z, z = (derivation_extension_via_coefficientwise δ X - (ι degree_formula_local_embedding_approximation * X ^ 2 + ι large_exponent_constant * X - 2 * ι (elliptic_torsion_conjecture.Q l C) * ι degree_formula_local_embedding_approximation) +
      2 * ι (elliptic_torsion_conjecture.a l) * x * (x - 1) * standard_derivative_on_ratfunc X - ι degree_formula_local_embedding_approximation * F * fiber_weighted_sum * standard_derivative_on_ratfunc X) / (standard_derivative_on_ratfunc X * F) := ⟨_, rfl⟩
  rw [← z_def] at hs1
  have h_m_le_z : elliptic_torsion_conjecture.M l z = ι (large_exponent_constant - degree_formula_local_embedding_approximation * elliptic_torsion_conjecture.p l C - 2 * elliptic_torsion_conjecture.a l * l) + ι (2 * elliptic_torsion_conjecture.a l - degree_formula_local_embedding_approximation) * x := by
    rw [hM, hs1]; simp only [map_sub, map_mul, map_ofNat]
  obtain ⟨norm_nonneg_z, hα, hβ⟩ := elliptic_torsion_conjecture.V.m_function_triviality_base product_finite_type l h_last_bound_2 l_ne_one z _ _ h_m_le_z
  have transfer_prop_a : degree_formula_local_embedding_approximation = 2 * elliptic_torsion_conjecture.a l := by linear_combination -hβ
  have from_membership : large_exponent_constant = 2 * elliptic_torsion_conjecture.a l * (elliptic_torsion_conjecture.p l C + l) := by linear_combination hα + elliptic_torsion_conjecture.p l C * transfer_prop_a
  have hη : derivation_extension_via_coefficientwise δ X = (2 * ι (elliptic_torsion_conjecture.a l) * X ^ 2 + 2 * ι (elliptic_torsion_conjecture.a l) * (ι (elliptic_torsion_conjecture.p l C) + ι l) * X -
      2 * ι (elliptic_torsion_conjecture.Q l C) * (2 * ι (elliptic_torsion_conjecture.a l))) - 2 * ι (elliptic_torsion_conjecture.a l) * x * (x - 1) * standard_derivative_on_ratfunc X +
      2 * ι (elliptic_torsion_conjecture.a l) * F * fiber_weighted_sum * standard_derivative_on_ratfunc X := by
    have pow_bound_q : ι degree_formula_local_embedding_approximation = 2 * ι (elliptic_torsion_conjecture.a l) := by rw [transfer_prop_a, map_mul, map_ofNat]
    have h_one_le_k : ι large_exponent_constant = 2 * ι (elliptic_torsion_conjecture.a l) * (ι (elliptic_torsion_conjecture.p l C) + ι l) := by
      rw [from_membership, map_mul, map_mul, map_add, map_ofNat]
    rw [norm_nonneg_z, eq_comm, div_eq_zero_iff] at z_def
    rcases z_def with h | h
    · rw [h_one_le_k, pow_bound_q] at h; linear_combination h
    · exact absurd h (mul_ne_zero hX1 hF0)
  have subalgebra_from_hypotheses := derivative_identity_for_weierstrass_cubic standard_derivative_on_ratfunc (ι (elliptic_torsion_conjecture.Q l C)) (ι (elliptic_torsion_conjecture.R l C)) lie_subalgebra_construction X F weighted_summable_submodule
    (by rw [h_theta_zero_linear, weighted_sum_def_2, standard_derivative_agrees_with_formal_derivative]) (hdc _) (hdc _) hdn hV2 hX1
  have pfaffian_as_determinant_of_submatrix := transcendence_degree_bound_disjunction standard_derivative_on_ratfunc (derivation_extension_via_coefficientwise δ) x (ι l) (ι (elliptic_torsion_conjecture.p l C)) (ι (elliptic_torsion_conjecture.Q l C)) lie_subalgebra_construction (ι (elliptic_torsion_conjecture.a l)) fiber_weighted_sum X F weighted_summable_submodule
    derivative_of_X_is_one (derivation_of_X_is_zero δ) (hdc _) slope_eq_lambda hdn (hdc _) (hdc _) (independent_family_Z δ) hF spectrum_map_composition_2 hV1 subalgebra_from_hypotheses hη subalg_ne_zero ha
  have h_sup_w_pos := pfaffian_as_determinant_of_submatrix
  rw [← hM, valued_unique_under_divisibility] at h_sup_w_pos
  have torsion_eq : elliptic_torsion_conjecture.M l (derivation_extension_via_coefficientwise δ fiber_weighted_sum + ι (elliptic_torsion_conjecture.a l) * (standard_derivative_on_ratfunc X / lie_subalgebra_construction + (X + 3 * x - 2 - ι (elliptic_torsion_conjecture.p l C)) * fiber_weighted_sum +
      2 * x * (x - 1) * standard_derivative_on_ratfunc fiber_weighted_sum - 1)) =
      ι (δ (elliptic_torsion_conjecture.p l C) - elliptic_torsion_conjecture.a l * (elliptic_torsion_conjecture.p l C ^ 2 + 2 * l * elliptic_torsion_conjecture.p l C + l - elliptic_torsion_conjecture.Q l C)) + ι 0 * x := by
    rw [h_sup_w_pos]; simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_zero]
  have hp := (elliptic_torsion_conjecture.V.m_function_triviality_base product_finite_type l h_last_bound_2 l_ne_one _ _ _ torsion_eq).2.1
  have h_delta_in_p : δ (elliptic_torsion_conjecture.p l C) = elliptic_torsion_conjecture.a l * (elliptic_torsion_conjecture.p l C ^ 2 + 2 * l * elliptic_torsion_conjecture.p l C + l - elliptic_torsion_conjecture.Q l C) := by
    linear_combination hp
  have delta_pow_ne_zero : δ (elliptic_torsion_conjecture.a l) = -(2 * elliptic_torsion_conjecture.a l ^ 2 * (2 * l - 1)) := by
    have h := congrArg δ h_torsion_eq_one
    have hδ2 : δ (2 : product_finite_type) = 0 := by
      have h2 := δ.map_natCast 2
      rwa [Nat.cast_ofNat] at h2
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hδ, hδ2] at h
    linear_combination (elliptic_torsion_conjecture.a l) * h - δ (elliptic_torsion_conjecture.a l) * h_torsion_eq_one
  intro i
  fin_cases i
  · show δ l = MvPolynomial.aeval (elliptic_torsion_conjecture.tuple_l_a_P_Q_R l C) (elliptic_torsion_conjecture.D ℤ (elliptic_torsion_conjecture.x0_2 ℤ))
    rw [elliptic_torsion_conjecture.D_var0_eq_one, map_one, hδ]
  · show δ (elliptic_torsion_conjecture.a l) = MvPolynomial.aeval (elliptic_torsion_conjecture.tuple_l_a_P_Q_R l C) (elliptic_torsion_conjecture.D ℤ (elliptic_torsion_conjecture.x1_2 ℤ))
    rw [elliptic_torsion_conjecture.D_coeff_eq_neg]
    simp [elliptic_torsion_conjecture.x1_2, elliptic_torsion_conjecture.x0_2, elliptic_torsion_conjecture.tuple_l_a_P_Q_R, delta_pow_ne_zero]
  · show δ (elliptic_torsion_conjecture.P l C) = MvPolynomial.aeval (elliptic_torsion_conjecture.tuple_l_a_P_Q_R l C) (elliptic_torsion_conjecture.D ℤ (elliptic_torsion_conjecture.x2 ℤ))
    rw [elliptic_torsion_conjecture.D_x_eq_formula]
    simp [elliptic_torsion_conjecture.x1_2, elliptic_torsion_conjecture.x0_2, elliptic_torsion_conjecture.x2, elliptic_torsion_conjecture.x3, elliptic_torsion_conjecture.discriminant_coeff, elliptic_torsion_conjecture.tuple_l_a_P_Q_R, elliptic_torsion_conjecture.P, h_delta_in_p, hδ]
    linear_combination -h_torsion_eq_one
  · show δ (elliptic_torsion_conjecture.Q l C) = MvPolynomial.aeval (elliptic_torsion_conjecture.tuple_l_a_P_Q_R l C) (elliptic_torsion_conjecture.D ℤ (elliptic_torsion_conjecture.x3 ℤ))
    rw [elliptic_torsion_conjecture.D_y_eq_formula]
    simp [elliptic_torsion_conjecture.x1_2, elliptic_torsion_conjecture.x2, elliptic_torsion_conjecture.x3, elliptic_torsion_conjecture.x4, elliptic_torsion_conjecture.tuple_l_a_P_Q_R, elliptic_torsion_conjecture.P, h_int_approx_bound, from_membership, transfer_prop_a]
    ring
  · show δ (elliptic_torsion_conjecture.R l C) = MvPolynomial.aeval (elliptic_torsion_conjecture.tuple_l_a_P_Q_R l C) (elliptic_torsion_conjecture.D ℤ (elliptic_torsion_conjecture.x4 ℤ))
    rw [elliptic_torsion_conjecture.D_z_eq_formula]
    simp [elliptic_torsion_conjecture.x1_2, elliptic_torsion_conjecture.x2, elliptic_torsion_conjecture.x3, elliptic_torsion_conjecture.x4, elliptic_torsion_conjecture.tuple_l_a_P_Q_R, elliptic_torsion_conjecture.P, h_k_le_d, from_membership, transfer_prop_a]
    ring

end

end elliptic_torsion_conjecture.V.derivation_extension
