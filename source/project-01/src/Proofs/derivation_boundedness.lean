import Proofs.smooth_complex_operators

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open indexed_product_type

theorem extended_hypotheses_imply_derivation_boundedness : extended_hypotheses_spectral_sl2_analytic_3 → derivation_boundedness_property := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ left_kernel_of_one_minus_eps
  have sum_is_type_fn : ∀ l, smooth_chart_with_positive_determinant (c l) := fun l => ((H.D1 n Z).1 _ (hp.c_prime_is_valid l)).1
  have t1 : ∀ l, compact_support_smooth (A l) (rho_mul_inv_eq_one V (χ l)) := fun l => scalar_map_preserves_predicate (hp.test l)
  have specialized_dimension : ∀ l, compact_support_smooth (A l) (half_rank G (χ l)) := fun l => derivative_composed_preserves_predicate (hp.test l)
  choose C0 p0 h0 using fun l => H.eisenstein_lambert_series n V G Z K (c l) (A l) _ _ (sum_is_type_fn l) (hp.sub l) (t1 l) (t1 l)
  choose C1 p1 h1 using fun l => H.eisenstein_lambert_series n V G Z K (c l) (A l) _ _ (sum_is_type_fn l) (hp.sub l) (specialized_dimension l) (t1 l)
  choose main_rank_bound p2 h2 using fun l => H.eisenstein_lambert_series n V G Z K (c l) (A l) _ _ (sum_is_type_fn l) (hp.sub l) (t1 l) (specialized_dimension l)
  have tm := fun k => mollifier_bounded_by_one H G hκ (sqrt_expression_nr k)
  choose zero_not_in_domain_I n0 e0 using fun k l => h0 l _ 1 zero_le_one (tm k)
  choose torsion_bound_explicit n1 e1 using fun k l => h1 l _ 1 zero_le_one (tm k)
  choose valuation_shifted_count real_combined_power_bound e2 using fun k l => h2 l _ 1 zero_le_one (tm k)
  have dX := fun k l u => derivative_of_integral_decomposition H K (sum_is_type_fn l) (hp.sub l) (hp.test l) (t1 l) (fderiv_satisfies (tm k)) (e0 k l u)
  refine ⟨⟨∑ l, (C1 l * 1 + main_rank_bound l * 1), fun k u => ?_⟩, fun k => ?_⟩
  · obtain ⟨C, h5⟩ := H.valuation_integrality_spectral.2 n V G κ hκ
    have e : ∀ l, K.d (zero_not_in_domain_I k l u) - zero_not_in_domain_I k l (K.d u) = (torsion_bound_explicit k l + valuation_shifted_count k l) u := fun l => K.inj (by
      rw [map_sub, ContinuousLinearMap.add_apply, map_add, dX, e0, e1, e2,
        integral_congruence_in_F (F := fun f => G.vec_val_eq_is_prop (mollified_function_spectral_sl2_analytic κ (1 / ((k : ℝ) + 1)) f)) (F₁ := fun f => mollified_function_spectral_sl2_analytic κ (1 / ((k : ℝ) + 1)) (G.vec_val_eq_is_prop f))
          (h5 _ (sqrt_expression_nr k) _ _ (rep_preserves_admissibility H K (sum_is_type_fn l) (hp.sub l) (t1 l) u)).2.2.2.2.2.1,
        integral_of_composed_derivative H K (sum_is_type_fn l) (hp.sub l) (hp.test l) (fderiv_satisfies (tm k))]
      abel)
    change ‖K.d (J k u) - J k (K.d u)‖ ≤ _
    rw [operator_J_as_sum_of_X K left_kernel_of_one_minus_eps (e0 k), operator_J_as_sum_of_X K left_kernel_of_one_minus_eps (e0 k), map_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun l _ => e l,
      ← ContinuousLinearMap.sum_apply]
    exact ContinuousLinearMap.le_of_opNorm_le _ (norm_sum_le_of_le _ fun l _ => norm_add_le_of_le (n1 k l) (real_combined_power_bound k l)) u
  · obtain ⟨C, reduction_coordinate_height_dichotomy⟩ := (H.E6 n V G κ hκ).2 _ (sqrt_expression_nr k)
    choose place_wise_height_bound degree_triple phi_preserves_sum_condition using fun l => h0 l _ _ (abs_nonneg C) (derivative_composition_bounded (G := G) H (fderiv_satisfies (tm k)) fun A f hf => (reduction_coordinate_height_dichotomy A f hf).1)
    refine ⟨‖∑ l, (place_wise_height_bound l + torsion_bound_explicit k l)‖, fun u => ?_⟩
    have e : ∀ l, K.d (zero_not_in_domain_I k l u) = (place_wise_height_bound l + torsion_bound_explicit k l) u := fun l => K.inj (by
      rw [ContinuousLinearMap.add_apply, map_add, dX, phi_preserves_sum_condition, e1])
    change ‖K.d (J k u)‖ ≤ _
    rw [operator_J_as_sum_of_X K left_kernel_of_one_minus_eps (e0 k), map_sum, Finset.sum_congr rfl fun l _ => e l, ← ContinuousLinearMap.sum_apply]
    exact ContinuousLinearMap.le_opNorm _ u

end ideal_saturation_main_theorems.spectral_sl2_analytic
