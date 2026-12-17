import Proofs.smooth_complex_operators

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open indexed_product_type

theorem extended_hypotheses_implies_derivation_commutation : extended_hypotheses_spectral_sl2_analytic_3 → derivation_commutation_on_vectors_property := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ left_kernel_of_one_minus_eps
  have sum_is_type_fn : ∀ l, smooth_chart_with_positive_determinant (c l) := fun l => ((H.D1 n Z).1 _ (hp.c_prime_is_valid l)).1
  have t1 : ∀ l, compact_support_smooth (A l) (rho_mul_inv_eq_one V (χ l)) := fun l => scalar_map_preserves_predicate (hp.test l)
  have specialized_dimension : ∀ l, compact_support_smooth (A l) (half_rank G (χ l)) := fun l => derivative_composed_preserves_predicate (hp.test l)
  choose C0 p0 h0 using fun l => H.eisenstein_lambert_series n V G Z K (c l) (A l) _ _ (sum_is_type_fn l) (hp.sub l) (t1 l) (t1 l)
  intro b hb
  obtain ⟨a, multi_index_sub_add_single, ac⟩ := (H.operator_lift_algebra n V G Z K).2.2.2.1 b hb
  have d3 := fun l y hy => (((H.ring_hom_valuation_descend n V G Z).2.1 (c l) (sum_is_type_fn l) y hy).1 a)
  choose B β tβ eβ using fun l => (H.symmetric_maps_and_von_mangoldt_structure.2 n (V →L[ℂ] V) (A l) (c l).target (G.bundle_endomorphism_rep a (c l)) (hp.test l).1 (c l).open_target (hp.sub l)
    fun y hy => ((d3 l y hy).1 multi_index_sub_add_single).contDiffWithinAt).1
  choose C1 p1 h1 using fun l => H.eisenstein_lambert_series n V G Z K (c l) (A l) _ _ (sum_is_type_fn l) (hp.sub l) (predicate_mul_smooth (specialized_dimension l) (tβ l).2.1).1 (t1 l)
  choose main_rank_bound p2 h2 using fun l => H.eisenstein_lambert_series n V G Z K (c l) (A l) _ _ (sum_is_type_fn l) (hp.sub l) (specialized_dimension l) (predicate_mul_smooth (t1 l) (tβ l).2.1).2
  choose C reduction_coordinate_height_dichotomy using fun l => (H.E6 n V G κ hκ).1 (B l) (β l) (tβ l)
  refine ⟨∑ l, (C0 l * |C l| + C1 l * 1 + main_rank_bound l * 1), fun k u => ?_⟩
  have tm := mollifier_bounded_by_one H G hκ (sqrt_expression_nr k)
  have reduction_coordinate_height_dichotomy := fun l => reduction_coordinate_height_dichotomy l _ (sqrt_expression_nr k)
  have left_kernel_of_one_minus_eps := @operator_J_as_sum_of_X _ _ _ _ _ _ K _ _ _ _ _ left_kernel_of_one_minus_eps k
  generalize (mollified_function_spectral_sl2_analytic κ (1 / ((k : ℝ) + 1)) : (E n → V) → E n → V) = M at tm reduction_coordinate_height_dichotomy left_kernel_of_one_minus_eps
  have lF : ∀ l, linear_constraints fun f y => β l y (M f y) - M (fun z => β l z (f z)) y := fun l A f hf => by
    obtain ⟨⟨D, hD⟩, -, lin⟩ := tm A f hf
    obtain ⟨⟨D', hD'⟩, -, eqv_preserves_nonpositivity⟩ := tm _ _ (predicate_composition_complex_linear_operator_smoothness (tβ l) hf.2.1)
    refine ⟨⟨_, predicate_sub_complex_linear_operator_smoothness (predicate_composition_complex_linear_operator_smoothness (tβ l) hD.2.1) hD'⟩, fun A' f' t hf' => ?_⟩
    have : (fun z => β l z ((t • f + f') z)) = t • (fun z => β l z (f z)) + fun z => β l z (f' z) := by
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    funext y
    change β l y (M (t • f + f') y) - M (fun z => β l z ((t • f + f') z)) y = _
    rw [this, lin A' f' t hf', eqv_preserves_nonpositivity _ _ t (predicate_composition_complex_linear_operator_smoothness (tβ l) hf'.2.1)]
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_sub]
    abel
  choose zero_not_in_domain_I n0 e0 using fun l => h0 l _ 1 zero_le_one tm
  choose torsion_bound_explicit n1 e1 using fun l => h1 l _ 1 zero_le_one tm
  choose valuation_shifted_count real_combined_power_bound e2 using fun l => h2 l _ 1 zero_le_one tm
  choose place_wise_height_bound degree_triple phi_preserves_sum_condition using fun l => h0 l _ _ (abs_nonneg (C l)) (derivative_composition_bounded (G := G) H (lF l) (reduction_coordinate_height_dichotomy l))
  have sp : ∀ l α, comp_linear_map_distrib G (c l) α (fun f y => β l y (M f y)) (rho_mul_inv_eq_one V (χ l)) (K.ι u) =
      comp_linear_map_distrib G (c l) α (fun f y => β l y (M f y) - M (fun z => β l z (f z)) y) (rho_mul_inv_eq_one V (χ l)) (K.ι u) +
        comp_linear_map_distrib G (c l) α (fun f => M fun z => β l z (f z)) (rho_mul_inv_eq_one V (χ l)) (K.ι u) := fun l α =>
    integral_additivity_in_F (funext fun y => (sub_add_cancel _ _).symm)
  have field_extension_valuation_closure : ∀ l, K.ι (b (zero_not_in_domain_I l u)) = comp_linear_map_distrib G (c l) (rho_mul_inv_eq_one V (χ l)) (fun f y => β l y (M f y)) (rho_mul_inv_eq_one V (χ l)) (K.ι u) := fun l => by
    funext x
    rw [ac, e0]
    unfold comp_linear_map_distrib clifford_module_structure.ext
    by_cases h : x ∈ (c l).source
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      by_cases hx : c l x ∈ A l
      · have g2 := H.G2 n V G
        have one : G.Γ (continuous_linear_map (c l) (c l x)) * G.Γ (toP (c l) (c l x)) = 1 := by
          rw [← g2.2.1, ((H.D1 n Z).2.2.1 (c l) (sum_is_type_fn l) _ (hp.sub l hx)).1, g2.1]
        have : G.Γ (continuous_linear_map (c l) (c l x)) * β l (c l x) = a x * G.Γ (continuous_linear_map (c l) (c l x)) := by
          rw [eβ l _ hx, clifford_module_structure.bundle_endomorphism_rep, (c l).left_inv h, ← mul_assoc, ← mul_assoc, one, one_mul]
        simp only [rho_mul_inv_eq_one, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.map_smul_of_tower]
        rw [← ContinuousLinearMap.mul_apply (a x), ← this, ContinuousLinearMap.mul_apply]
      · simp only [(t1 l).2.2 _ hx, ContinuousLinearMap.zero_apply, map_zero]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, map_zero]
  have existence_of_t_and_pi : ∀ l, K.ι (zero_not_in_domain_I l (b u)) = comp_linear_map_distrib G (c l) (rho_mul_inv_eq_one V (χ l)) (fun f => M fun z => β l z (f z)) (rho_mul_inv_eq_one V (χ l)) (K.ι u) := fun l => by
    have : (fun z => rho_mul_inv_eq_one V (χ l) z (G.rep (K.ι (b u)) (c l) z)) = fun z => β l z (rho_mul_inv_eq_one V (χ l) z (G.rep (K.ι u) (c l) z)) := by
      funext z
      by_cases hz : z ∈ A l
      · rw [show K.ι (b u) = fun x => a x (K.ι u x) from funext (ac u), (d3 l z (hp.sub l hz)).2.1 (K.ι u), eβ l z hz]
        simp only [rho_mul_inv_eq_one, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.map_smul_of_tower]
      · simp only [(t1 l).2.2 _ hz, ContinuousLinearMap.zero_apply, map_zero]
    rw [e0]
    unfold comp_linear_map_distrib
    rw [this]
  have e : ∀ l, K.d (b (zero_not_in_domain_I l u) - zero_not_in_domain_I l (b u)) = (place_wise_height_bound l + torsion_bound_explicit l - valuation_shifted_count l) u := fun l => K.inj (by
    rw [derivative_of_integral_decomposition H K (sum_is_type_fn l) (hp.sub l) (hp.test l) (t1 l) (lF l) (s := u) (by rw [map_sub, field_extension_valuation_closure, existence_of_t_and_pi, sp, add_sub_cancel_right]),
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, map_sub, map_add, e1, e2, phi_preserves_sum_condition, add_sub_assoc]
    exact congrArg _ (eq_sub_of_add_eq (sp l _).symm))
  change ‖K.d (b (J k u) - J k (b u))‖ ≤ _
  rw [left_kernel_of_one_minus_eps e0, left_kernel_of_one_minus_eps e0, map_sum, ← Finset.sum_sub_distrib, map_sum, Finset.sum_congr rfl fun l _ => e l, ← ContinuousLinearMap.sum_apply]
  exact ContinuousLinearMap.le_of_opNorm_le _
    (norm_sum_le_of_le _ fun l _ => norm_sub_le_of_le (norm_add_le_of_le (degree_triple l) (n1 l)) (real_combined_power_bound l)) u

end ideal_saturation_main_theorems.spectral_sl2_analytic
