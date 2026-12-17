import Proofs.smooth_complex_operators

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open indexed_product_type

theorem extended_hypotheses_imply_levi_division : extended_hypotheses_spectral_sl2_analytic_3 → asymptotic_levi_division_property := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ left_kernel_of_one_minus_eps
  have sum_is_type_fn : ∀ l, smooth_chart_with_positive_determinant (c l) := fun l => ((H.D1 n Z).1 _ (hp.c_prime_is_valid l)).1
  have t1 : ∀ l, compact_support_smooth (A l) (rho_mul_inv_eq_one V (χ l)) := fun l => scalar_map_preserves_predicate (hp.test l)
  have specialized_dimension : ∀ l, compact_support_smooth (A l) (half_rank G (χ l)) := fun l => derivative_composed_preserves_predicate (hp.test l)
  choose C0 p0 h0 using fun l => H.eisenstein_lambert_series n V G Z K (c l) (A l) _ _ (sum_is_type_fn l) (hp.sub l) (t1 l) (t1 l)
  choose C1 p1 h1 using fun l => H.eisenstein_lambert_series n V G Z K (c l) (A l) _ _ (sum_is_type_fn l) (hp.sub l) (specialized_dimension l) (t1 l)
  choose main_rank_bound p2 h2 using fun l => H.eisenstein_lambert_series n V G Z K (c l) (A l) _ _ (sum_is_type_fn l) (hp.sub l) (t1 l) (specialized_dimension l)
  obtain ⟨C, h5⟩ := H.valuation_integrality_spectral.2 n V G κ hκ
  intro ε hε
  have ev : ∀ M : ℝ, ∀ᶠ k : ℕ in atTop, M * (1 / ((k : ℝ) + 1)) ≤ ε := fun M =>
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M).eventually (eventually_le_nhds (by simpa using hε))
  have part : ∀ u : Z.M → V, ∑ l, comp_linear_map_distrib G (c l) (rho_mul_inv_eq_one V (χ l)) id (rho_mul_inv_eq_one V (χ l)) u = u := fun u => by
    funext x
    have : ∀ l, comp_linear_map_distrib G (c l) (rho_mul_inv_eq_one V (χ l)) id (rho_mul_inv_eq_one V (χ l)) u x = (c l).source.indicator (fun x => χ l (c l x) ^ 2) x • u x := fun l => by
      by_cases h : x ∈ (c l).source
      · have := (((H.D2 n V G Z).1 u x).2 (c l) (sum_is_type_fn l) h).1
        simp only [comp_linear_map_distrib, clifford_module_structure.ext, Set.indicator_of_mem h, id, rho_mul_inv_eq_one, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
          ContinuousLinearMap.map_smul_of_tower, ← this, smul_smul, sq]
      · simp only [comp_linear_map_distrib, clifford_module_structure.ext, Set.indicator_of_notMem h, zero_smul]
    rw [Finset.sum_apply, Finset.sum_congr rfl fun l _ => this l, ← Finset.sum_smul, hp.sum, one_smul]
  filter_upwards [ev ((∑ l, C0 l) * |C|), ev ((∑ l, (main_rank_bound l + C1 l)) * |C|)] with k index_three box_power
  have coefficient_true_branch : bounded_linear_operator (G.hom κ (1 / ((k : ℝ) + 1))) (|C| * (1 / ((k : ℝ) + 1))) := fun A f hf =>
    have := h5 _ (sqrt_expression_nr k) A f hf
    ⟨⟨_, this.2.1⟩, this.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (sqrt_expression_nr k).le)
      (Real.sqrt_nonneg _)), fun A' f' a hf' => (this.2.2.2.2.2.2.2 A' f' a hf').2.1⟩
  have pos := mul_nonneg (abs_nonneg C) (sqrt_expression_nr k).le
  choose covering_property_fast_growing_bounds_algebraic n0 e0 using fun l => h0 l _ _ pos coefficient_true_branch
  choose eigenvalue_condition_pullback n1 e1 using fun l => h1 l _ _ pos coefficient_true_branch
  choose homogeneous_valuation_norm_bounds real_combined_power_bound e2 using fun l => h2 l _ _ pos coefficient_true_branch
  refine ⟨∑ l, covering_property_fast_growing_bounds_algebraic l, ∑ l, (homogeneous_valuation_norm_bounds l - eigenvalue_condition_pullback l), (norm_sum_le_of_le _ fun l _ => n0 l).trans ?_,
    (norm_sum_le_of_le _ fun l _ => norm_sub_le_of_le (real_combined_power_bound l) (n1 l)).trans ?_, fun u => K.inj ?_⟩
  · rwa [← Finset.sum_mul, ← mul_assoc]
  · simp only [← add_mul]
    rwa [← Finset.sum_mul, ← mul_assoc]
  · have e : ∀ l, comp_linear_map_distrib G (c l) (rho_mul_inv_eq_one V (χ l)) (mollified_function_spectral_sl2_analytic κ (1 / ((k : ℝ) + 1))) (rho_mul_inv_eq_one V (χ l)) (K.ι u) -
        comp_linear_map_distrib G (c l) (rho_mul_inv_eq_one V (χ l)) id (rho_mul_inv_eq_one V (χ l)) (K.ι u) = K.ι (K.d (covering_property_fast_growing_bounds_algebraic l u) + covering_property_fast_growing_bounds_algebraic l (K.d u) + (homogeneous_valuation_norm_bounds l - eigenvalue_condition_pullback l) u) := fun l => by
      have q := (h5 _ (sqrt_expression_nr k) _ _ (rep_preserves_admissibility H K (sum_is_type_fn l) (hp.sub l) (t1 l) u)).2.2.2.2.2.2.1
      rw [ContinuousLinearMap.sub_apply, map_add, map_add, map_sub,
        derivative_of_integral_decomposition H K (sum_is_type_fn l) (hp.sub l) (hp.test l) (t1 l) (fderiv_satisfies coefficient_true_branch) (e0 l u), e0, e1, e2,
        integral_additivity_in_F (F := mollified_function_spectral_sl2_analytic κ (1 / ((k : ℝ) + 1))) (F₁ := fun f => G.vec_val_eq_is_prop (G.hom κ (1 / ((k : ℝ) + 1)) f) + G.hom κ (1 / ((k : ℝ) + 1)) (G.vec_val_eq_is_prop f))
          (F₂ := id) (eq_add_of_sub_eq q),
        integral_additivity_in_F (F := fun f => G.vec_val_eq_is_prop (G.hom κ (1 / ((k : ℝ) + 1)) f) + G.hom κ (1 / ((k : ℝ) + 1)) (G.vec_val_eq_is_prop f))
          (F₁ := fun f => G.vec_val_eq_is_prop (G.hom κ (1 / ((k : ℝ) + 1)) f)) (F₂ := fun f => G.hom κ (1 / ((k : ℝ) + 1)) (G.vec_val_eq_is_prop f)) rfl,
        integral_of_composed_derivative H K (sum_is_type_fn l) (hp.sub l) (hp.test l) (fderiv_satisfies coefficient_true_branch)]
      abel
    change K.ι (J k u - u) = K.ι (K.d ((∑ l, covering_property_fast_growing_bounds_algebraic l) u) + (∑ l, covering_property_fast_growing_bounds_algebraic l) (K.d u) + (∑ l, (homogeneous_valuation_norm_bounds l - eigenvalue_condition_pullback l)) u)
    rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum K.d,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, map_sum, ← Finset.sum_congr rfl fun l _ => e l, Finset.sum_sub_distrib,
      part, map_sub, left_kernel_of_one_minus_eps]

end ideal_saturation_main_theorems.spectral_sl2_analytic
