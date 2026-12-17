import Proofs.local_analytic_factorization
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
theorem locally_constant_and_vanishing_kernel_construction : extended_hypothesis_bundle → induction_on_construction fun _ J _ _ _ D => approx_def.const J D.ν ∧ approx_def.map_ne_zero_2 J D.ϑ := by
  intro o σ J J' _ _ D hD
  refine ⟨fun p U G G' P hc y hy => ?_, fun p U G G' P hc y hy z => ?_⟩
  · have h := fun t ht => (hD (G' t) (o.zeta_theta_valuation_subring _ _ _ _ 0 0 J' U G' hc.top t ht)).2.2 (G t) (P t) (hc.patch t ht)
    obtain ⟨O, measurable_option_wrap, over_spec, Φ, μ', mt, -, tr⟩ := o.linear_dependence_coefficient_bound σ J J' D hD p U G G' P hc y hy
    obtain ⟨k, O', θ', x, approximation_bound_5, hi, rk⟩ := o.cardinality_degree_inequality σ J J' D hD p U G G' P hc y hy
    filter_upwards [tr, mt.isOpen.mem_nhds measurable_option_wrap, hi.isOpen.mem_nhds approximation_bound_5] with t a b c
    have rel_iff_char_equiv := (o.eval_subst_valuation _ _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt ⟨t, b⟩).1
    rw [matrix_step_function_data_structure.ν, matrix_step_function_data_structure.ν, (rk t c).1, (rk y approximation_bound_5).1, o.analytic_transfer_linearity _ _ D.𝒢 _ (D.K (G' t)) _ (D.K (G' y)) (Φ ⟨t, b⟩) rel_iff_char_equiv (mt.cls _) σ.r
      (D.γ (G' y) (P y)) (D.γ (G' t) (P t)) fun i => ⟨o.chart_composition_w_operator_smoothness _ _ _ _ _ _ _ _ _ ((h y hy).2.2 i) ((h t (over_spec b)).2.2 i) rel_iff_char_equiv (a b i),
        fun x => (((h y hy).2.2 i).1 x).1, fun x => (((h t (over_spec b)).2.2 i).1 x).1⟩]
  · obtain ⟨pj, -, h⟩ := hD (G' y) (o.zeta_theta_valuation_subring _ _ _ _ 0 0 J' U G' hc.top y hy)
    obtain ⟨bound_card_product_function_space, e⟩ := o.primitive_element σ J J' D hD p U G G' P hc y hy
    have v₀ := (D.K (G' y)).atom_2.1
    have v₁ := (D.K (G' y)).atom_2.2.1
    have weight_sum_equals_fderiv_ratio := fun x => ((o.germ_at_zero _).2.1 _ ((D.Z (G' y)).pos x)).1
    rw [z, norm_zero, zero_pow two_ne_zero] at e
    have e1 := (integral_eq_zero_iff_of_nonneg (fun x => div_nonneg (sq_nonneg _) (weight_sum_equals_fderiv_ratio x).le)
      (bound_card_product_function_space.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 e.symm
    have e2 := (bound_card_product_function_space.ae_eq_iff_eq _ continuous_zero).1 e1
    have phi_preserves_sum_condition : D.Ω (G' y) (P y) = 0 := funext fun x =>
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((div_eq_zero_iff.1 (congrFun e2 x)).resolve_right (weight_sum_equals_fderiv_ratio x).ne'))
    have t := (h (G y) (P y) (hc.patch y hy)).1
    rw [phi_preserves_sum_condition] at t
    exact (o.bounded_height_and_index σ J J' (G y) (G' y) (P y) _ _ (hc.patch y hy) pj).2.1 t

end ideal_saturation_main_theorems.spectral_sl2_analytic
