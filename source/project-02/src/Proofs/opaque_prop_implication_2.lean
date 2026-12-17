import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

theorem opaque_prop_implication_o : prop_implication_o_main_implication_framework := by
  intro h_level_set_bound lintegral_level_set_bound prop_implication_12 limit
  obtain ⟨c, hc⟩ := prop_implication_12
  refine ⟨c, ?_⟩
  intro n Y _ _ C a Δ φ f M hC hbase h_subharmonic hanti hf hM
  obtain ⟨B, h_le_imp, h_level_set_bound_2, hB⟩ := lintegral_level_set_bound (n + 1) Δ
  have hloc : ∀ k, ∃ F, (C.restrict_embedding_to_smaller_subalgebra (B k)).monodromy_around_circle F ∧
      (∀ x, C.p x ∈ B k → cross_rel a (C.p x) = 0 → F x = f x) ∧
      ∫⁻ x in C.p ⁻¹' B k, wt F (φ k + 2 • C.α) x ∂C.μ ≤
        c * ENNReal.ofReal (1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation a) * M := fun k =>
    hc n Y C a (B k) (φ k) f M hC (hB k).1 (hB k).2.1 (by rw [hbase]; exact (hB k).2.2)
      (h_subharmonic k) hf (hM k)
  choose F h_f_property_2 h_f_eq_enreal integrable_on_prod using hloc
  have germ_eq_f := h_level_set_bound.germ (n + 1) Y C hC
  have h_continuous_at_2 : Continuous C.α := by
    have hp : Continuous C.p := hC.cont
    refine Continuous.log (by unfold main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation; fun_prop) (fun x => ?_)
    have : 0 ≤ main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (C.p x) :=
      Finset.sum_nonneg (fun i _ => sq_nonneg ‖C.p x i‖)
    linarith
  have hcont : ∀ k, ContinuousOn (φ k + 2 • C.α) C.image_subring := fun k =>
    ((germ_eq_f.smooth ℝ (φ k) (h_subharmonic k).1).1).add (h_continuous_at_2.const_smul 2).continuousOn
  have m_ne_top : c * ENNReal.ofReal (1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation a) * (M : ENNReal) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp)) (by simp)
  obtain ⟨G, ν, hν, hG, hlim, hint⟩ := limit (n + 1) Y C B (fun k => φ k + 2 • C.α) F
    (c * ENNReal.ofReal (1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation a) * M) hC h_le_imp (fun k => (hB k).1.1)
    (h_level_set_bound_2.trans hbase.symm) hcont (fun i j hij => add_le_add (hanti hij) le_rfl) m_ne_top
    (fun k => ⟨h_f_property_2 k, integrable_on_prod k⟩)
  refine ⟨G, hG, ?_, hint⟩
  intro x hx h0
  have hx' : C.p x ∈ ⋃ k, B k := by rw [h_level_set_bound_2, ← hbase]; exact hx
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 hx'
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ j in Filter.atTop, f x = F (ν j) x := by
    filter_upwards [Filter.eventually_ge_atTop k₀] with j hj
    exact (h_f_eq_enreal (ν j) x (h_le_imp (hj.trans (hν.id_le j)) hk₀) h0).symm
  exact tendsto_nhds_unique (hlim x hx) (tendsto_const_nhds.congr' homogeneous_form_eval_diophantine_approximation_main_2)

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
