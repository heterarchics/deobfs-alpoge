import Proofs.box_twist_implication_chain

noncomputable section

open Set Filter Topology Metric

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
private lemma log_norm_bounded_by_analytic_order {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (kernel_nonzero : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) : ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      |Real.log (‖f s‖ ^ 2) - (analyticOrderNatAt f 0 : ℝ) * Real.log (‖s‖ ^ 2)| ≤ B := by
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro h
    obtain ⟨s, hs0, hs⟩ := ((analyticOrderAt_eq_top.1 h).filter_mono nhdsWithin_le_nhds |>.and kernel_nonzero).exists
    exact hs hs0
  obtain ⟨g, hg, hg0, hfg⟩ := (hf.analyticOrderNatAt_eq_iff htop).1 rfl
  have hcont : ContinuousAt (fun s => Real.log (‖g s‖ ^ 2)) 0 :=
    (hg.continuousAt.norm.pow 2).log (pow_ne_zero 2 (norm_ne_zero_iff.2 hg0))
  have h1 := Metric.tendsto_nhds.1 hcont.tendsto 1 one_pos
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), g s ≠ 0 := hg.continuousAt.eventually_ne hg0
  refine ⟨|Real.log (‖g 0‖ ^ 2)| + 1, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (h1.and (h2.and hfg)), self_mem_nhdsWithin] with s ⟨hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation_2⟩ hs0
  have h_derivation_7 : s ≠ 0 := hs0
  have hnorm : ‖f s‖ ^ 2 = (‖s‖ ^ 2) ^ analyticOrderNatAt f 0 * ‖g s‖ ^ 2 := by
    rw [h_unit_valuation_2, sub_zero, smul_eq_mul, norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]
  rw [hnorm, Real.log_mul (pow_ne_zero _ (pow_ne_zero 2 (norm_ne_zero_iff.2 h_derivation_7)))
    (pow_ne_zero 2 (norm_ne_zero_iff.2 pfaffian_as_determinant_of_submatrix)), Real.log_pow, add_sub_cancel_left]
  rw [Real.dist_eq] at hs1
  have := abs_sub_abs_le_abs_sub (Real.log (‖g s‖ ^ 2)) (Real.log (‖g 0‖ ^ 2))
  linarith

theorem main_theorem_35 : prop_implication_d_monodromy_covering_lifts := by
  intro f_is_additive admissible_axioms_2 n X _ U T θ a ζ hU hT hθ hζ
  obtain ⟨h_intro_var_5, -, h_witness_78, h_extra_82, h_last_component_29⟩ := hT
  obtain ⟨hVs, -, ⟨h, -, sym_implies, -⟩, infimum_related_value, -⟩ := h_intro_var_5
  obtain ⟨diophantine_homogeneity, -, trans_degree_result⟩ := hζ
  have h_root_of_unity : ∀ i, AnalyticAt ℂ (fun s => ζ s i) 0 := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _ |>.comp diophantine_homogeneity
  have h_valuation_bound_18 : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt ζ s := diophantine_homogeneity.eventually_analyticAt.mono fun s hs => hs.continuousAt
  have h_series_interp : T.V.power_series_interpolation_condition (T.ι ∘ ζ) := by
    refine ⟨?_, fun i => ?_⟩
    · filter_upwards [trans_degree_result, nhdsWithin_le_nhds h_valuation_bound_18] with s hs eval2_homogeneous_scaling_compatible_embedding_lifting
      exact ⟨(h_extra_82.continuousAt (h_witness_78.mem_nhds hs)).comp eval2_homogeneous_scaling_compatible_embedding_lifting, (h_last_component_29 _ hs).1⟩
    · refine (h_root_of_unity i).meromorphicAt.congr ?_
      filter_upwards [trans_degree_result] with s hs
      simp [(h_last_component_29 _ hs).2]
  have h_extra_bound_11 : T.V.Ω ⊆ U.Ω := fun x hx => by rw [sym_implies] at hx; exact hx.1
  have h_bound_inst := (admissible_axioms_2 n X T.V hVs).1 _ h_series_interp
  refine ⟨⟨h_series_interp.1.mono fun s hs => ⟨hs.1, h_extra_bound_11 hs.2⟩, fun i => ?_⟩, ?_⟩
  · have h_chi_mul : U.polynomial_growth_holomorphic fun x => U.p x i := by
      simpa using (f_is_additive.weakly_differentiable_of_norm_bounded n X U hU.1).1 (MvPolynomial.X i)
    exact h_bound_inst.1 _ (infimum_related_value _ h_chi_mul)
  · obtain ⟨C, hC⟩ := hθ
    have H_product_rule : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∏ i, ζ s i ^ a i ≠ 0 :=
      trans_degree_result.mono fun s hs h0 => (hC _ hs).1 (by simp [h0])
    have hB : ∀ i, ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), (a i : ℝ) *
        |Real.log (‖ζ s i‖ ^ 2) - (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ) * Real.log (‖s‖ ^ 2)| ≤ B := by
      intro i
      rcases Nat.eq_zero_or_pos (a i) with h0 | hpos
      · exact ⟨0, Eventually.of_forall fun s => by simp [h0]⟩
      · obtain ⟨B, hB⟩ := log_norm_bounded_by_analytic_order (h_root_of_unity i)
          (H_product_rule.mono fun s hs h0 => hs (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0, hpos.ne'])))
        exact ⟨a i * B, hB.mono fun s hs => mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)⟩
    choose B hB using hB
    refine ⟨C + ∑ i, B i, ?_⟩
    filter_upwards [trans_degree_result, H_product_rule, eventually_all.2 hB] with s hs hp hb
    have hθs := (hC _ hs).2
    have nonvanishing_log_representation : Real.log (‖(∏ i, ζ s i ^ a i)⁻¹‖ ^ 2) = -∑ i, (a i : ℝ) * Real.log (‖ζ s i‖ ^ 2) := by
      rw [norm_inv, inv_pow, Real.log_inv, norm_prod, ← Finset.prod_pow, Real.log_prod]
      · exact congrArg _ (Finset.sum_congr rfl fun i _ => by
          rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Real.log_pow])
      · exact fun i _ => pow_ne_zero 2 (norm_ne_zero_iff.2 (Finset.prod_ne_zero_iff.1 hp i (Finset.mem_univ i)))
    simp only [nonvanishing_log_representation] at hθs
    have key : θ ((T.ι ∘ ζ) s) - (-∑ i, (a i : ℝ) * (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ)) *
        Real.log (‖s‖ ^ 2) = (θ (T.ι (ζ s)) - -∑ i, (a i : ℝ) * Real.log (‖ζ s i‖ ^ 2)) -
          ∑ i, (a i : ℝ) * (Real.log (‖ζ s i‖ ^ 2) -
            (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ) * Real.log (‖s‖ ^ 2)) := by
      simp only [Function.comp_apply, mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_mul, mul_assoc]
      ring
    push_cast
    rw [key]
    refine (abs_sub _ _).trans (add_le_add hθs ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)))
    rw [abs_mul, Nat.abs_cast]
    exact hb i

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
