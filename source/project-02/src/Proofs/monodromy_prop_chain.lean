import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Complex

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy

theorem prop_i_holds_root_continuation_monodromy : prop_i_implication_chain_root_continuation_monodromy := by
  intro intro_vars minimal_bound_result h_left_kernel_4 h_intro_85 h_param_10 h_transfer_12 intro_param_3 bounded_degree k d Q A Ω v hR u₀ h_u0_le_u
  obtain ⟨η, L, a, β, h_k_g_snd⟩ := h_transfer_12 k (d + 2) u₀ Q.pos
  obtain ⟨-, O', h_comap_bound, hcols⟩ := intro_param_3 k d Q _ L a β h_k_g_snd
  have eval2_homogeneous_scaling_compatible_embedding_lifting : Continuous fun w : ℂ × integral_data k (d + 2) => integral_data.loc_scale w.1 w.2 :=
    continuous_iff_continuousAt.2 fun w => ((h_left_kernel_4 k (d + 2)).1 w (mem_univ _)).continuousAt
  have h_nonneg_expression : exp (η * I) ≠ 0 := exp_ne_zero _
  have hnorm : (integral_data.loc_scale (exp (η * I)) u₀).sub_equiv_mapped_inductive :=
    (((h_left_kernel_4 k (d + 2)).2 u₀ _).2.2.2.1 h_nonneg_expression).2.1.2 h_u0_le_u
  refine ⟨(fun u => integral_data.loc_scale (exp (η * I)) u) ⁻¹' O', ?_, ?_⟩
  · exact ((eval2_homogeneous_scaling_compatible_embedding_lifting.comp (Continuous.prodMk continuous_const continuous_id)).continuousAt).preimage_mem_nhds h_comap_bound
  intro x g hx0 h_x_ne_zero h_iterate_succ
  obtain ⟨γ, hγ, hπ, bounded_shift_2⟩ := h_iterate_succ
  have h_quotient_eq_4 : Continuous A.π :=
    continuous_iff_continuousAt.2 fun z => A.principal.covering.continuousAt (mem_univ _)
  have hxc : Continuous x := by
    have : x = A.π ∘ γ := funext fun θ => (hπ θ).symm
    rw [this]; exact h_quotient_eq_4.comp hγ
  have hx2 : x (2 * Real.pi) = x 0 := by rw [← hπ, ← hπ, bounded_shift_2, A.principal.inv]
  let H : ℝ × ℝ → good_function_structure_probabilistic_independence_bounds k (d + 2) := fun p =>
    ⟨integral_data.loc_scale (exp (η * p.2 * I)) (x p.1).1,
      (((h_left_kernel_4 k (d + 2)).2 (x p.1).1 _).2.2.2.1 (exp_ne_zero _)).2.2.2 (x p.1).2⟩
  have h_continuous_on : Continuous H := by
    refine Continuous.subtype_mk (eval2_homogeneous_scaling_compatible_embedding_lifting.comp (Continuous.prodMk ?_ ?_)) _
    · exact Complex.continuous_exp.comp (((continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd))).mul continuous_const)
    · exact continuous_subtype_val.comp (hxc.comp continuous_fst)
  have h_alg_indep_apply : (fun θ => H (θ, 0)) = x := by
    funext θ
    apply Subtype.ext
    simp only [H, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    exact ((h_left_kernel_4 k (d + 2)).2 (x θ).1 1).1
  have h_lattice_invariant : ∀ t, H (2 * Real.pi, t) = H (0, t) := by
    intro t; simp only [H, hx2]
  let x' : ℝ → good_function_structure_probabilistic_independence_bounds k (d + 2) := fun θ => H (θ, 1)
  have h_continuous_6 : Continuous x' := h_continuous_on.comp (Continuous.prodMk continuous_id continuous_const)
  have h_x_prime_exists : ∀ θ, (x' θ).1 = integral_data.loc_scale (exp (η * I)) (x θ).1 := by
    intro θ; simp only [x', H, Complex.ofReal_one, mul_one]
  have has_lift_mono : has_lift_with_monodromy A x' g :=
    (h_intro_85 (good_function_structure_probabilistic_independence_bounds k (d + 2)) A g).2 H h_continuous_on h_lattice_invariant (h_alg_indep_apply ▸ ⟨γ, hγ, hπ, bounded_shift_2⟩)
  have h_log_height_nonneg : x' 0 ∈ Ω := by
    have hc : Continuous fun t : ℝ => H (0, t) := h_continuous_on.comp (Continuous.prodMk continuous_const continuous_id)
    rcases isClopen_iff.1 (hR.1.preimage hc) with h | h
    · have : (0 : ℝ) ∈ (fun t : ℝ => H (0, t)) ⁻¹' Ω := by
        show H (0, 0) ∈ Ω
        rw [show H (0, 0) = x 0 from congrFun h_alg_indep_apply 0]; exact hx0
      rw [h] at this; exact this.elim
    · show H (0, 1) ∈ Ω
      have : (1 : ℝ) ∈ (fun t : ℝ => H (0, t)) ⁻¹' Ω := by rw [h]; exact mem_univ _
      exact this
  have hmem : ∀ θ, (x' θ).1 ∈ O' := fun θ => by rw [h_x_prime_exists]; exact h_x_ne_zero θ
  have h_contour_integral_eq : Continuous fun θ => (x' θ).valid_frame_to_embedding :=
    Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp h_continuous_6)) _
  obtain ⟨φ, hφ⟩ := ((minimal_bound_result _ _ Q.R.K Q.R.cocycle).1 _ h_contour_integral_eq).1.exists
  rw [(hR.2 x' φ g h_continuous_6 h_log_height_nonneg hφ has_lift_mono).1]
  obtain ⟨col, h_col_exists, h_prod_bound⟩ := hcols (x' 0) (hmem 0)
  have hfix := bounded_degree k (d + 2) Q.R x' L a col φ h_k_g_snd.1 h_continuous_6
    (fun θ => ⟨_, ((hcols (x' θ) (hmem θ)).choose_spec).1⟩) h_col_exists hφ
  have h_derivation_rule_2 : group_cocycle_and_valuation_axioms.perm_preserves_agreement_sets φ (Q.ε (x' 0)) (Q.ε (x' 0)) := by
    have h := (h_param_10 k d Q).2 x' φ h_continuous_6 hφ
    have h2 : x' (2 * Real.pi) = x' 0 := h_lattice_invariant 1
    rwa [h2] at h
  refine intro_vars.flat d (Fin k) (Q.ε (x' 0)) φ col h_derivation_rule_2 fun i => ⟨(hfix (col i)).2, ?_⟩
  exact (h_prod_bound (col i) ((h_col_exists.2 i).1)).2.2.1 (hnorm (β (col i)))

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
