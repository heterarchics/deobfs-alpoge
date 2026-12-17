import Proofs.composite_algebraic_frame

noncomputable section

open Set Filter Topology Complex

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
open group_cocycle_and_valuation_axioms root_continuation_monodromy

theorem composite_properties_imply_q : cond_a_c_g_h_j_k_l_o_implies_q := by
  intro forall_transfer h_left_kernel_4 h_transfer_13 h_intro_var_25 h_transfer_12 h_shift_deriv h_last_intro_3 h_transfer_2 k d n Q A Ω v hR u₀ h_u0_le_u
  obtain ⟨η, L, a, β, h_k_g_snd⟩ := h_transfer_12 k (d + 2) n u₀ Q.pos
  obtain ⟨O₁, h_gaussian_2, hcols⟩ := h_last_intro_3 k d n Q _ L a β h_k_g_snd
  obtain ⟨O₂, h_open_embedding, hclosed⟩ := h_transfer_2 k d n Q _ L a β h_k_g_snd
  have eval2_homogeneous_scaling_compatible_embedding_lifting : Continuous fun w : ℂ × resolution_configuration_properties k (d + 2) n => w.2.loc_scale w.1 :=
    continuousOn_univ.1 (h_left_kernel_4 k (d + 2) n).1.continuousOn
  have h_nonneg_expression : exp (η * I) ≠ 0 := exp_ne_zero _
  have hnorm : (u₀.loc_scale (exp (η * I))).sub_equiv_mapped_inductive :=
    (((h_left_kernel_4 k (d + 2) n).2 u₀ _).2.2.1 h_nonneg_expression).1.2 h_u0_le_u
  refine ⟨(fun u : resolution_configuration_properties k (d + 2) n => u.loc_scale (exp (η * I))) ⁻¹' (O₁ ∩ O₂), ?_, ?_⟩
  · exact ((eval2_homogeneous_scaling_compatible_embedding_lifting.comp (Continuous.prodMk continuous_const continuous_id)).continuousAt).preimage_mem_nhds
      (inter_mem h_gaussian_2 h_open_embedding)
  intro x g hx0 h_x_ne_zero h_iterate_succ
  obtain ⟨γ, hγ, hπ, bounded_shift_2⟩ := h_iterate_succ
  have h_quotient_eq_4 : Continuous A.π :=
    continuous_iff_continuousAt.2 fun z => A.principal.covering.continuousAt (mem_univ _)
  have hxc : Continuous x := by
    have : x = A.π ∘ γ := funext fun θ => (hπ θ).symm
    rw [this]; exact h_quotient_eq_4.comp hγ
  have hx2 : x (2 * Real.pi) = x 0 := by rw [← hπ, ← hπ, bounded_shift_2, A.principal.inv]
  let H : ℝ × ℝ → approximation_conditions_one_point_action_gl_transform k (d + 2) n := fun p =>
    ⟨(x p.1).1.loc_scale (exp (η * p.2 * I)),
      (((h_left_kernel_4 k (d + 2) n).2 (x p.1).1 _).2.2.1 (exp_ne_zero _)).2.1.2 (x p.1).2⟩
  have h_continuous_on : Continuous H := by
    refine Continuous.subtype_mk (eval2_homogeneous_scaling_compatible_embedding_lifting.comp (Continuous.prodMk ?_ ?_)) _
    · exact Complex.continuous_exp.comp (((continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd))).mul continuous_const)
    · exact continuous_subtype_val.comp (hxc.comp continuous_fst)
  have h_alg_indep_apply : (fun θ => H (θ, 0)) = x := by
    funext θ
    apply Subtype.ext
    simp only [H, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    exact ((h_left_kernel_4 k (d + 2) n).2 (x θ).1 1).1
  have h_lattice_invariant : ∀ t, H (2 * Real.pi, t) = H (0, t) := by
    intro t; simp only [H, hx2]
  let x' : ℝ → approximation_conditions_one_point_action_gl_transform k (d + 2) n := fun θ => H (θ, 1)
  have h_continuous_6 : Continuous x' := h_continuous_on.comp (Continuous.prodMk continuous_id continuous_const)
  have h_x_prime_exists : ∀ θ, (x' θ).1 = (x θ).1.loc_scale (exp (η * I)) := by
    intro θ; simp only [x', H, Complex.ofReal_one, mul_one]
  have has_lift_mono : has_lift_with_monodromy A x' g :=
    (forall_transfer.monodromy_axioms_2 (approximation_conditions_one_point_action_gl_transform k (d + 2) n) A g).2 H h_continuous_on h_lattice_invariant (h_alg_indep_apply ▸ ⟨γ, hγ, hπ, bounded_shift_2⟩)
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
  have hmem : ∀ θ, (x' θ).1 ∈ O₁ ∩ O₂ := fun θ => by rw [h_x_prime_exists]; exact h_x_ne_zero θ
  have h_continuous_13 : Continuous (Q.all ∘ x') := (h_transfer_13 k d n Q).1.comp h_continuous_6
  obtain ⟨φ, hφ⟩ := ((forall_transfer.monodromy_axiom _ _ Q.R'.K Q.R'.cocycle).1 _ h_continuous_13).1.exists
  rw [(hR.2 x' φ g h_continuous_6 h_log_height_nonneg hφ has_lift_mono).1]
  obtain ⟨col, h_col_exists⟩ := (hcols (x' 0) (hmem 0).1).1
  have hfix := h_shift_deriv _ Q.R' (Q.all ∘ x') L a col φ h_k_g_snd.1.1 h_continuous_13
    (fun θ => (hcols (x' θ) (hmem θ).1).1) h_col_exists hφ
  have h_derivation_rule_2 : perm_preserves_agreement_sets φ (Q.ε' (x' 0)) (Q.ε' (x' 0)) := by
    have h := (h_intro_var_25 k d n Q).2 x' φ h_continuous_6 hφ
    have h2 : x' (2 * Real.pi) = x' 0 := h_lattice_invariant 1
    rwa [h2] at h
  exact forall_transfer.valuation_subring_conditions_hold.flat (d + n) (Fin k) (Q.ε' (x' 0)) φ col h_derivation_rule_2 fun i =>
    ⟨(hfix (col i)).2, fun w => (hclosed (x' 0) (hmem 0).2 col h_col_exists).1 hnorm i w⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
