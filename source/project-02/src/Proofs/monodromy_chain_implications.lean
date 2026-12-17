import Proofs.composite_algebraic_frame

noncomputable section

open Set Filter Topology Metric

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
open root_continuation_monodromy

private lemma punctured_nhds_radius_characterization {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∃ δ > 0, ∀ s : ℂ, s ≠ 0 → ‖s‖ < δ → p s := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun s hs hsδ => h (by rwa [dist_zero_right]) hs⟩

private lemma real_root_tendsto_punctured {N : ℕ} (hN : 0 < N) :
    Tendsto (fun r : ℝ => r ^ ((N : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hN' : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hN)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (Real.continuousAt_rpow_const 0 ((N : ℝ)⁻¹) (Or.inr hN'.le)).tendsto
    rw [Real.zero_rpow hN'.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _

private lemma circle_map_power (ρ : ℝ) (N : ℕ) (θ : ℝ) :
    circleMap 0 ρ θ ^ N = circleMap 0 (ρ ^ N) (0 + N * θ) := by
  simp only [circleMap, zero_add, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

private lemma path_lifting_with_winding {k d n : ℕ} (Q : extended_frame_structure k d n) (A : dynamical_system_data (approximation_conditions_one_point_action_gl_transform k (d + 2) n))
    (Ω : Set (approximation_conditions_one_point_action_gl_transform k (d + 2) n)) (v : Fin k) (hR : Q.Val_valid_encoding_pair A Ω v) (h_left_kernel_4 : scalar_action_property)
    (h_intro_85 : monodromy_axioms) (h_theta_diff_2 : periodic_path_invariance) (y : ℂ → approximation_conditions_one_point_action_gl_transform k (d + 2) n) (N : ℕ) (e : ℤ)
    (u : ℂ → resolution_configuration_properties k (d + 2) n) (hy : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω)
    (hM : resolution_configuration_properties.full_reduction_structure_axioms (fun s => (y s).1) N e u) {S : ℝ → Prop} (hS : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), S ρ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = y (circleMap 0 r θ)) → ∀ g : A.G, γ (2 * Real.pi) = g • γ 0 →
        ∃ ρ, S ρ ∧ ∃ x : ℝ → approximation_conditions_one_point_action_gl_transform k (d + 2) n, x 0 ∈ Ω ∧
          (∀ θ, (x θ).1 = resolution_configuration_properties.loc_scale (circleMap 0 ρ θ ^ e) (u (circleMap 0 ρ θ))) ∧ has_lift_with_monodromy A x (g ^ N) := by
  obtain ⟨hN, -, -, -, H, hH⟩ := hM
  obtain ⟨δ, hδ, nhds_radius_prop⟩ := punctured_nhds_radius_characterization hH
  obtain ⟨ε, hε, h_radius⟩ := punctured_nhds_radius_characterization hy
  have hρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), S ρ ∧ 0 < ρ ∧ ρ < δ := by
    filter_upwards [hS, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ρ h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  filter_upwards [(real_root_tendsto_punctured hN).eventually hρ, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r h_exp_ineq hr₀ hrε γ h_continuous_2 h_gamma_prop g hg
  obtain ⟨h_witness_55, h_q_pow_le_rho, h_delta_le_rho_delta⟩ := h_exp_ineq
  set ρ := r ^ ((N : ℝ)⁻¹)
  have hr₀' : 0 < r := hr₀
  have h_rho_le_wide_d : ρ ^ N = r := Real.rpow_inv_natCast_pow hr₀'.le hN.ne'
  have hyc : ∀ θ, ContinuousAt y (circleMap 0 r θ) ∧ y (circleMap 0 r θ) ∈ Ω := fun θ =>
    h_radius _ (circleMap_ne_center hr₀'.ne') (by rw [norm_circleMap_zero, abs_of_pos hr₀']; exact hrε)
  have continuous_circle : Continuous fun θ => y (circleMap 0 r θ) :=
    continuous_iff_continuousAt.2 fun θ => (hyc θ).1.comp (continuous_circleMap 0 r).continuousAt
  have hper : Function.Periodic (fun θ => y (circleMap 0 r θ)) (2 * Real.pi) := fun θ =>
    congrArg y (periodic_circleMap 0 r θ)
  have h_iterate_succ := (h_intro_85 _ A g).1 _ continuous_circle
  have h_g_le_n := h_iterate_succ.2 hper (h_iterate_succ.1 γ h_continuous_2 h_gamma_prop hg) 0 N
  have hx : (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) = fun θ => y (circleMap 0 r (0 + N * θ)) := by
    funext θ
    rw [circle_map_power, h_rho_le_wide_d]
  have g_le_n_real : has_lift_with_monodromy A (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) (g ^ N) := by
    rw [hx]
    exact h_g_le_n
  have h_continuous_on := fun θ => nhds_radius_prop (circleMap 0 ρ θ) (circleMap_ne_center h_q_pow_le_rho.ne')
    (by rw [norm_circleMap_zero, abs_of_pos h_q_pow_le_rho]; exact h_delta_le_rho_delta)
  have cone_satisfaction : ∀ θ, (resolution_configuration_properties.loc_scale (circleMap 0 ρ θ ^ e) (u (circleMap 0 ρ θ))).good_function_structure_probabilistic_independence_bounds := fun θ =>
    (((h_left_kernel_4 k (d + 2) n).2 _ _).2.2.1 (zpow_ne_zero e (circleMap_ne_center h_q_pow_le_rho.ne'))).2.1.2
      (h_continuous_on θ).2.2.2.2
  have h2π : circleMap 0 ρ (2 * Real.pi) = circleMap 0 ρ 0 := by
    have h := periodic_circleMap 0 ρ 0
    rwa [zero_add] at h
  have has_deriv_at_smul_single := h_theta_diff_2 k d n Q A Ω v hR (fun w : ℝ × ℂ => H (circleMap 0 ρ w.1, w.2))
    (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) (fun θ => ⟨_, cone_satisfaction θ⟩) (g ^ N) ?_ ?_ ?_ ?_ ?_ g_le_n_real
  · exact ⟨ρ, h_witness_55, _, has_deriv_at_smul_single.1, fun θ => rfl, has_deriv_at_smul_single.2⟩
  · refine continuous_iff_continuousAt.2 fun w => ?_
    exact ((h_continuous_on w.1).1 w.2).1.comp (f := fun w : ℝ × ℂ => (circleMap 0 ρ w.1, w.2))
      (((continuous_circleMap 0 ρ).comp continuous_fst).prodMk continuous_snd).continuousAt
  · exact fun w => ((h_continuous_on w.1).1 w.2).2
  · intro l
    show H (circleMap 0 ρ (2 * Real.pi), l) = H (circleMap 0 ρ 0, l)
    rw [h2π]
  · intro θ
    obtain ⟨-, hfin, h₀, h₁, -⟩ := h_continuous_on θ
    exact ⟨hfin, h₀.symm, h₁.symm⟩
  · show y (circleMap 0 ρ 0 ^ N) ∈ Ω
    rw [circle_map_power, h_rho_le_wide_d, mul_zero, zero_add]
    exact (hyc 0).2

private lemma trivial_winding_implies_zero_exponent {X : Type} [TopologicalSpace X] {A : dynamical_system_data X} {Ω : Set X} {e : ℤ}
    {P : (ℝ → X) → Prop} (h_prop_3 : ∀ x g, x 0 ∈ Ω → P x → has_lift_with_monodromy A x g →
      ∃ b, ∀ t, A.c t (g • b) = A.c t b - e) {x : ℝ → X} (hx₀ : x 0 ∈ Ω) (hx : P x)
    (hl : has_lift_with_monodromy A x 1) : e = 0 := by
  obtain ⟨b, hb⟩ := h_prop_3 x 1 hx₀ hx hl
  have h := hb A.t₀
  rw [one_smul] at h
  exact_mod_cast (by linarith : (e : ℝ) = 0)

theorem chain_of_seven_implications_main : prop_c_root_continuity_and_factorization := by
  intro forall_transfer h_left_kernel_4 h_intro_69 h_theta_diff_2 term_jtfxji h_extra_57 k d n Q A Ω v hR y N e u hy hM
  have hN : 0 < N := hM.1
  have hu : AnalyticAt ℂ u 0 := hM.2.1
  have h_prop_3 := term_jtfxji k d n Q A Ω v hR u e hu hM.2.2.2.1
  have height_bounds_all := @path_lifting_with_winding k d n Q A Ω v hR h_left_kernel_4 forall_transfer.monodromy_axioms_2 h_theta_diff_2 y N e u hy hM
  have homogeneous_scaling_identity : ∀ s, resolution_configuration_properties.loc_scale (s ^ (0 : ℤ)) (u s) = u s := fun s => by
    rw [zpow_zero]
    exact ((h_left_kernel_4 k (d + 2) n).2 (u s) 1).1
  refine ⟨?_, ?_⟩
  · filter_upwards [height_bounds_all h_prop_3] with r hr γ h_continuous_2 h_gamma_prop g hg
    obtain ⟨ρ, hρ, x, hx₀, hx, hl⟩ := hr γ h_continuous_2 h_gamma_prop g hg
    obtain ⟨b, hb⟩ := hρ x (g ^ N) hx₀ hx hl
    refine ⟨N, hN, b, fun t => ?_⟩
    rw [hb t]
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    field_simp
    ring
  · by_cases hn : (u 0).sub_equiv_mapped_inductive
    · obtain ⟨O, hO, h_nonvanish_4⟩ := h_intro_69 k d n Q A Ω v hR (u 0) hn
      have hS : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ θ, u (circleMap 0 ρ θ) ∈ O := by
        obtain ⟨δ, hδ, h_open_set_4⟩ := Metric.mem_nhds_iff.1 (hu.continuousAt.preimage_mem_nhds hO)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ρ h_q_pow_le_rho h_delta_le_rho_delta θ
        have h_rho_pos_3 : 0 < ρ := h_q_pow_le_rho
        apply h_open_set_4
        rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos h_rho_pos_3]
        exact h_delta_le_rho_delta
      filter_upwards [height_bounds_all (h_prop_3.and hS)] with r hr γ h_continuous_2 h_gamma_prop g hg
      obtain ⟨ρ, ⟨h_final_bound_4, h_valuation_8⟩, x, hx₀, hx, hl⟩ := hr γ h_continuous_2 h_gamma_prop g hg
      show g = 1 ↔ e = 0 ∧ (u 0).sub_equiv_mapped_inductive
      constructor
      · rintro rfl
        rw [one_pow] at hl
        exact ⟨trivial_winding_implies_zero_exponent h_final_bound_4 hx₀ hx hl, hn⟩
      · rintro ⟨rfl, -⟩
        refine A.free g N hN (h_nonvanish_4 x (g ^ N) hx₀ (fun θ => ?_) hl)
        rw [hx θ, homogeneous_scaling_identity]
        exact h_valuation_8 θ
    · have cone_satisfaction : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).good_function_structure_probabilistic_independence_bounds := by
        obtain ⟨-, -, -, -, H, hH⟩ := hM
        exact hH.mono fun s hs => hs.2.2.2.2
      filter_upwards [height_bounds_all (h_prop_3.and (h_extra_57 k d n Q A Ω v hR u hu hM.2.2.1 hn cone_satisfaction))]
        with r hr γ h_continuous_2 h_gamma_prop g hg
      obtain ⟨ρ, ⟨h_final_bound_4, norm_rho_w_lt⟩, x, hx₀, hx, hl⟩ := hr γ h_continuous_2 h_gamma_prop g hg
      show g = 1 ↔ e = 0 ∧ (u 0).sub_equiv_mapped_inductive
      refine iff_of_false ?_ fun h => hn h.2
      rintro rfl
      rw [one_pow] at hl
      obtain rfl := trivial_winding_implies_zero_exponent h_final_bound_4 hx₀ hx hl
      exact norm_rho_w_lt x 1 hx₀ (fun θ => by rw [hx θ, homogeneous_scaling_identity]) hl rfl

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
