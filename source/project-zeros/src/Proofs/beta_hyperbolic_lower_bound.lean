module

public import Proofs.weighted_sum_construction_2
public import Proofs.partial_sum_triangle_bound
public import Proofs.reduction_distance_bounds
public import Proofs.zmod_covering_preservation
public import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.hyperbolic_beta_inequality
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem beta_lower_bound_hyperbolic_beta_inequality (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      -(E.g.β * (E.Z ^ k)⁻¹) ≤ inner_product_form F.B (corrected_maps_and_height_bounds.weighted_sum_of_U_maps F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2.cone_foldr_summability.inverse_power_dominates_error (L := L) (k + 2)
  refine ⟨0, max c₀ 3, fun E hE F _ => ?_⟩
  have h_disjoint_surj_4 : E.valid_encoding_structure_conditional_midpoint_protocol c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.nat_matrix_to_real := (le_max_right _ _).trans hE.1
  have one_point_weighted_sum_probabilistic_independence_bounds := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have hZT : E.Z ^ 3 ≤ E.sc.T := (pow_le_pow_right₀ jac_det_field (le_max_right c₀ 3)).trans hE.2.1
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have h_log_height_nonneg_4 : uniform_random_variable (F.X.X 0) := by
    have h := F.X.measurable_split_coordinates 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → vec_mod_q E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → vec_mod_q E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → vec_mod_q E.w.D F.S.frame_determinant_bounded) →+
        vec_mod_q E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => vec_mod_q E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => vec_mod_q E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => vec_mod_q E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact uniform_random_variable.comp h (surjective_add_hom_is_measurable g hg)
  have hU : ∀ j : Fin F.S.r, uniform_random_variable (fun ω => F.X.U ω j) := by
    intro j
    let f : vec_mod_q E.w.D F.S.Ω × vec_mod_q E.w.D F.S.max_power_def × ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → vec_mod_q E.w.D F.S.frame_determinant_bounded) →+ vec_mod_q E.w.D F.S.frame_determinant_bounded :=
      (Pi.evalAddMonoidHom (fun _ : Fin F.S.r => vec_mod_q E.w.D F.S.frame_determinant_bounded) j).comp
        ((AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
    have hf : Function.Surjective f := fun y => ⟨(0, 0, 0, fun _ => y), rfl⟩
    exact uniform_random_variable.comp F.X.unit_interval_measure (surjective_add_hom_is_measurable f hf)
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.lower_bound_on_M
  have h_divisor : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_log_bound_166 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos h_z_nonneg
  have h_param_bound_7 : (F.S.frame_determinant_bounded : ℝ) ≤ (E.top : ℝ) := by
    have h1 : F.S.frame_determinant_bounded ≤ F.S.N F.r :=
      le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.upper_monotone_in_level
    have h2 : F.S.N F.r ≤ E.top := by
      rcases (F.side F.r le_rfl).2.2 with h | h
      · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
      · exact h.le
    exact_mod_cast h1.trans h2
  have h_card_log_bound : (Fintype.card E.w.D : ℝ) * Real.log F.S.frame_determinant_bounded ≤ E.Z ^ 6 := by
    have h_det_pos_2 : (0 : ℝ) < F.S.frame_determinant_bounded := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
      rw [main_structure_spectral_character_approximation.top, Nat.cast_pow, Real.log_pow]
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hl : Real.log F.S.frame_determinant_bounded ≤ Real.log (E.top : ℝ) := Real.log_le_log h_det_pos_2 h_param_bound_7
    have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have h_root_subfield : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.frame_determinant_bounded
        ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
      _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
          mul_le_mul hceil h_divisor (mul_nonneg hD0 h_root_subfield) (by positivity)
      _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left h_log_bound_166 (by positivity)
      _ ≤ E.Z ^ 6 := by
          have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ jac_det_field (by norm_num)
          have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
          rw [e]; linarith
  have h_z_pow_6_le_t_sq : E.Z ^ 6 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (pow_nonneg h_z_nonneg.le 3) hZT 2
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hcR
  have h_main_2 : spectral_character_approximation.chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m (E.weighted_step_function F.v) :=
    ⟨F.existence_of_threshold_c_top.1, F.existence_of_threshold_c_top.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, F.existence_of_threshold_c_top.2.2.2.1⟩
  have hip : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ inner_product_form F.B (kernel_quotient_path_construction E.w.W (fun ω => F.X.U ω j)) := by
    intro j
    have h_sub_map_le_sub : H (fun ω => F.X.U ω j) ≤ E.sc.T ^ 2 := by
      rw [(hU j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      linarith
    exact spectral_character_approximation.sieve_data_structure_spectral_character_approximation.lower_bound_y_x_z E.ℛ hc1 h_main_2 F.existence_of_threshold_c_top.2.2.2.2 h_log_height_nonneg_4 (hU j).1 h_sub_map_le_sub
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E h_disjoint_surj_4
  have hy0 : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have log_height_bound : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) ≤
      ((F.σ j).toNNReal : ℝ) * inner_product_form F.B (kernel_quotient_path_construction E.w.W (fun ω => F.X.U ω j)) := by
    intro j
    have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
    have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
      rw [Real.coe_toNNReal']
      exact max_le (F.filtration_bound j) (by positivity)
    have hi := hip j
    have p1 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ inner_product_form F.B (kernel_quotient_path_construction E.w.W (fun ω => F.X.U ω j)) + E.sc.e * E.sc.T ^ 2)
    have p2 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ - E.sc.e * E.sc.T ^ 2)
    have two_pow_le_ack_three := mul_nonneg (by linarith : (0 : ℝ) ≤ E.g.β * E.Z - (F.σ j).toNNReal) hy0
    nlinarith
  unfold spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.weighted_sum_of_U_maps
  refine le_trans ?_ (spectral_character_approximation.main_structure_spectral_character_approximation.decays_at_infinity_with_integrable_weight.finset_sum_le_fold Finset.univ _ F.B)
  simp only [entropy_decomposition_determinant.normed_smul_metric_space.inner_smul_right_normed_cone_structure]
  have hr : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]
    exact le_trans (by exact_mod_cast F.r_le) F.m_le_z_2
  have hq : 0 ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ := by positivity
  have e1 : E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z = E.g.β * (E.Z ^ k)⁻¹ := by
    rw [pow_add]
    field_simp
    try ring
  have hqr := mul_le_mul_of_nonneg_left hr hq
  calc -(E.g.β * (E.Z ^ k)⁻¹) ≤ ∑ _j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, neg_le_neg_iff]
        calc (F.S.r : ℝ) * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹)
            = E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * F.S.r := mul_comm _ _
          _ ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z := hqr
          _ = E.g.β * (E.Z ^ k)⁻¹ := e1
    _ ≤ _ := Finset.sum_le_sum fun j _ => log_height_bound j

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.hyperbolic_beta_inequality

end
