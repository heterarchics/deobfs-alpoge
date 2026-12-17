module
public import Proofs.weighted_sum_construction
public import Proofs.norm_recurrence_modular_split
public import Proofs.reduction_distance_bounds
public import Proofs.normed_cone_structure
public import Proofs.convex_cone_partial_sums
public import Proofs.entropy_dependence_restriction
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.filtration_vanishing_and_bilinear_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace norm_and_recursive_inequality_bounds

theorem lower_bound_product_inequality_norm_and_recursive_inequality_bounds {a s x ε : ℝ} (ha0 : 0 ≤ a) (over_preserves_membership : a ≤ s) (hx : -ε ≤ x) (hε : 0 ≤ ε) :
    -(s * ε) ≤ a * x := by
  nlinarith [mul_le_mul_of_nonneg_left hx ha0, mul_le_mul_of_nonneg_right over_preserves_membership hε]

theorem norm_monotone_decreasing (S : modular_action_structure.modular_frame_parameters.parameter_structure_modular_frame_parameters) (j : ℕ) : S.N j ≤ S.N 0 := by
  unfold modular_action_structure.modular_frame_parameters.parameter_structure_modular_frame_parameters.N
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne S.P))
  have := Nat.mul_le_mul_right (S.υ + 1) (Nat.sub_le S.r j)
  simp only [Nat.sub_zero]
  omega

theorem cardinality_log_bound_norm_and_recursive_inequality_bounds (E : main_structure_spectral_character_approximation L) {q : ℕ} (zero_character_bounded_denominator : 0 < q) (hq : q ≤ E.top) :
    (Fintype.card E.w.D : ℝ) * Real.log q ≤ E.Z ^ 6 := by
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.lower_bound_on_M
  have h_divisor : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_log_bound_166 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos h_z_nonneg
  have h_log_nonneg_35 : 0 ≤ Real.log E.Z := Real.log_nonneg jac_det_field
  have h_res_eq_zero : (0 : ℝ) < q := by exact_mod_cast zero_character_bounded_denominator
  have hqt : (q : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast hq
  have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
    rw [main_structure_spectral_character_approximation.top, Nat.cast_pow, Real.log_pow]
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hl : Real.log q ≤ Real.log (E.top : ℝ) := Real.log_le_log h_res_eq_zero hqt
  have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h_root_subfield : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  calc (Fintype.card E.w.D : ℝ) * Real.log q
      ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
    _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z := mul_le_mul hceil h_divisor (mul_nonneg hD0 h_root_subfield) (by positivity)
    _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left h_log_bound_166 (by positivity)
    _ ≤ E.Z ^ 6 := by
        have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ jac_det_field (by norm_num)
        have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
        rw [e]; linarith

theorem sum_of_ratios_bound {r β Z T e : ℝ} (k : ℕ) (hβ : 0 < β) (one_point_weighted_sum_probabilistic_independence_bounds : 1 ≤ Z) (hr : r ≤ Z) (hT : 100 ≤ T)
    (he0 : 0 ≤ e) (he : e * T ^ (k + 8) ≤ 1) (hZT : Z ^ (k + 8) ≤ T) :
    (r + 1) * (β * Z * (e * T ^ 2)) ≤ β * (Z ^ k)⁻¹ := by
  have h_z_nonneg : 0 < Z := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have h_set_eq_2 : 0 < Z ^ k := pow_pos h_z_nonneg k
  have hZ2 : Z ^ (k + 2) ≤ T := le_trans (pow_le_pow_right₀ one_point_weighted_sum_probabilistic_independence_bounds (by omega)) hZT
  have h_pos_ratio : e * T ^ 3 * 100 ≤ 1 := by
    have h1 : T ^ 3 * 100 ≤ T ^ (k + 8) := by
      calc T ^ 3 * 100 ≤ T ^ 3 * T := mul_le_mul_of_nonneg_left hT (by positivity)
        _ = T ^ 4 := by ring
        _ ≤ T ^ (k + 8) := pow_le_pow_right₀ (by linarith) (by omega)
    calc e * T ^ 3 * 100 = e * (T ^ 3 * 100) := by ring
      _ ≤ e * T ^ (k + 8) := mul_le_mul_of_nonneg_left h1 he0
      _ ≤ 1 := he
  have log_bound_8 : (r + 1) * (Z * (e * T ^ 2)) * Z ^ k ≤ 1 := by
    have hr1 : r + 1 ≤ 2 * Z := by linarith
    have hA : 0 ≤ Z * (e * T ^ 2) * Z ^ k := by positivity
    calc (r + 1) * (Z * (e * T ^ 2)) * Z ^ k = (r + 1) * (Z * (e * T ^ 2) * Z ^ k) := by ring
      _ ≤ 2 * Z * (Z * (e * T ^ 2) * Z ^ k) := mul_le_mul_of_nonneg_right hr1 hA
      _ = 2 * Z ^ (k + 2) * (e * T ^ 2) := by ring
      _ ≤ 2 * T * (e * T ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
      _ = 2 * (e * T ^ 3) := by ring
      _ ≤ 1 := by linarith
  have e1 : (r + 1) * (β * Z * (e * T ^ 2)) = β * ((r + 1) * (Z * (e * T ^ 2))) := by ring
  rw [e1]
  apply mul_le_mul_of_nonneg_left _ hβ.le
  have e2 : (r + 1) * (Z * (e * T ^ 2)) = (r + 1) * (Z * (e * T ^ 2)) * Z ^ k * (Z ^ k)⁻¹ := by
    rw [mul_assoc _ (Z ^ k), mul_inv_cancel₀ h_set_eq_2.ne', mul_one]
  rw [e2]
  exact mul_le_of_le_one_left (inv_nonneg.2 h_set_eq_2.le) log_bound_8

end norm_and_recursive_inequality_bounds

theorem main_lower_bound_on_bilinear_form (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      ∀ {m : ℕ} (C : product_finite_type → Fin m), uniform_random_variable (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      measurable_wrt C (fun ω => (F.X.V ω, F.X.A ω)) →
      measurable_wrt (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      -(E.g.β * (E.Z ^ k)⁻¹) ≤ inner_product_form F.B (shifted_weighted_sum_with_extra F C) := by
  intro k
  refine ⟨0, k + 8, ?_⟩
  intro E hE F _ m C hU hC _
  have one_point_weighted_sum_probabilistic_independence_bounds := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have hcR : k + 8 ≤ E.nat_matrix_to_real := hE.1
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have h_sc_lower_bound : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < E.sc.T := by linarith
  have he0 : 0 ≤ E.sc.e := E.sc.chain_edge_lengths_positive.le
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have h_ramification_tower : E.sc.e * E.sc.T ^ (k + 8) ≤ 1 := by
    have h1 : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
      E.beta_T_bounds.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hcR))
    calc E.sc.e * E.sc.T ^ (k + 8) ≤ (E.sc.T ^ (k + 8))⁻¹ * E.sc.T ^ (k + 8) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have h_z_pow_four_le_t : E.Z ^ 4 ≤ E.sc.T := le_trans (pow_le_pow_right₀ jac_det_field (by omega)) hZT
  have h_z_pow_bound_3 : E.Z ^ 8 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 8 = (E.Z ^ 4) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (by positivity) h_z_pow_four_le_t 2
  have z_pow_le_pow : E.Z ^ 6 ≤ E.Z ^ 8 := pow_le_pow_right₀ jac_det_field (by norm_num)
  have h_lin_indep_3 : (F.S.r : ℝ) ≤ E.Z := by
    have h1 : F.S.r ≤ F.m' := F.r_eq ▸ F.r_le
    exact le_trans (by exact_mod_cast h1) F.m_le_z_2
  have top_nonneg : 0 < E.top := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_ideal_bound : F.S.N 0 ≤ E.top :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.top_le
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
  obtain ⟨aeval_vanishes, h_unit_cofactor, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hU
  have h_truncation_submodule : ∀ j : Fin F.S.r, uniform_random_variable (F.X.H j) := fun j => (indep_pi_iff.mp aeval_vanishes).1 j
  have height_bound_sq : ∀ j : Fin F.S.r, H (F.X.H j) ≤ E.sc.T ^ 2 := by
    intro j
    rw [(h_truncation_submodule j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have nat_le_mul_height : F.S.scaled_N_def j ≤ E.top := by
      have h1 : F.S.scaled_N_def j ≤ F.S.N j := by
        rw [modular_action_structure.modular_frame_parameters.parameter_structure_modular_frame_parameters.norm_recurrence]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
      exact h1.trans ((norm_and_recursive_inequality_bounds.norm_monotone_decreasing F.S j).trans h_ideal_bound)
    have := norm_and_recursive_inequality_bounds.cardinality_log_bound_norm_and_recursive_inequality_bounds E (Nat.pos_of_ne_zero (NeZero.ne _)) nat_le_mul_height
    linarith
  have dvr_unique : uniform_random_variable (fun ω => (F.X.V ω, F.X.A ω)) := by
    let f : vec_mod_q E.w.D F.S.Ω × vec_mod_q E.w.D F.S.max_power_def × ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → vec_mod_q E.w.D F.S.frame_determinant_bounded) →+ vec_mod_q E.w.D F.S.max_power_def × ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N (j + 1))) :=
      ((AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)).comp (AddMonoidHom.snd _ _)
    have hf : Function.Surjective f := by
      rintro ⟨v, a⟩
      exact ⟨(0, v, a, 0), rfl⟩
    exact uniform_random_variable.comp F.X.unit_interval_measure (surjective_add_hom_is_measurable f hf)
  have h_h_bound_2 : H (fun ω => (F.X.V ω, F.X.A ω)) ≤ E.sc.T ^ 2 := by
    have strong_approximation : F.S.max_power_def ≤ E.top := by
      have h1 : F.S.max_power_def ≤ F.S.N 0 := by
        rw [modular_action_structure.modular_frame_parameters.parameter_structure_modular_frame_parameters.S_N_zero_eq_omega]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
      exact h1.trans h_ideal_bound
    have hcard : Fintype.card (vec_mod_q E.w.D F.S.max_power_def × ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N (j + 1)))) ≤
        E.top ^ Fintype.card E.w.D * (E.top ^ Fintype.card E.w.D) ^ F.S.r := by
      simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
      refine Nat.mul_le_mul (Nat.pow_le_pow_left strong_approximation _) ((Finset.prod_le_prod' fun j _ =>
        Nat.pow_le_pow_left ((norm_and_recursive_inequality_bounds.norm_monotone_decreasing F.S _).trans h_ideal_bound) _).trans (le_of_eq ?_))
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [dvr_unique.H]
    have hpos : (0 : ℝ) < Fintype.card (vec_mod_q E.w.D F.S.max_power_def × ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N (j + 1)))) := by
      exact_mod_cast Fintype.card_pos
    have main_result_with_hypotheses_padic_matrix_lie_algebra := norm_and_recursive_inequality_bounds.cardinality_log_bound_norm_and_recursive_inequality_bounds E top_nonneg le_rfl
    have h_preimage_top : (1 : ℝ) ≤ E.top := by exact_mod_cast top_nonneg
    have hlt : 0 ≤ Real.log (E.top : ℝ) := Real.log_nonneg h_preimage_top
    refine (Real.log_le_log hpos (Nat.cast_le.mpr hcard)).trans ?_
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    have h1 : (F.S.r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ)) ≤ E.Z * E.Z ^ 6 :=
      mul_le_mul h_lin_indep_3 main_result_with_hypotheses_padic_matrix_lie_algebra (mul_nonneg (Nat.cast_nonneg _) hlt) (by linarith)
    have h7 : E.Z ^ 7 * 2 ≤ E.Z ^ 8 := by
      have opaque_ten_hypothesis_implication_chain : E.Z ^ 8 = E.Z ^ 7 * E.Z := by ring
      rw [opaque_ten_hypothesis_implication_chain]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_iterate_growth : E.Z ^ 6 ≤ E.Z ^ 7 := pow_le_pow_right₀ jac_det_field (by norm_num)
    have h_weight : E.Z * E.Z ^ 6 = E.Z ^ 7 := by ring
    nlinarith [main_result_with_hypotheses_padic_matrix_lie_algebra, h1, h7, h_iterate_growth, h_z_pow_bound_3]
  have h_height_axiom : H C ≤ E.sc.T ^ 2 := (entropy_deterministic_map dvr_unique.1 hC).trans h_h_bound_2
  have hc1 : 1 ≤ E.nat_matrix_to_real := by omega
  have h_main_2 : spectral_character_approximation.chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m (E.weighted_step_function F.v) :=
    ⟨F.existence_of_threshold_c_top.1, F.existence_of_threshold_c_top.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, F.existence_of_threshold_c_top.2.2.2.1⟩
  have h_lower_bound_12 : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ inner_product_form F.B (kernel_quotient_path_construction E.w.W (F.X.H j)) := fun j =>
    spectral_character_approximation.sieve_data_structure_spectral_character_approximation.lower_bound_y_x_z E.ℛ hc1 h_main_2 F.existence_of_threshold_c_top.2.2.2.2 h_log_height_nonneg_4 (h_truncation_submodule j).1 (height_bound_sq j)
  have term_zkykmd : -(E.sc.e * E.sc.T ^ 2) ≤ inner_product_form F.B (kernel_quotient_path_construction E.w.W C) :=
    spectral_character_approximation.sieve_data_structure_spectral_character_approximation.lower_bound_y_x_z E.ℛ hc1 h_main_2 F.existence_of_threshold_c_top.2.2.2.2 h_log_height_nonneg_4 h_unit_cofactor.1 h_height_axiom
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by positivity
  have sigma_inr_eq_sum : F.σ F.r = 0 := F.flow_inv_invariant F.r le_rfl
  have h_sigma_exists : 0 ≤ F.σ 0 := sigma_inr_eq_sum ▸ F.sigma_antitone (Nat.zero_le F.r)
  have sigma_fixes_beta : F.σ 0 ≤ E.g.β * E.Z := F.filtration_bound 0
  have log_height_bound : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) ≤
      inner_product_form F.B ((F.σ 0 - F.σ j).toNNReal • kernel_quotient_path_construction E.w.W (F.X.H j)) := by
    intro j
    have hj : (j : ℕ) ≤ F.r := by have := j.2; have h2 := F.r_eq; omega
    have h_sigma_ne_zero : 0 ≤ F.σ j := sigma_inr_eq_sum ▸ F.sigma_antitone hj
    rw [entropy_decomposition_determinant.normed_smul_metric_space.inner_smul_right_normed_cone_structure, Real.coe_toNNReal _ (sub_nonneg.mpr (F.sigma_antitone (Nat.zero_le _)))]
    exact norm_and_recursive_inequality_bounds.lower_bound_product_inequality_norm_and_recursive_inequality_bounds (sub_nonneg.mpr (F.sigma_antitone (Nat.zero_le _))) (by linarith) (h_lower_bound_12 j) hε0
  have neg_lower_bound : -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) ≤ inner_product_form F.B ((F.σ 0).toNNReal • kernel_quotient_path_construction E.w.W C) := by
    rw [entropy_decomposition_determinant.normed_smul_metric_space.inner_smul_right_normed_cone_structure, Real.coe_toNNReal _ h_sigma_exists]
    exact norm_and_recursive_inequality_bounds.lower_bound_product_inequality_norm_and_recursive_inequality_bounds h_sigma_exists sigma_fixes_beta term_zkykmd hε0
  have hsum : -((F.S.r : ℝ) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2))) ≤
      inner_product_form F.B (span_of_finset_pairwise Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • kernel_quotient_path_construction E.w.W (F.X.H j)) := by
    refine le_trans ?_ (entropy_decomposition_determinant.probabilistic_independence_bounds.pairing_finset_sum F.B Finset.univ _)
    calc -((F.S.r : ℝ) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)))
        = ∑ _j : Fin F.S.r, -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => log_height_bound j
  have height_product_bound_height_invariance_and_dependence := entropy_decomposition_determinant.normed_smul_metric_space.additive_pairing F.B
    (span_of_finset_pairwise Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • kernel_quotient_path_construction E.w.W (F.X.H j))
    ((F.σ 0).toNNReal • kernel_quotient_path_construction E.w.W C)
  have h_sum_log_bound_3 := norm_and_recursive_inequality_bounds.sum_of_ratios_bound k beta_ne_zero jac_det_field h_lin_indep_3 h_sc_lower_bound he0 h_ramification_tower hZT
  have bound_add_diophantine_approximation_bounds_7 : -(((F.S.r : ℝ) + 1) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2))) ≤ inner_product_form F.B (shifted_weighted_sum_with_extra F C) :=
    le_trans (by linarith) height_product_bound_height_invariance_and_dependence
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.filtration_vanishing_and_bilinear_bound

end
