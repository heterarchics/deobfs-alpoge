module

public import Proofs.field_element_sum_identity
public import Proofs.energy_residual_bounds
public import Proofs.filtration_error_terms
public import Proofs.frame_coefficient_transfer

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.field_element_decay_and_sum_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_of_x (E : main_structure_spectral_character_approximation L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (span_of_finset_pairwise s u).step_mean = ∑ i ∈ s, (u i).step_mean := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).step_mean = (l.map step_function_structure_entropy_decomposition_determinant.step_mean).sum := by
    intro l
    induction l with
    | nil => simpa using step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ih]
  unfold span_of_finset_pairwise
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem subadditivity_field_element_decay_and_sum_identities (E : main_structure_spectral_character_approximation L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    norm_from_origin (span_of_finset_pairwise s u) ≤ ∑ i ∈ s, norm_from_origin (u i) := by
  have height_product_bound_height_invariance_and_dependence : ∀ x y : E.w.W.M.F, norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
    intro x y
    have h := norm_sq_expansion x y
    have hi := (abs_le.mp (inner_le_norm_mul_norm_normed_cone_structure_3 x y)).2
    nlinarith [norm_nonneg_normed_cone_structure_3 (x ⊞₂ y), norm_nonneg_normed_cone_structure_3 x, norm_nonneg_normed_cone_structure_3 y]
  have key : ∀ l : List E.w.W.M.F, norm_from_origin (l.foldr (· ⊞₂ ·) 0) ≤ (l.map norm_from_origin).sum := by
    intro l
    induction l with
    | nil => simp [norm_zero_normed_cone_structure_3]
    | cons x l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact (height_product_bound_height_invariance_and_dependence _ _).trans (by linarith)
  unfold span_of_finset_pairwise
  refine (key _).trans (le_of_eq ?_)
  rw [List.map_map]
  exact Finset.sum_map_toList s _

theorem residual_vanishing (E : main_structure_spectral_character_approximation L) {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} {X : product_finite_type → vec_mod_q E.w.D q}
    (h1 : 1 ≤ m) (hn : m ≤ E.sc.n) (ha : bounded_measurable_function.is_pull_family E.g m a) (hq : is_admissible_packing E.w E.sc m q) (hX : uniform_random_variable X) :
    (E.ℛ.sieve_map_definition a q X).step_mean = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem log_q_bound (E : main_structure_spectral_character_approximation L) {m r q : ℕ} (h : E.good_norm_condition m r q) (hq : 1 ≤ q) :
    Real.log q ≤ (E.Z ^ 5 + 1) * E.Z := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have lam_pow_bound : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.lower_bound_on_M
  have h_poly_cond : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.alg_closure_zmod_p_unitary_approximation_setup := by exact_mod_cast E.m1_le_closure
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.eta_decay_rate, E.frame_K_transformation]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.h_eta_pos_4.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.exp_neg_keta_le_three_pow
  have h_q_le_top : q ≤ E.top := by
    rcases h.2.2 with h' | h'
    · have h_upsilon_ge_one : 1 ≤ E.Υ := Nat.one_le_pow _ _ (by have := E.lower_bound_on_M; show 0 < (E.p.1.P : ℕ); omega)
      calc q = q * 1 := (mul_one _).symm
        _ ≤ q * E.Υ := Nat.mul_le_mul_left _ h_upsilon_ge_one
        _ ≤ E.top := h'
    · exact h'.le
  have q_ne_zero_4 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (q : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    have h0 : (q : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast h_q_le_top
    simpa [main_structure_spectral_character_approximation.top, main_structure_spectral_character_approximation.P] using h0
  have h2 := Real.log_le_log q_ne_zero_4 h1
  rw [Real.log_pow] at h2
  have h3 : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_root_in_subfield : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have h_root_subfield : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.Z :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := h2
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul h3 h_root_subfield h_root_in_subfield (by positivity)

theorem filtration_convolution_bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∃ κ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    F.B.step_mean = 0 ∧ norm_from_origin F.B ≤ E.Z ^ κ ∧ (u₀ F).step_mean = 0 ∧ norm_from_origin (u₀ F) ≤ E.Z ^ κ ∧
      (def_field_element_decay_and_sum_identities F).step_mean = 0 ∧ norm_from_origin (def_field_element_decay_and_sum_identities F) ≤ E.Z ^ κ := by
  obtain ⟨c₁, hc₁⟩ := exists_uniform_residual_bound (L := L)
  obtain ⟨c₂, hc₂⟩ := exists_multi_dimensional_residual_bound (L := L) 1
  refine ⟨8, c₁ + c₂, fun E hE F => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have hm1 : 1 ≤ F.m' := F.m_ge_one.trans F.m_leq_D_n
  have h_lin_indep_3 : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.m_le_z_2
  have hfr : uniform_random_variable (shifted_pair (fun ω (i : Fin F.S.r) => F.X.X' i ω)
      (fun ω => ((fun i : Fin (F.S.r + 1 - F.S.r) => F.X.X (F.S.r + i) ω), F.X.U ω))) :=
    modular_action_structure.modular_frame_parameters.Frame.measurable_split_coordinates F.X F.S.r le_rfl
  obtain ⟨hXs, -, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hfr
  have hX' : ∀ j : Fin F.S.r, uniform_random_variable (F.X.X' j) := fun j => (indep_pi_iff.1 hXs).1 j
  have h_log_height_nonneg_4 : uniform_random_variable (F.X.X 0) := by
    have h0 := modular_action_structure.modular_frame_parameters.Frame.measurable_split_coordinates F.X 0 (Nat.zero_le _)
    exact (indep_pi_iff.1 (independent_family_measure.indep_fst (independent_family_measure.pair_independent_snd h0))).1 ⟨0, by omega⟩
  have h_diff_on_ball : ∀ j : Fin F.S.r, uniform_random_variable (corrected_difference_map F j) := by
    intro j
    have hij : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (F.X.X' j) (fun ω => F.X.U ω) :=
      hi.mono (fun x y h => congrFun h j) (fun x y h => congrArg Prod.snd h)
    exact (entropy_decomposition_determinant.probabilistic_independence_bounds.Indep.rel_update (hX' j) hij
      fun u => Equiv.subRight (modular_action_structure.modular_frame_parameters.reduce_mod_q (F.S.N j) (u j))).1
  have hadm : ∀ j : Fin F.S.r, is_admissible_packing E.w E.sc F.m' (F.S.N j) := fun j =>
    F.adm j (by have h1 : (j : ℕ) < F.S.r := j.2; have h2 := F.r_eq; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact residual_vanishing E F.existence_of_threshold_c_top.1 F.existence_of_threshold_c_top.2.1 F.existence_of_threshold_c_top.2.2.2.1 F.existence_of_threshold_c_top.2.2.2.2 h_log_height_nonneg_4
  · have h : norm_from_origin F.B ^ 2 ≤ E.Z ^ 2 :=
      hc₁ E (hE.mono (by omega)) F.m (F.S.N 0) (E.weighted_step_function F.v) (F.X.X 0) F.existence_of_threshold_c_top h_log_height_nonneg_4
    have hle : norm_from_origin F.B ≤ E.Z := (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (by linarith) (by norm_num)).1 h
    exact hle.trans (le_self_pow₀ jac_det_field (by norm_num))
  · show (span_of_finset_pairwise Finset.univ fun j : Fin F.S.r => E.ℛ.sieve_map_definition (F.e j) (F.S.N j) (F.X.X' j)).step_mean = 0
    rw [sum_of_x E]
    exact Finset.sum_eq_zero fun j _ =>
      residual_vanishing E hm1 F.m_le_sc_n (filtration_truncation.spectral_index_splitting.filtration_error_term_satisfies_bounded_automorphism_family F j) (hadm j) (hX' j)
  · have hcard : (Fintype.card (Fin F.S.r) : ℝ) ≤ E.Z ^ 1 := by
      rw [Fintype.card_fin, pow_one]; exact h_lin_indep_3
    have h := hc₂ E (hE.mono (by omega)) F.m' (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j)
      (fun j => F.X.X' j) hcard
      (fun j => ⟨hm1, F.m_le_sc_n, F.m_le_z_2, filtration_truncation.spectral_index_splitting.filtration_error_term_satisfies_bounded_automorphism_family F j, hadm j⟩) hX'
    exact h.trans (pow_le_pow_right₀ jac_det_field (by norm_num))
  · show ((E.A)⁻¹ • weighted_sum_of_corrected_maps F).step_mean = 0
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous]
    have h0 : (weighted_sum_of_corrected_maps F).step_mean = 0 := by
      unfold weighted_sum_of_corrected_maps
      rw [sum_of_x E]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hm : (kernel_quotient_path_construction E.w.W (corrected_difference_map F j)).step_mean = 0 := (E.w.W.F_d_vanishes (kernel_quotient_valid (h_diff_on_ball j).1)).1
      rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hm, mul_zero]
    rw [h0, mul_zero]
  · show norm_from_origin ((E.A)⁻¹ • weighted_sum_of_corrected_maps F) ≤ E.Z ^ 8
    rw [norm_smul_nnreal]
    have h_kg_tau_le_beta : 0 < E.g.β * E.Z := mul_pos E.g.beta_pos_x (by linarith)
    have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ h_kg_tau_le_beta.le
    have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
      have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
        one_add_mul_le_pow (by norm_num) _
      have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.lower_bound_on_M
      have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
        pow_le_pow_left₀ (by norm_num) hP _
      have h3 := E.pow_le
      norm_num at h1
      linarith
    have h_pow_le_pow : E.Z ^ 5 + 1 ≤ E.Z ^ 6 := by
      have h5 : 1 ≤ E.Z ^ 5 := one_le_pow₀ jac_det_field
      have h7 : 100 * E.Z ^ 5 ≤ E.Z * E.Z ^ 5 := mul_le_mul_of_nonneg_right one_point_weighted_sum_probabilistic_independence_bounds (by positivity)
      have e : E.Z ^ 6 = E.Z * E.Z ^ 5 := by ring
      rw [e]; linarith
    have hF : ∀ j : Fin F.S.r, norm_from_origin (kernel_quotient_path_construction E.w.W (corrected_difference_map F j)) ≤ E.Z ^ 4 := by
      intro j
      have h1 := residual_squared_equals_log_card E (corrected_difference_map F j) (h_diff_on_ball j)
      have hN1 : 1 ≤ F.S.N j := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have hj : (j : ℕ) ≤ F.r := by have h1 : (j : ℕ) < F.S.r := j.2; have h2 := F.r_eq; omega
      have nonvanishing_log_representation := log_q_bound E (F.side j hj) hN1
      have hc : (Fintype.card (vec_mod_q E.w.D (F.S.N j)) : ℝ) = (F.S.N j : ℝ) ^ Fintype.card E.w.D := by
        simp [vec_mod_q, Fintype.card_pi, ZMod.card]
      have h_last_bound_3 : 0 ≤ Real.log (F.S.N j : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
      have h2 : norm_from_origin (kernel_quotient_path_construction E.w.W (corrected_difference_map F j)) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
        rw [h1, hc, Real.log_pow]
        calc ((Fintype.card E.w.D : ℕ) : ℝ) * Real.log (F.S.N j) ≤ E.Z * ((E.Z ^ 5 + 1) * E.Z) :=
              mul_le_mul hd nonvanishing_log_representation h_last_bound_3 (by linarith)
          _ ≤ E.Z * (E.Z ^ 6 * E.Z) := by gcongr
          _ = (E.Z ^ 4) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (by positivity) (by norm_num)).1 h2
    have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := fun j => by
      rw [Real.coe_toNNReal']; exact max_le (F.filtration_bound j) h_kg_tau_le_beta.le
    have hT : norm_from_origin (weighted_sum_of_corrected_maps F) ≤ F.S.r * (E.g.β * E.Z * E.Z ^ 4) := by
      unfold weighted_sum_of_corrected_maps
      refine (subadditivity_field_element_decay_and_sum_identities E _ _).trans ?_
      calc ∑ j : Fin F.S.r, norm_from_origin ((F.σ j).toNNReal • kernel_quotient_path_construction E.w.W (corrected_difference_map F j)) ≤
            ∑ _j : Fin F.S.r, E.g.β * E.Z * E.Z ^ 4 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_smul_nnreal]
            exact mul_le_mul (hσ j) (hF j) (norm_nonneg_normed_cone_structure_3 _) h_kg_tau_le_beta.le
        _ = F.S.r * (E.g.β * E.Z * E.Z ^ 4) := by simp
    rw [NNReal.coe_inv, hA]
    calc (E.g.β * E.Z)⁻¹ * norm_from_origin (weighted_sum_of_corrected_maps F) ≤ (E.g.β * E.Z)⁻¹ * (F.S.r * (E.g.β * E.Z * E.Z ^ 4)) :=
          mul_le_mul_of_nonneg_left hT (inv_nonneg.2 h_kg_tau_le_beta.le)
      _ = F.S.r * E.Z ^ 4 * ((E.g.β * E.Z)⁻¹ * (E.g.β * E.Z)) := by ring
      _ = F.S.r * E.Z ^ 4 := by rw [inv_mul_cancel₀ h_kg_tau_le_beta.ne', mul_one]
      _ ≤ E.Z * E.Z ^ 4 := mul_le_mul_of_nonneg_right h_lin_indep_3 (by positivity)
      _ = E.Z ^ 5 := by ring
      _ ≤ E.Z ^ 8 := pow_le_pow_right₀ jac_det_field (by norm_num)

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.field_element_decay_and_sum_identities

end
