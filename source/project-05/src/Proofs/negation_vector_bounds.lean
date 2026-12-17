import Proofs.assignment_weight_existence
import Proofs.covering_system_tower_height

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace negation_vector_bounds

theorem negation_vector_at_zero_is_zero : negation_vector 0 = 0 := by simp [negation_vector]

theorem opaque_function_log_bound (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    negation_vector (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have term_qmixkq : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have nonvanishing_log_representation : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : negation_vector (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem sz_and_ratio_bounds (hd_one_one : parameter_growth_conditions) {k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    (24 : ℝ) ≤ tower_height k ∧ 2 / (tower_height k : ℝ) ≤ inverse_twelve_k_sq k / k ∧ inverse_twelve_k_sq k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((block_count_with_ceil d n k s + 2) * (k + 1)) + 2 ≤ inverse_twelve_k_sq k / k * tower_height k := by
  obtain ⟨-, -, -, -, hg, -, hlast⟩ := hd_one_one k s hk hs
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hR1 : (1:ℝ) ≤ tower_height k := by exact_mod_cast tower_height_at_least_one k
  have k_at_least_three : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : inverse_twelve_k_sq k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold inverse_twelve_k_sq; ring
  have h_log_nonneg_7 : 0 ≤ Real.log (tower_height k : ℝ) := Real.log_nonneg hR1
  have h_log_two_nonneg : 0 ≤ Real.log ((k:ℝ) + 1) := Real.log_nonneg (by linarith)
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h2 : 2 ≤ (tower_height k : ℝ) / (12 * (k:ℝ) ^ 3) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k) h_log_nonneg_7, mul_nonneg (by linarith : (0:ℝ) ≤ k) h_log_two_nonneg]
  have h_sq_le_pow4 : 24 * (k:ℝ) ^ 3 ≤ tower_height k := by rw [le_div_iff₀ hpos] at h2; linarith
  refine ⟨by nlinarith, ?_, ?_, (hg d n hd hn).2.1⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem opaque_zero_le_t_minus_invR_times_J {t R J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (ht : 1 / R ≤ t) : negation_vector 0 ≤ (t - 1 / R) * J := by
  rw [negation_vector_at_zero_is_zero]; exact mul_nonneg (by linarith) left_kernel_of_one_minus_eps

theorem a_le_t_minus_invR_times_J {a τ t e R J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) left_kernel_of_one_minus_eps
  linarith

theorem a_le_t_minus_invR_times_J_t_eq_one {a t R J : ℝ} (ht : t = 1) (left_kernel_of_one_minus_eps : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 left_kernel_of_one_minus_eps
  nlinarith

theorem two_a_le_t_minus_invR_times_J {a t R J : ℝ} (ht : t = 1) (left_kernel_of_one_minus_eps : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 left_kernel_of_one_minus_eps
  nlinarith

theorem a_le_t_minus_invR_times_J_general {a L t τ e R J : ℝ} (ha : a ≤ L) (hL : L + 2 ≤ e * R) (ht : τ + e ≤ t) (hτ : 0 ≤ τ)
    (he : 2 / R ≤ e) (hR : 0 < R) (tower_height_le_j : R ≤ J) : a ≤ (t - 1 / R) * J := by
  have hr : 0 < 1 / R := by positivity
  have h2 : 2 * (1 / R) ≤ e := by rw [show 2 * (1 / R) = 2 / R by ring]; exact he
  have h1 : 0 ≤ e - 1 / R := by linarith
  have h3 : (e - 1 / R) * R ≤ (t - 1 / R) * J := mul_le_mul (by linarith) tower_height_le_j hR.le (by linarith)
  have h4 : (e - 1 / R) * R = e * R - 1 := by rw [sub_mul, one_div, inv_mul_cancel₀ hR.ne']
  linarith

theorem a_le_t_minus_invR_times_J_with_Q {a t L Q' R J e : ℝ} (ht : t = 1) (ha : a ≤ J / Q' + L) (hQ' : R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (tower_height_le_j : R ≤ J) : a ≤ (t - 1 / R) * J := by
  subst ht
  have h_r_nonneg : 0 < R := by linarith
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have h1 : J / Q' ≤ J / R := div_le_div_of_nonneg_left j_squared_eq_neg_one h_r_nonneg hQ'
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left j_squared_eq_neg_one (by norm_num) hR
  have h3 : e * R ≤ R / 12 := by nlinarith
  have h4 : (1 - 1 / R) * J = J - J / R := by ring
  rw [h4]; linarith

theorem Q_times_opaque_zero_le_J {Q J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) : Q * negation_vector 0 ≤ J := by rw [negation_vector_at_zero_is_zero, mul_zero]; exact left_kernel_of_one_minus_eps

theorem Q_a_le_J {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (left_kernel_of_one_minus_eps : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem bound_qa_le_j_negation_vector_bounds_3 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (left_kernel_of_one_minus_eps : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h_r_nonneg : 0 < R := by linarith
  have j_squared_eq_neg_one : 0 ≤ J := by nlinarith
  have h_q_pos : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ h_q_pos h_r_nonneg]; nlinarith
  have h_coeff_eq_11 : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 j_squared_eq_neg_one
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left j_squared_eq_neg_one (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have reduction_coordinate_height_dichotomy : Q * R ≤ J := by nlinarith
  nlinarith

end negation_vector_bounds

open negation_vector_bounds in
theorem main_result_val_property : implication_to_val_property := by
  intro h_27 hd_one_one ι κ φ _ _ _ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_146 Q J z ρ u g τ γ x left_kernel_of_one_minus_eps hH hA h_tau_eq
  have hk : 1 ≤ k := by omega
  obtain ⟨h_bound_16, e2_intertwining, h_inv_twelve_bound, hL⟩ := sz_and_ratio_bounds hd_one_one (d := Fintype.card ι) (n := n) hk main_result_146 c1 shifted_cl_index
  have h_r_nonneg : (0:ℝ) < tower_height k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (tower_height k : ℝ) ≤ J := by exact_mod_cast left_kernel_of_one_minus_eps
  have h_log_height_nonneg_2 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have tower_height_le_j : (tower_height k : ℝ) ≤ J := by nlinarith
  have h_pos_2 : (0:ℝ) < J := by linarith
  have j_squared_eq_neg_one : (0:ℝ) ≤ J := h_pos_2.le
  have he1 : 1 / (tower_height k : ℝ) ≤ inverse_twelve_k_sq k / k := by
    have : 1 / (tower_height k : ℝ) ≤ 2 / (tower_height k : ℝ) := by gcongr; norm_num
    linarith
  have h_tower_height_bound : (tower_height k : ℝ) ≤ (((Q + 1) * tower_height k : ℕ) : ℝ) := by push_cast; nlinarith
  have h_cast_le_2 : ((Q:ℝ) + 1) * (tower_height k : ℝ) ≤ (((Q + 1) * tower_height k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have q_pos_2 : 0 < (Q + 1) * tower_height k := Nat.mul_pos (Nat.succ_pos Q) (tower_height_at_least_one k)
  obtain ⟨hz, hρ, hu⟩ := hH
  have g_nonzero_tau : ∀ l, 0 ≤ τ l := fun l => by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ negation_vector (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h h_pos_2
    linarith [(hz l).1]
  obtain ⟨-, hA2, -⟩ := hA
  have h_tm_bound : ∀ m, 1 / (tower_height k : ℝ) ≤ (normalized_index_value x m : ℝ) := fun m => by linarith [(hA2 m).1, g_nonzero_tau m]
  have htT : ∀ l, 1 / (tower_height k : ℝ) ≤ (node_scale_map (κ := κ) x l : ℝ) := by
    have h1 : 1 / (tower_height k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one h_r_nonneg]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact h_tm_bound m
    · exact h1
    · exact h1
    · exact h_tm_bound m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (block_count_from_fintype ι n s k + 1)) m, ((gp m : ℕ)) ≤ block_count_with_ceil (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change negation_vector (evaluate_y_over_D (s := s) (k := k) n z ρ u v l) ≤ ((node_scale_map (κ := κ) x l : ℝ) - 1 / (tower_height k : ℝ)) * J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact opaque_zero_le_t_minus_invR_times_J j_squared_eq_neg_one (htT _)
    · exact opaque_zero_le_t_minus_invR_times_J j_squared_eq_neg_one (htT _)
    · exact opaque_zero_le_t_minus_invR_times_J j_squared_eq_neg_one (htT _)
    · exact opaque_zero_le_t_minus_invR_times_J j_squared_eq_neg_one (htT _)
    · exact opaque_zero_le_t_minus_invR_times_J j_squared_eq_neg_one (htT _)
    · exact a_le_t_minus_invR_times_J j_squared_eq_neg_one (hz m).1 (hA2 m).1 he1
    · exact opaque_zero_le_t_minus_invR_times_J j_squared_eq_neg_one (htT _)
    · exact a_le_t_minus_invR_times_J_t_eq_one NNReal.coe_one j_squared_eq_neg_one ((hu j j.2).1 f).2.2.2 h_bound_16
    · by_cases hji : j ≤ i
      · have boolean_component_weight : evaluate_y_over_D (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = z m :=
          if_pos hji
        rw [boolean_component_weight]; exact a_le_t_minus_invR_times_J j_squared_eq_neg_one (hz m).1 (hA2 m).1 he1
      · have boolean_component_weight : evaluate_y_over_D (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [boolean_component_weight]; exact opaque_zero_le_t_minus_invR_times_J j_squared_eq_neg_one (htT _)
    · exact opaque_zero_le_t_minus_invR_times_J j_squared_eq_neg_one (htT _)
    · exact a_le_t_minus_invR_times_J_general (opaque_function_log_bound k (hgp gp m)) hL (hA2 m).1 (g_nonzero_tau m) e2_intertwining h_r_nonneg tower_height_le_j
    · exact a_le_t_minus_invR_times_J_with_Q NNReal.coe_one (h_27 ι k _ (block_count_with_ceil (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 q_pos_2
        (hgp gp) (hρ c).1) h_tower_height_bound h_bound_16 hL h_inv_twelve_bound tower_height_le_j
    · exact a_le_t_minus_invR_times_J_with_Q NNReal.coe_one (h_27 ι k _ (block_count_with_ceil (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 q_pos_2
        (hgp gp) ((hu j j.2).1 f).1) h_tower_height_bound h_bound_16 hL h_inv_twelve_bound tower_height_le_j
    · by_cases hji : j ≤ i
      · have boolean_component_weight : evaluate_y_over_D (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [boolean_component_weight]; exact a_le_t_minus_invR_times_J_general (opaque_function_log_bound k (hgp gp m)) hL (hA2 m).1 (g_nonzero_tau m) e2_intertwining h_r_nonneg tower_height_le_j
      · have boolean_component_weight : evaluate_y_over_D (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [boolean_component_weight]; exact opaque_zero_le_t_minus_invR_times_J j_squared_eq_neg_one (htT _)
    · exact opaque_zero_le_t_minus_invR_times_J j_squared_eq_neg_one (htT _)
  · intro v boolean_component_weight l
    change (Q : ℝ) * negation_vector (evaluate_y_over_D (s := s) (k := k) n z ρ u v l) ≤ J
    rcases v with _ | i | ⟨i, gp⟩
    · exact Q_times_opaque_zero_le_J j_squared_eq_neg_one
    · exact absurd rfl (boolean_component_weight i)
    · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact Q_a_le_J h_log_height_nonneg_2 (opaque_function_log_bound k (hgp gp m)) hL h_inv_twelve_bound h_r_nonneg hJ'
      · exact bound_qa_le_j_negation_vector_bounds_3 h_log_height_nonneg_2 (h_27 ι k _ (block_count_with_ceil (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 q_pos_2
          (hgp gp) (hρ c).1) h_cast_le_2 h_bound_16 hL h_inv_twelve_bound hJ'
      · exact bound_qa_le_j_negation_vector_bounds_3 h_log_height_nonneg_2 (h_27 ι k _ (block_count_with_ceil (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 q_pos_2
          (hgp gp) ((hu j j.2).1 f).1) h_cast_le_2 h_bound_16 hL h_inv_twelve_bound hJ'
      · by_cases hji : j ≤ i
        · have boolean_component_weight : evaluate_y_over_D (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
              ((gp m : ℕ) : ℤ) := if_pos hji
          rw [boolean_component_weight]; exact Q_a_le_J h_log_height_nonneg_2 (opaque_function_log_bound k (hgp gp m)) hL h_inv_twelve_bound h_r_nonneg hJ'
        · have boolean_component_weight : evaluate_y_over_D (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
            if_neg hji
          rw [boolean_component_weight]; exact Q_times_opaque_zero_le_J j_squared_eq_neg_one
      · exact Q_times_opaque_zero_le_J j_squared_eq_neg_one
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change indicator_weight_hilbert_nullstellensatz_core κ x i l = node_scale_map (κ := κ) x l ∨ (indicator_weight_hilbert_nullstellensatz_core κ x i l = 0 ∧ evaluate_y_over_D (s := s) (k := k) n z ρ u (.inr (.inl i)) l = 0)
    unfold indicator_weight_hilbert_nullstellensatz_core
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [prefix_filter_set]) hl
      · exact absurd (by simp [prefix_filter_set]) hl
      · exact absurd (by simp [prefix_filter_set]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [prefix_filter_set, h])
        exact if_neg hji
      · exact absurd (by simp [prefix_filter_set]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hpf
      have hfi : x.2.2.2 i f = true := (List.mem_filter.1 hf).2
      have hf' := (hu i i.2).1 f
      have opaque_X_property_from_group_data := h_tau_eq i f hfi
      rw [le_div_iff₀ h_pos_2] at opaque_X_property_from_group_data
      change 0 < eval z (u i f) ∧ J / (tower_height k : ℝ) ≤ negation_vector (eval z (u i f)) ∧
        2 * negation_vector (eval z (u i f)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (tower_height k : ℝ)) * J
      refine ⟨hf'.2.2.1, ?_, two_a_le_t_minus_invR_times_J NNReal.coe_one j_squared_eq_neg_one hf'.2.2.2 h_bound_16⟩
      have : J / (tower_height k : ℝ) = 1 / (tower_height k : ℝ) * J := by ring
      rw [this]; exact opaque_X_property_from_group_data
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hu i i.2).2.1 hab) (List.Nodup.filter _ (Finset.nodup_toList _))

end bounded_height_framework.hilbert_nullstellensatz_core
