import Proofs.polynomial_bound_statements
import Proofs.negation_vector_bounds_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds negation_vector_bounds height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)
variable [size_bound_class]

namespace height_integer_embedding

variable {F : Type} [Field F] [NumberField F]

theorem height_integer_embedding_2 (a : ℤ) : log_house (a : 𝓞 F) = negation_vector a := by
  unfold log_house negation_vector
  congr 2
  have h : ((a : 𝓞 F) : F) = ((a : ℤ) : F) := rfl
  rw [h, house_intCast, Int.cast_abs]

theorem height_zero_is_zero_height_integer_embedding : log_house (0 : 𝓞 F) = 0 := by
  have h := height_integer_embedding_2 (F := F) 0
  rw [Int.cast_zero] at h
  rw [h, negation_vector_at_zero_is_zero]

theorem height_nat_upper_bound (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    log_house (a : 𝓞 F) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have e : log_house (a : 𝓞 F) = negation_vector (a : ℤ) := by rw [← height_integer_embedding_2 (F := F), Int.cast_natCast]
  rw [e]; exact opaque_function_log_bound k h

theorem monotone_mul_le {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (left_kernel_of_one_minus_eps : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

end height_integer_embedding

open height_integer_embedding in
theorem height_properties_bundle_implies : height_integer_embedding := by
  intro h_20 F _ _ ι κ _ _ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector h_indicator_sum Q J pl w g τ γ M q y e ρ x left_kernel_of_one_minus_eps hτ hw h_y_decomp hρ h_representation hA
  have hk : 1 ≤ k := by omega
  obtain ⟨h_bound_12, e2_intertwining, h_inv_twelve_bound, hL⟩ := sz_and_ratio_bounds h_indicator_sum hk
  have h_r_nonneg : (0:ℝ) < size_bound_class.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (size_bound_class.sz k : ℝ) ≤ J := by exact_mod_cast left_kernel_of_one_minus_eps
  have h_log_height_nonneg_2 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have tower_height_le_j : (size_bound_class.sz k : ℝ) ≤ J := by nlinarith
  have h_pos : (0:ℝ) < J := by linarith
  have j_squared_eq_neg_one : (0:ℝ) ≤ J := h_pos.le
  have he1 : 1 / (size_bound_class.sz k : ℝ) ≤ inverse_twelve_k_sq k / k := by
    have : 1 / (size_bound_class.sz k : ℝ) ≤ 2 / (size_bound_class.sz k : ℝ) := by gcongr; norm_num
    linarith
  have h_cast_le_2 : ((Q:ℝ) + 1) * (size_bound_class.sz k : ℝ) ≤ (((Q + 1) * size_bound_class.sz k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * size_bound_class.sz k : ℕ) : ℝ) := by nlinarith
  have q_pos_2 : 0 < (Q + 1) * size_bound_class.sz k := Nat.mul_pos (Nat.succ_pos Q) (by have := size_bound_class.sigma_tendsto_at_top k; omega)
  have g_nonzero_tau : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have h_tm_bound : ∀ m, 1 / (size_bound_class.sz k : ℝ) ≤ (normalized_index_value x m : ℝ) := fun m => by linarith [(hA2 m).1, g_nonzero_tau m]
  have htT : ∀ l, 1 / (size_bound_class.sz k : ℝ) ≤ (node_scale_map (κ := κ) x l : ℝ) := by
    have h1 : 1 / (size_bound_class.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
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
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ l, (Q:ℝ) * (log_house (y l) - e l * Real.log q) ≤ J := fun l =>
    monotone_mul_le h_log_height_nonneg_2 hQQ' j_squared_eq_neg_one (h_y_decomp l).2
  have norm_nonneg_z : ∀ l : diagram_energy_bounds ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤ ((node_scale_map (κ := κ) x l : ℝ) - 1 / (size_bound_class.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) j_squared_eq_neg_one
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * log_house a ≤ J → (Q:ℝ) * (log_house a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have h_l_zero : (Q:ℝ) * log_house (0 : 𝓞 F) ≤ J := by rw [height_zero_is_zero_height_integer_embedding, mul_zero]; exact j_squared_eq_neg_one
  have logHeight_nat_bound : ∀ a : ℕ, a ≤ block_count_with_ceil (Fintype.card ι) n k s → (Q:ℝ) * log_house (a : 𝓞 F) ≤ J := fun a ha =>
    Q_a_le_J h_log_height_nonneg_2 (height_nat_upper_bound k ha) hL h_inv_twelve_bound h_r_nonneg hJ'
  have intertwining_structured_decomposition_partition_3 : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (h_y_decomp (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 j_squared_eq_neg_one
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((truncated_exponent_component (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((node_scale_map (κ := κ) x l : ℝ) - 1 / (size_bound_class.sz k : ℝ)) * J ∧
      (Q : ℝ) * (log_house (truncated_oval_component (s := s) (k := k) n y ρ pl v l) -
        ((truncated_exponent_component (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨a_le_t_minus_invR_times_J j_squared_eq_neg_one (h_y_decomp m).1 (hA2 m).1 he1, log_height_upper_bound_height_bounds_and_monotonicity m⟩
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨a_le_t_minus_invR_times_J_t_eq_one NNReal.coe_one j_squared_eq_neg_one (intertwining_structured_decomposition_partition_3 j) h_bound_12, log_height_upper_bound_height_bounds_and_monotonicity (pl j)⟩
    · by_cases hji : j ≤ i
      · have boolean_component_weight : truncated_oval_component (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have homogeneous_form_eval_diophantine_approximation_main_2 : truncated_exponent_component (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            e m := ite_eq_left hji
        rw [boolean_component_weight, homogeneous_form_eval_diophantine_approximation_main_2]; exact ⟨a_le_t_minus_invR_times_J j_squared_eq_neg_one (h_y_decomp m).1 (hA2 m).1 he1, log_height_upper_bound_height_bounds_and_monotonicity m⟩
      · have boolean_component_weight : truncated_oval_component (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have homogeneous_form_eval_diophantine_approximation_main_2 : truncated_exponent_component (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [boolean_component_weight, homogeneous_form_eval_diophantine_approximation_main_2]; exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (logHeight_nat_bound _ (hgp gp m))⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (bound_qa_le_j_negation_vector_bounds_3 h_log_height_nonneg_2 (h_20 F ι k _ (block_count_with_ceil (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        q_pos_2 (hgp gp) (hρ c)) h_cast_le_2 h_bound_12 hL h_inv_twelve_bound hJ')⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (logHeight_nat_bound _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have boolean_component_weight : truncated_oval_component (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [boolean_component_weight]; exact ⟨norm_nonneg_z _, hs0 _ (logHeight_nat_bound _ (hgp gp m))⟩
      · have boolean_component_weight : truncated_oval_component (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [boolean_component_weight]; exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
  · intro v boolean_component_weight
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (boolean_component_weight i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change indicator_weight_hilbert_nullstellensatz_core κ x i l = node_scale_map (κ := κ) x l ∨
      (indicator_weight_hilbert_nullstellensatz_core κ x i l = 0 ∧ truncated_oval_component (s := s) (k := k) n y ρ pl (.inr (.inl i)) l = 0)
    unfold indicator_weight_hilbert_nullstellensatz_core
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [prefix_filter_set]) hl
      · exact absurd (by simp [prefix_filter_set]) hl
      · exact absurd (by simp [prefix_filter_set]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [prefix_filter_set, h])
        exact ite_eq_right hji
      · exact absurd (by simp [prefix_filter_set]) hl
  · intro r hr f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
    change y (pl i) ∣ M ∧ 2 * local_height_weight (y (pl i)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (size_bound_class.sz k : ℝ)) * J
    obtain ⟨-, h_bound_result_2, h_pos_weight⟩ := hw i i.2
    rw [h_representation i i.2]
    exact ⟨h_bound_result_2, two_a_le_t_minus_invR_times_J NNReal.coe_one j_squared_eq_neg_one h_pos_weight h_bound_12⟩

theorem over_result_main : over_statement := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
