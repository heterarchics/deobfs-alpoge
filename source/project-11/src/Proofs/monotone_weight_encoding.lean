import Proofs.sz_logarithmic_bounds
import Proofs.growth_bound_estimates

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.combinatorial_weight_encoding
open bounded_height_framework bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant MvPolynomial

variable [size_parameter_class]

private theorem monotone_upper_bound_combinatorial_weight_encoding {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (left_kernel_of_one_minus_eps : 0 ≤ J)
    (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

theorem instance_combinatorial_weight_encoding : auxiliary_nondivisibility_result := by
  intro h_15 ι κ φ _ _ _ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index h_indicator_sum Q J pl w g τ γ M q y e ρ x left_kernel_of_one_minus_eps hτ hw
      q_in_span_2 h_y_decomp hρ
      h_representation hA
  have hk : 1 ≤ k := by omega
  obtain ⟨h_bound_12, e2_intertwining, h_inv_twelve_bound, hL⟩ := sz_and_log_bounds h_indicator_sum hk
  have h_r_nonneg : (0:ℝ) < size_parameter_class.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (size_parameter_class.sz k : ℝ) ≤ J := by exact_mod_cast left_kernel_of_one_minus_eps
  have h_log_height_nonneg_2 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have tower_height_le_j : (size_parameter_class.sz k : ℝ) ≤ J := by nlinarith
  have h_pos_2 : (0:ℝ) < J := by linarith
  have j_squared_eq_neg_one : (0:ℝ) ≤ J := h_pos_2.le
  have he1 : 1 / (size_parameter_class.sz k : ℝ) ≤ tower_double_exp_bound.inv_twelve_k_sq k / k := by
    have : 1 / (size_parameter_class.sz k : ℝ) ≤ 2 / (size_parameter_class.sz k : ℝ) := by gcongr; norm_num
    linarith
  have h_cast_le : ((Q:ℝ) + 1) * (size_parameter_class.sz k : ℝ) ≤ (((Q + 1) * size_parameter_class.sz k : ℕ) : ℝ) :=
      by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * size_parameter_class.sz k : ℕ) : ℝ) := by nlinarith
  have q_pos_2 : 0 < (Q + 1) * size_parameter_class.sz k := Nat.mul_pos (Nat.succ_pos Q)
      (by have := size_parameter_class.lam_ge_100 k; omega)
  have g_nonzero_tau : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have h_tm_bound : ∀ m, 1 / (size_parameter_class.sz k : ℝ) ≤ (normalized_vertex_weight x m : ℝ) := fun m =>
      by linarith [(hA2 m).1, g_nonzero_tau m]
  have htT : ∀ l, 1 / (size_parameter_class.sz k : ℝ) ≤ (vertex_weight_fn (κ := κ) x l : ℝ) := by
    have h1 : 1 / (size_parameter_class.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one h_r_nonneg]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact h_tm_bound m
    · exact h1
    · exact h1
    · exact h_tm_bound m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (tower_double_exp_bound.bound_index ι n s k + 1)) m, ((gp m : ℕ)) ≤
      tower_double_exp_bound.bound_d_n_M (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ l, (Q:ℝ) * (negation_vector (y l) - e l * Real.log q) ≤ J := fun l =>
    monotone_upper_bound_combinatorial_weight_encoding h_log_height_nonneg_2 hQQ' j_squared_eq_neg_one (h_y_decomp l).2
  have norm_nonneg_z : ∀ l : tower_double_exp_bound.entropy_method_data ι κ φ s, ((0:ℕ):ℝ) * Real.log q ≤
      ((vertex_weight_fn (κ := κ) x l : ℝ) - 1 /
      (size_parameter_class.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) j_squared_eq_neg_one
  have hs0 : ∀ a : ℤ, (Q:ℝ) * negation_vector a ≤ J → (Q:ℝ) * (negation_vector a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h =>
      by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have intertwining_structured_decomposition_partition_3 : ∀ (j : Fin s) (f : φ), (e (pl j f) : ℝ) * Real.log q ≤ J / 4 := fun j f => by
    have h1 := (h_y_decomp (pl j f)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j f)).2 j_squared_eq_neg_one
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((adic_divisibility_auxiliary.degree_map_on_type (κ := κ) (s := s) (k := k) n e pl v l : ℕ) :
        ℝ) * Real.log q ≤
        ((vertex_weight_fn (κ := κ) x l : ℝ) - 1 / (size_parameter_class.sz k : ℝ)) * J ∧
      (Q : ℝ) * (negation_vector (adic_divisibility_auxiliary.evaluate_sum_on_type (s := s) (k := k) n y w ρ pl v l) -
        ((adic_divisibility_auxiliary.degree_map_on_type (κ := κ) (s := s) (k := k) n e pl v l : ℕ) :
            ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨norm_nonneg_z _, hs0 _ (tower_double_exp_bound.floor_function_bound j_squared_eq_neg_one)⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (tower_double_exp_bound.floor_function_bound j_squared_eq_neg_one)⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (tower_double_exp_bound.floor_function_bound j_squared_eq_neg_one)⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (tower_double_exp_bound.floor_function_bound j_squared_eq_neg_one)⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (tower_double_exp_bound.floor_function_bound j_squared_eq_neg_one)⟩
    · exact ⟨tower_double_exp_bound.bound_from_shifted_time j_squared_eq_neg_one (h_y_decomp m).1 (hA2 m).1 he1, log_height_upper_bound_height_bounds_and_monotonicity m⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (tower_double_exp_bound.floor_function_bound j_squared_eq_neg_one)⟩
    · refine ⟨tower_double_exp_bound.bound_at_unit_time NNReal.coe_one j_squared_eq_neg_one (intertwining_structured_decomposition_partition_3 j f) h_bound_12, ?_⟩
      have h := log_height_upper_bound_height_bounds_and_monotonicity (pl j f)
      rw [h_representation j j.2 f] at h
      exact h
    · by_cases hji : j ≤ i
      · have boolean_component_weight : adic_divisibility_auxiliary.evaluate_sum_on_type (s := s) (k := k) n y w ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j,
          m))))) = y m :=
          if_pos hji
        have homogeneous_form_eval_diophantine_approximation_main_2 : adic_divisibility_auxiliary.degree_map_on_type (κ := κ) (s := s) (k := k) n e pl
            (.inr (.inl i)) (.inr (.inr (.inr (.inl
            (j, m))))) =
            e m := if_pos hji
        rw [boolean_component_weight, homogeneous_form_eval_diophantine_approximation_main_2]; exact ⟨tower_double_exp_bound.bound_from_shifted_time j_squared_eq_neg_one (h_y_decomp m).1 (hA2 m).1 he1, log_height_upper_bound_height_bounds_and_monotonicity m⟩
      · have boolean_component_weight : adic_divisibility_auxiliary.evaluate_sum_on_type (s := s) (k := k) n y w ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j,
          m))))) = 0 :=
          if_neg hji
        have homogeneous_form_eval_diophantine_approximation_main_2 : adic_divisibility_auxiliary.degree_map_on_type (κ := κ) (s := s) (k := k) n e pl
            (.inr (.inl i)) (.inr (.inr (.inr (.inl
            (j, m))))) =
            0 := if_neg hji
        rw [boolean_component_weight, homogeneous_form_eval_diophantine_approximation_main_2]; exact ⟨norm_nonneg_z _, hs0 _ (tower_double_exp_bound.floor_function_bound j_squared_eq_neg_one)⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (tower_double_exp_bound.floor_function_bound j_squared_eq_neg_one)⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (tower_double_exp_bound.bound_qa_le_j_recursive_bound_estimates h_log_height_nonneg_2
          (tower_double_exp_bound.log_bound_for_integral_element k (hgp gp m)) hL h_inv_twelve_bound h_r_nonneg hJ')⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (tower_double_exp_bound.bound_qa_le_j_extended h_log_height_nonneg_2
          (h_15 ι k _ (tower_double_exp_bound.bound_d_n_M (Fintype.card ι) n k s) J (ρ c)
          (fun m =>
        (gp m : ℕ)) c1
        q_pos_2 (hgp gp) (hρ c)) h_cast_le h_bound_12 hL h_inv_twelve_bound hJ')⟩
    · have boolean_component_weight : adic_divisibility_auxiliary.evaluate_sum_on_type (s := s) (k := k) n y w ρ pl
          (.inr (.inr (i, gp))) (.inr (.inr (.inl (j, f)))) =
          ((gp (pl j f) : ℕ) : ℤ) := by
        show eval (fun m => ((gp m : ℕ) : ℤ)) (X (pl j f) : MvPolynomial ι ℤ) = _
        rw [MvPolynomial.eval_X]
      rw [boolean_component_weight]
      exact ⟨norm_nonneg_z _, hs0 _ (tower_double_exp_bound.bound_qa_le_j_recursive_bound_estimates h_log_height_nonneg_2
          (tower_double_exp_bound.log_bound_for_integral_element k (hgp gp _)) hL h_inv_twelve_bound h_r_nonneg hJ')⟩
    · by_cases hji : j ≤ i
      · have boolean_component_weight : adic_divisibility_auxiliary.evaluate_sum_on_type (s := s) (k := k) n y w ρ pl
            (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl
          (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [boolean_component_weight]; exact ⟨norm_nonneg_z _, hs0 _ (tower_double_exp_bound.bound_qa_le_j_recursive_bound_estimates h_log_height_nonneg_2
            (tower_double_exp_bound.log_bound_for_integral_element k (hgp gp m)) hL h_inv_twelve_bound h_r_nonneg hJ')⟩
      · have boolean_component_weight : adic_divisibility_auxiliary.evaluate_sum_on_type (s := s) (k := k) n y w ρ pl
            (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl
          (j, m))))) =
            0 := if_neg hji
        rw [boolean_component_weight]; exact ⟨norm_nonneg_z _, hs0 _ (tower_double_exp_bound.floor_function_bound j_squared_eq_neg_one)⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (tower_double_exp_bound.floor_function_bound j_squared_eq_neg_one)⟩
  · intro v boolean_component_weight
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (boolean_component_weight i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change indicator_weight_combinatorial_weight_encoding κ x i l = vertex_weight_fn (κ := κ) x l ∨
      (indicator_weight_combinatorial_weight_encoding κ x i l = 0 ∧ adic_divisibility_auxiliary.evaluate_sum_on_type (s := s) (k := k) n y w ρ pl
          (.inr (.inl i)) l = 0)
    unfold indicator_weight_combinatorial_weight_encoding
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [tower_double_exp_bound.filtered_prefix_subset]) hl
      · exact absurd (by simp [tower_double_exp_bound.filtered_prefix_subset]) hl
      · exact absurd (by simp [tower_double_exp_bound.filtered_prefix_subset]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [tower_double_exp_bound.filtered_prefix_subset, h])
        exact if_neg hji
      · exact absurd (by simp [tower_double_exp_bound.filtered_prefix_subset]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hpf
      obtain ⟨-, hw0, h_bound_result_2, h_pos_weight⟩ := (hw i i.2).1 f
      change 0 < w i f ∧ ¬ (q : ℤ) ∣ w i f ∧ 2 * negation_vector (w i f) ≤ (((1 : ℝ≥0) : ℝ) - 1 /
          (size_parameter_class.sz k : ℝ)) * J
      exact ⟨hw0, fun hq => q_in_span_2 (hq.trans h_bound_result_2),
          tower_double_exp_bound.doubled_bound_at_unit_time NNReal.coe_one j_squared_eq_neg_one h_pos_weight h_bound_12⟩
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hw i i.2).2 hab) (List.Nodup.filter _
          (Finset.nodup_toList _))

end multivariate_polynomial_homogeneous.combinatorial_weight_encoding
