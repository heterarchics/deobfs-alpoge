import Proofs.diophantine_p_adic_properties

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_4
open entropy_decomposition_determinant MvPolynomial

namespace valuation_degree_coefficient_bounds

theorem log_height_mul_le_add_gaussian_theta_transformations_3 (a b : ℤ) : negation_vector (a * b) ≤ negation_vector a + negation_vector b := by
  unfold negation_vector
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  apply max_le
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le

theorem valuation_of_product_le_sum_instance {α : Type} (t : Finset α) (x : α → ℤ) : negation_vector (∏ i ∈ t, x i) ≤ ∑ i ∈ t, negation_vector (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [negation_vector]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (log_height_mul_le_add_gaussian_theta_transformations_3 _ _).trans (by linarith)

theorem weighted_degree_bound_valuation_degree_coefficient_bounds {ι : Type} (w : ι → ℕ) (U : MvPolynomial ι ℤ) (B : ℕ) (hw : ∀ i, w i ≤ B) :
    max_poly_weight w U ≤ U.totalDegree * B := by
  unfold max_poly_weight
  apply Finset.sup_le
  intro a ha
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

theorem formula_count_bound_decay_rate (n k : ℕ) : (count_bound_formula n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [count_bound_formula]

theorem tau_coefficient_quadratic_bound {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : sum_lo_sq_times n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold sum_lo_sq_times
  rw [Nat.ceil_le, formula_count_bound_decay_rate]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem range_count_bound_decay_rate (k : ℕ) (hk : 1 ≤ k) : 0 < decay_rate_formula k ∧ decay_rate_formula k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold decay_rate_formula
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem inverse_range_x (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (count_bound_formula n k : ℝ) ∧ 1 / (count_bound_formula n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have z_sub_x_ne_zero : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [formula_count_bound_decay_rate]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) z_sub_x_ne_zero⟩

theorem nonnegativity_of_valuation_degree_coefficient_bounds (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ node_scale_map n k := by
  have := range_count_bound_decay_rate k hk
  have := inverse_range_x n k hk
  unfold node_scale_map
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

theorem upper_bound_valuation_degree_coefficient_bounds (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * node_scale_map n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have residue_ring_hom : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have h_k_ne_zero : (k : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < k).ne'
  have valuation_bound_submodule_2 : (n : ℝ) + 1 ≠ 0 := by positivity
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * node_scale_map n k = (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold node_scale_map decay_rate_formula four_times_k
    rw [formula_count_bound_decay_rate]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
  gcongr
  linarith

end valuation_degree_coefficient_bounds

open valuation_degree_coefficient_bounds in
theorem diophantine_approximation_property_main_result : valuation_degree_coefficient_bounds := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs diophantine_condition J z ρ u g τ γ M left_kernel_of_one_minus_eps hC hM rho_edge_bound
  obtain ⟨hz, hρ, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have eval2_homogeneous_scaling_compatible_embedding_lifting : (four_times_k k : ℝ) = 4 * k := by simp [four_times_k]
  have scaled_k_pow8_eq : (scaled_k_pow8 k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [scaled_k_pow8]
  have valuation_subring_integral_2 := nonnegativity_of_valuation_degree_coefficient_bounds n k hk
  have hT := upper_bound_valuation_degree_coefficient_bounds n k hk hnk
  obtain ⟨he0, he1⟩ := range_count_bound_decay_rate k hk
  obtain ⟨hr0, hr1⟩ := inverse_range_x n k hk
  have h_bound_73 : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by
    gcongr
    linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hw : ∀ l, 0 ≤ weight_vector_witt_vector_weight_filtration (s := s) n k τ u l ∧ weight_vector_witt_vector_weight_filtration (s := s) n k τ u l ≤ 1 / 4 := by
    intro l
    rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · show 0 ≤ (sum_lo_sq_times n k τ l : ℝ) * node_scale_map n k ∧ (sum_lo_sq_times n k τ l : ℝ) * node_scale_map n k ≤ 1 / 4
      have h_comp_cond : (sum_lo_sq_times n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
        exact_mod_cast tau_coefficient_quadratic_bound n k τ l (hz l).2
      refine ⟨mul_nonneg (Nat.cast_nonneg _) valuation_subring_integral_2, ?_⟩
      calc (sum_lo_sq_times n k τ l : ℝ) * node_scale_map n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * node_scale_map n k :=
            mul_le_mul_of_nonneg_right h_comp_cond valuation_subring_integral_2
        _ ≤ 1 / 4 := by linarith
    · show 0 ≤ node_scale_map n k ∧ node_scale_map n k ≤ 1 / 4
      have := mul_le_mul_of_nonneg_right hN1 valuation_subring_integral_2
      exact ⟨valuation_subring_integral_2, by linarith⟩
    · fin_cases a
      · show 0 ≤ 1 / (4 * (four_times_k k : ℝ)) ∧ 1 / (4 * (four_times_k k : ℝ)) ≤ 1 / 4
        rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · show 0 ≤ (max_poly_weight (sum_lo_sq_times n k τ) (u j f) : ℝ) * node_scale_map n k ∧ (max_poly_weight (sum_lo_sq_times n k τ) (u j f) : ℝ) * node_scale_map n k ≤ 1 / 4
        have e_mul_u_eq_zero : (max_poly_weight (sum_lo_sq_times n k τ) (u j f) : ℝ) ≤ (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have h1 := weighted_degree_bound_valuation_degree_coefficient_bounds (sum_lo_sq_times n k τ) (u j f) ((n + 1) * k ^ 2) (fun l => tau_coefficient_quadratic_bound n k τ l (hz l).2)
          have h2 : (u j f).totalDegree ≤ k := ((hu j j.isLt).1 f).1.1
          have h3 := Nat.mul_le_mul_right ((n + 1) * k ^ 2) h2
          exact_mod_cast h1.trans h3
        refine ⟨mul_nonneg (Nat.cast_nonneg _) valuation_subring_integral_2, ?_⟩
        calc (max_poly_weight (sum_lo_sq_times n k τ) (u j f) : ℝ) * node_scale_map n k ≤ (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2) * node_scale_map n k :=
              mul_le_mul_of_nonneg_right e_mul_u_eq_zero valuation_subring_integral_2
          _ = (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2 * node_scale_map n k) := by ring
          _ ≤ (k : ℝ) * (3 / (40 * (k : ℝ))) := mul_le_mul_of_nonneg_left hT hK0.le
          _ = 3 / 40 := by field_simp
          _ ≤ 1 / 4 := by norm_num
      · show 0 ≤ (1 / 4 + decay_rate_formula k) / (four_times_k k : ℝ) ∧ (1 / 4 + decay_rate_formula k) / (four_times_k k : ℝ) ≤ 1 / 4
        rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
      · show 0 ≤ (1 / (count_bound_formula n k : ℝ) + 2 * decay_rate_formula k) / (four_times_k k : ℝ) ∧
          (1 / (count_bound_formula n k : ℝ) + 2 * decay_rate_formula k) / (four_times_k k : ℝ) ≤ 1 / 4
        rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
  have intertwining_structured_decomposition_partition_3 : ∀ j < s, (∀ f, g j f ≤ scaled_k_pow8 k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      negation_vector (eval z (u j f)) ≤ (four_times_k k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ shifted_ratio k γ j ∧
      shifted_ratio k γ j + 1 / (scaled_k_pow8 k : ℝ) ≤ ∑ f, g j f * (negation_vector (eval z (u j f)) / (four_times_k k * J)) := by
    intro j hj
    obtain ⟨hf, h_submodule_pow_le, h_diag_bound, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, h_submodule_pow_le, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold scaled_k_pow8
      omega
    · unfold M'
      have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      have h2 : (∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f')) ∣ ∏ j' : Fin s, ∏ f', eval z (u j' f') :=
        Finset.dvd_prod_of_mem (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _)
      exact dvd_mul_of_dvd_right (h1.trans h2) M
    · rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
      have := mul_le_mul_of_nonneg_right hK left_kernel_of_one_minus_eps.le
      linarith [(hf f).2.2.2]
    · unfold shifted_ratio
      rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
      have : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
      exact div_nonneg (by linarith) (by positivity)
    · have hsum : ∑ f, (g j f : ℝ) * (negation_vector (eval z (u j f)) / (four_times_k k * J)) =
          (∑ f, (g j f : ℝ) * (negation_vector (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro f _
        rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
        ring
      rw [hsum]
      unfold shifted_ratio
      rw [eval2_homogeneous_scaling_compatible_embedding_lifting, scaled_k_pow8_eq]
      have h_j_bound_2 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
        rw [div_div]
        apply one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
        have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hK (by norm_num)
        nlinarith
      have e : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (2 * k) / (4 * k) = (γ j + 1 / k) / (4 * k) := by
        ring
      calc (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (1000 * (k : ℝ) ^ 8)
            ≤ (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (2 * k) / (4 * k) := by linarith
        _ = (γ j + 1 / k) / (4 * k) := e
        _ ≤ _ := by gcongr
  refine ⟨hw, intertwining_structured_decomposition_partition_3, ?_, ?_⟩
  · unfold M'
    refine mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun f _ => ?_)
    exact ((hu j j.isLt).1 f).2.2.1.ne'
  · unfold M'
    have H_product_rule : negation_vector (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ ∑ j : Fin s, ∑ f, negation_vector (eval z (u j f)) :=
      (valuation_of_product_le_sum_instance _ _).trans (Finset.sum_le_sum fun j _ => valuation_of_product_le_sum_instance _ _)
    have h_sum_bound_10 : ∑ j : Fin s, ∑ f, negation_vector (eval z (u j f)) ≤ ∑ j : Fin s, ∑ _f : φ, J / 4 :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
    have h_factorization_10 : ∑ _j : Fin s, ∑ _f : φ, J / 4 = (s : ℝ) * (Fintype.card φ : ℝ) * (J / 4) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;> ring
    have hsK : (s : ℝ) ≤ k := by exact_mod_cast hs
    have h_phi_le_s : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
    have h_le_pow_nine : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    have h_pow_le_pow_4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hK (by norm_num)
    have hs_mem_2 : (s : ℝ) * (Fintype.card φ : ℝ) ≤ (k : ℝ) ^ 9 := by
      have := mul_le_mul hsK h_phi_le_s (Nat.cast_nonneg _) hK0.le
      nlinarith
    have hA := mul_le_mul_of_nonneg_right h_le_pow_nine left_kernel_of_one_minus_eps.le
    have hB := mul_le_mul_of_nonneg_right hs_mem_2 (by linarith : (0 : ℝ) ≤ J / 4)
    have valuation_compat_3 : (0 : ℝ) ≤ (k : ℝ) ^ 9 * J := mul_nonneg (by positivity) left_kernel_of_one_minus_eps.le
    have hm_applied := log_height_mul_le_add_gaussian_theta_transformations_3 M (∏ j : Fin s, ∏ f, eval z (u j f))
    rw [scaled_k_pow8_eq, eval2_homogeneous_scaling_compatible_embedding_lifting]
    nlinarith

end bounded_height_framework.E.diophantine_approximation_main_4
