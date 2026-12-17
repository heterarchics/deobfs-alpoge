import Proofs.variable_index_bounds

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
open entropy_decomposition_determinant MvPolynomial

private theorem abs_log_mul_le_add (a b : ℤ) : bounded_height_framework.negation_vector (a * b) ≤ bounded_height_framework.negation_vector a + bounded_height_framework.negation_vector b := by
  unfold bounded_height_framework.negation_vector
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le ?_ ?_)
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · push_cast
    rw [abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le

private theorem abs_product_le_sum_abs {α : Type} (t : Finset α) (x : α → ℤ) :
    bounded_height_framework.negation_vector (∏ i ∈ t, x i) ≤ ∑ i ∈ t, bounded_height_framework.negation_vector (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [bounded_height_framework.negation_vector]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (abs_log_mul_le_add _ _).trans (by linarith)

private theorem weighted_degree_bound_bounds_group_4 {ι : Type} {w : ι → ℕ} {B : ℕ} (U : MvPolynomial ι ℤ)
    (hw : ∀ i, w i ≤ B) :
    max_weight w U ≤ U.totalDegree * B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

private theorem formula_bounds_group {n k : ℕ} :
    (scaling_factor_bounds_group n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [scaling_factor_bounds_group]

private theorem upper_bound_bounds_group {ι : Type} {n k : ℕ} {τ : ι → ℝ} {l : ι} (h : τ l ≤ 1 / 4) :
    ceiling_weighted_value n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [ceiling_weighted_value, Nat.ceil_le, formula_bounds_group]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

private theorem bounds_bounds_group_2 {k : ℕ} (hk : 1 ≤ k) :
    0 < small_error_bound_bounds_group k ∧ small_error_bound_bounds_group k ≤ 1 / 40 := by
  have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hk)
  exact ⟨by unfold small_error_bound_bounds_group; positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

private theorem reciprocal_bounds {n k : ℕ} (hk : 1 ≤ k) :
    0 < 1 / (scaling_factor_bounds_group n k : ℝ) ∧ 1 / (scaling_factor_bounds_group n k : ℝ) ≤ 1 / 4 := by
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [formula_bounds_group]
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩

private theorem bounds_bounds_group_3 {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) :
    0 ≤ normalized_bound n k ∧
      ((n : ℝ) + 1) * (k : ℝ) ^ 2 * normalized_bound n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have residue_ring_hom : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * normalized_bound n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold normalized_bound small_error_bound_bounds_group linear_factor_bounds_group
    rw [formula_bounds_group]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ?_⟩
  · unfold normalized_bound
    have := (bounds_bounds_group_2 hk).1
    have := (reciprocal_bounds (n := n) hk).1
    positivity
  · rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
    gcongr
    linarith

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem cardinality_bounds_by_threshold (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    Fintype.card (variable_index_type_bounds_group ι φ s) ≤ large_threshold_bounds_group k ∧
      Fintype.card (auxiliary_index_type_bounds_group κ φ s) ≤ large_threshold_bounds_group k ∧
      Fintype.card φ ≤ large_threshold_bounds_group k ∧ n ≤ large_threshold_bounds_group k ∧ s ≤ large_threshold_bounds_group k ∧ k < large_threshold_bounds_group k ∧
      1 ≤ k := by
  have hk : 1 ≤ k := by omega
  have h_is_integral_9 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have hs_mem : s * Fintype.card φ ≤ k ^ 2 := sq k ▸ Nat.mul_le_mul hs hφ
  simp only [large_threshold_bounds_group, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

theorem main_construction_properties_bounds_group (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {diophantine_condition : ℕ} {J : ℝ} {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ}
    {γ : ℕ → ℝ} {M : ℤ} (left_kernel_of_one_minus_eps : 0 < J) (hC : bounded_height_framework.hilbert_nullstellensatz_core.diophantine_approximation_conditions s k diophantine_condition J z ρ u g τ γ) (hM : M
        ≠ 0)
    (h_main_2 : bounded_height_framework.negation_vector M ≤ k * J) :
    (∀ l, 0 ≤ real_evaluation_map (s := s) n k τ u l ∧ real_evaluation_map (s := s) n k τ u l ≤ 1 / 4) ∧
    (∀ j < s, (∀ f, g j f ≤ large_threshold_bounds_group k ∧ 0 < eval z (u j f) ∧
        eval z (u j f) ∣ weighted_product_evaluation_bounds_group s z u M ∧ bounded_height_framework.negation_vector (eval z (u j f)) ≤ (linear_factor_bounds_group k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ normalized_gamma_shift k γ j ∧
      normalized_gamma_shift k γ j + 1 / (large_threshold_bounds_group k : ℝ) ≤
        ∑ f, g j f * (bounded_height_framework.negation_vector (eval z (u j f)) / (linear_factor_bounds_group k * J))) ∧
    weighted_product_evaluation_bounds_group s z u M ≠ 0 ∧
      bounded_height_framework.negation_vector (weighted_product_evaluation_bounds_group s z u M) ≤ (large_threshold_bounds_group k : ℝ) * (linear_factor_bounds_group k * J) := by
  obtain ⟨hz, -, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have eval2_homogeneous_scaling_compatible_embedding_lifting : (linear_factor_bounds_group k : ℝ) = 4 * k := by simp [linear_factor_bounds_group]
  have scaled_k_pow8_eq : (large_threshold_bounds_group k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [large_threshold_bounds_group]
  obtain ⟨valuation_subring_integral_2, hT⟩ := bounds_bounds_group_3 hk hnk
  obtain ⟨he0, he1⟩ := bounds_bounds_group_2 hk
  obtain ⟨hr0, hr1⟩ := reciprocal_bounds (n := n) hk
  have h_bound_35 : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by gcongr; linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have h_approx_bound_6 : ∀ l, (ceiling_weighted_value n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := fun l => by
    exact_mod_cast upper_bound_bounds_group (hz l).2
  refine ⟨fun l => ?_, fun j hj => ?_, ?_, ?_⟩
  · rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · change 0 ≤ (ceiling_weighted_value n k τ l : ℝ) * normalized_bound n k ∧
        (ceiling_weighted_value n k τ l : ℝ) * normalized_bound n k ≤ 1 / 4
      exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right (h_approx_bound_6 l) valuation_subring_integral_2]⟩
    · change 0 ≤ normalized_bound n k ∧ normalized_bound n k ≤ 1 / 4
      exact ⟨valuation_subring_integral_2, by nlinarith [mul_le_mul_of_nonneg_right hN1 valuation_subring_integral_2]⟩
    · fin_cases a
      · change 0 ≤ 1 / (4 * (linear_factor_bounds_group k : ℝ)) ∧ 1 / (4 * (linear_factor_bounds_group k : ℝ)) ≤ 1 / 4
        rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · change 0 ≤ (max_weight (ceiling_weighted_value n k τ) (u j f) : ℝ) * normalized_bound n k ∧
          (max_weight (ceiling_weighted_value n k τ) (u j f) : ℝ) * normalized_bound n k ≤ 1 / 4
        have hE : (max_weight (ceiling_weighted_value n k τ) (u j f) : ℝ) ≤
            k * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have := (weighted_degree_bound_bounds_group_4 (u j f) fun l => upper_bound_bounds_group (hz l).2).trans
            (Nat.mul_le_mul_right ((n + 1) * k ^ 2) ((hu j j.isLt).1 f).1.1)
          exact_mod_cast this
        have : (k : ℝ) * (3 / (40 * k)) = 3 / 40 := by field_simp
        refine ⟨by positivity, ?_⟩
        nlinarith [mul_le_mul_of_nonneg_right hE valuation_subring_integral_2, mul_le_mul_of_nonneg_left hT hK0.le]
      · change 0 ≤ (1 / 4 + small_error_bound_bounds_group k) / (linear_factor_bounds_group k : ℝ) ∧
          (1 / 4 + small_error_bound_bounds_group k) / (linear_factor_bounds_group k : ℝ) ≤ 1 / 4
        rw [eval2_homogeneous_scaling_compatible_embedding_lifting, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
      · change 0 ≤ (1 / (scaling_factor_bounds_group n k : ℝ) + 2 * small_error_bound_bounds_group k) / (linear_factor_bounds_group k : ℝ) ∧
          (1 / (scaling_factor_bounds_group n k : ℝ) + 2 * small_error_bound_bounds_group k) / (linear_factor_bounds_group k : ℝ) ≤ 1 / 4
        rw [eval2_homogeneous_scaling_compatible_embedding_lifting, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
  · obtain ⟨hf, h_submodule_pow_le, h_diag_bound, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, h_submodule_pow_le, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold large_threshold_bounds_group
      omega
    · have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      exact dvd_mul_of_dvd_right (h1.trans (Finset.dvd_prod_of_mem
        (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _))) M
    · rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
      nlinarith [(hf f).2.2.2, mul_le_mul_of_nonneg_right hK left_kernel_of_one_minus_eps.le]
    · exact div_nonneg (add_nonneg h_diag_bound (by positivity)) (Nat.cast_nonneg _)
    · have hsum : ∑ f, (g j f : ℝ) * (bounded_height_framework.negation_vector (eval z (u j f)) / (linear_factor_bounds_group k * J)) =
          (∑ f, (g j f : ℝ) * (bounded_height_framework.negation_vector (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
        ring
      have h_j_bound_2 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
        rw [div_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [pow_le_pow_right₀ hK (by norm_num : 2 ≤ 8)]
      rw [hsum, normalized_gamma_shift, eval2_homogeneous_scaling_compatible_embedding_lifting, scaled_k_pow8_eq]
      calc (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (1000 * (k : ℝ) ^ 8)
          ≤ (γ j + 1 / k) / (4 * k) := by
            rw [show (γ j + 1 / k) / (4 * k) = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) +
              1 / (2 * k) / (4 * k) by ring]
            linarith
        _ ≤ _ := by gcongr
  · exact mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ =>
      Finset.prod_ne_zero_iff.mpr fun f _ => ((hu j j.isLt).1 f).2.2.1.ne')
  · have H_product_rule : bounded_height_framework.negation_vector (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ (s * Fintype.card φ : ℕ) * (J / 4) :=
      calc bounded_height_framework.negation_vector (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ ∑ j : Fin s, ∑ f, bounded_height_framework.negation_vector (eval z (u j
          f)) :=
            (abs_product_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => abs_product_le_sum_abs _ _)
        _ ≤ ∑ _j : Fin s, ∑ _f : φ, J / 4 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
        _ = (s * Fintype.card φ : ℕ) * (J / 4) := by simp [mul_assoc]
    have hs_mem : ((s * Fintype.card φ : ℕ) : ℝ) ≤ (k : ℝ) ^ 9 := by
      have : s * Fintype.card φ ≤ k ^ 9 :=
        (Nat.mul_le_mul hs hφ).trans (sq k ▸ Nat.pow_le_pow_right hk (by norm_num))
      exact_mod_cast this
    have h_le_pow_nine : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    rw [weighted_product_evaluation_bounds_group, scaled_k_pow8_eq, eval2_homogeneous_scaling_compatible_embedding_lifting]
    nlinarith [abs_log_mul_le_add M (∏ j : Fin s, ∏ f, eval z (u j f)),
      mul_le_mul_of_nonneg_right h_le_pow_nine left_kernel_of_one_minus_eps.le,
      mul_le_mul_of_nonneg_right hs_mem (by linarith : (0 : ℝ) ≤ J / 4)]

end multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
