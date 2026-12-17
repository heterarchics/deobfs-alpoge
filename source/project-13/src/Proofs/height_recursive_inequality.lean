import Proofs.chamber_height_bounds

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht)

private theorem height_nonneg_witt_vector_valuation_filtration_3_3 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_quotient_subadditive_witt_vector_valuation_filtration_3 {F : Type} [Field F] [NumberField F] (x y : F) :
    ht (x / y) ≤ ht x + ht y := by
  unfold diophantine_approximation_height_bounds.ht
  rw [← add_div, div_eq_mul_inv x y]
  gcongr
  calc Height.logHeight₁ (x * y⁻¹) ≤ Height.logHeight₁ x + Height.logHeight₁ y⁻¹ :=
        Height.logHeight₁_mul_le _ _
    _ = Height.logHeight₁ x + Height.logHeight₁ y := by rw [Height.logHeight₁_inv]

private theorem height_one_le_one_height_place_bounds_2 (F : Type) [Field F] [NumberField F] : 1 ≤ height_offset F := by
  unfold height_offset normalized_log_discriminant_algebraic_number_theory_minkowski
  have h1 : 0 ≤ Real.log (finrank ℚ F) :=
    Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have h2 : 0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  linarith

private theorem existence_of_bounding_natural_number (hF : good_function_property_number_field_approximation_and_witt_vectors) (g : ℕ) : ∃ N : ℕ, g ≤ N ∧
    step_three 0 1 ((g + 1) ^ 3) ≤ N ∧ ∀ x, x ≤ (N + 2) ^ 14 → x ≤ step_three 0 2 g := by
  obtain ⟨h_growth_axioms, -, h_closed_bound⟩ := hF 0
  obtain ⟨hmono, house_pow_le_pow_house, -, -⟩ := h_closed_bound (tower_growth_function_number_field_approximation_and_witt_vectors 0) h_growth_axioms
  have h1 : (g + 1) ^ 3 ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[0 + 1] g :=
    house_pow_le_pow_house 0 g (g + 1) 3 (by simp only [Function.iterate_zero, id_eq]; omega) (by norm_num)
  refine ⟨(tower_growth_function_number_field_approximation_and_witt_vectors 0)^[10] g, hmono 0 10 g g (by norm_num) le_rfl, ?_, ?_⟩
  · calc step_three 0 1 ((g + 1) ^ 3) = (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] ((g + 1) ^ 3) := rfl
      _ ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] ((tower_growth_function_number_field_approximation_and_witt_vectors 0)^[1] g) := hmono 9 9 _ _ le_rfl h1
      _ = (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[10] g := (Function.iterate_add_apply _ 9 1 g).symm
  · intro x hx
    have h2 := house_pow_le_pow_house 10 g ((tower_growth_function_number_field_approximation_and_witt_vectors 0)^[10] g + 2) 14 (by omega) (by norm_num)
    calc x ≤ _ := hx
      _ ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[11] g := h2
      _ ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[81] g := hmono 11 81 g g (by norm_num) le_rfl
      _ = step_three 0 2 g := rfl

private theorem poly_factorial_le_factorial_pow_six (N : ℕ) :
    (N * N + 1 + N + 3) * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N) ≤
      (N + 2) ^ 14 := by
  have hm : 2 ≤ N + 2 := by omega
  calc (N * N + 1 + N + 3) * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N)
      ≤ ((N + 2) * (N + 2)) * ((2 * ((N + 2) * (N + 2) * (N + 2) * (N + 2))) * 10 *
          (N + 2) * (N + 2)) := by
        gcongr ?_ * ((?_ * 10) * ?_ * ?_)
        · nlinarith
        · have ha : N * N * (N + 1) * (N + 1) ≤ (N + 2) * (N + 2) * (N + 2) * (N + 2) := by
            gcongr <;> omega
          have hb : 2 + N ^ 2 ≤ (N + 2) * (N + 2) * (N + 2) * (N + 2) := by
            have : 2 + N ^ 2 ≤ (N + 2) * (N + 2) := by nlinarith
            calc 2 + N ^ 2 ≤ (N + 2) * (N + 2) * 1 * 1 := by simpa using this
              _ ≤ _ := by gcongr <;> omega
          omega
        · omega
        · omega
    _ = 20 * (N + 2) ^ 8 := by ring
    _ ≤ 64 * (N + 2) ^ 8 := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ (N + 2) ^ 6 * (N + 2) ^ 8 := by
        apply Nat.mul_le_mul_right
        calc 64 = 2 ^ 6 := by norm_num
          _ ≤ (N + 2) ^ 6 := Nat.pow_le_pow_left hm 6
    _ = (N + 2) ^ 14 := by ring

section Data
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : data_bundle_witt_vector_valuation_filtration_3 F s r)

private theorem d_equals_d_y : d.recursive_weight s = d.y := by
  rw [data_bundle_witt_vector_valuation_filtration_3.recursive_weight]
  simp

private theorem recursive_inequality_on_d_function {j : ℕ} (hj : j < s) :
    d.recursive_weight j + 12 * (d.K + 1) ≤ 2 * (j + 3) * (d.recursive_weight (j + 1) + 12 * (d.K + 1)) := by
  have hn : ¬ s ≤ j := by omega
  conv_lhs => rw [data_bundle_witt_vector_valuation_filtration_3.recursive_weight]
  simp only [hn, ↓reduceIte]
  nlinarith [Nat.zero_le (j * d.K), Nat.zero_le (d.recursive_weight (j + 1))]

private theorem factorial_weighted_bound (n : ℕ) : ∀ j, s - j = n → j ≤ s →
    (j + 2).factorial * (d.recursive_weight j + 12 * (d.K + 1)) ≤
      2 ^ n * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
  induction n with
  | zero =>
    intro j hn hj
    obtain rfl : j = s := by omega
    rw [d_equals_d_y]
    simp
  | succ n ih =>
    intro j hn hj
    have hjs : j < s := by omega
    have h := ih (j + 1) (by omega) (by omega)
    calc (j + 2).factorial * (d.recursive_weight j + 12 * (d.K + 1))
        ≤ (j + 2).factorial * (2 * (j + 3) * (d.recursive_weight (j + 1) + 12 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ (recursive_inequality_on_d_function d hjs)
      _ = 2 * ((j + 1 + 2).factorial * (d.recursive_weight (j + 1) + 12 * (d.K + 1))) := by
          rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.factorial_succ (j + 2)]
          ring
      _ ≤ 2 * (2 ^ n * (s + 2).factorial * (d.y + 12 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ h
      _ = 2 ^ (n + 1) * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by ring

private theorem convexity_inequality {k : ℕ} (hk : 0 < k)
    (hT : 20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T)
    (j : ℕ) : d.recursive_weight j ≤ d.T := by
  have key : d.recursive_weight j ≤ 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
    rcases le_or_gt s j with h | h
    · rw [data_bundle_witt_vector_valuation_filtration_3.recursive_weight]
      simp only [h, ↓reduceIte]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by positivity))
    · have h1 := factorial_weighted_bound d (s - j) j rfl h.le
      calc d.recursive_weight j ≤ (j + 2).factorial * (d.recursive_weight j + 12 * (d.K + 1)) :=
            le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
        _ ≤ 2 ^ (s - j) * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := h1
        _ ≤ 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
  calc d.recursive_weight j ≤ _ := key
    _ ≤ 20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) :=
        Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ d.T := hT

private theorem J_over_KT_le_threshold : d.J / (10 * d.K * d.T) ≤ d.log_threshold := by
  unfold data_bundle_witt_vector_valuation_filtration_3.log_threshold data_bundle_witt_vector_valuation_filtration_3.loc_scale
  calc d.J / (10 * d.K * d.T) = Real.log (Real.exp (d.J / (10 * d.K * d.T))) :=
        (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)

private theorem ceiling_ratio_bound {x : ℝ} {C : ℕ} (hK : 0 < d.K) (hT : 0 < d.T) (left_kernel_of_one_minus_eps : 0 < d.J)
    (hx : x ≤ C * d.J) : ⌈x / d.log_threshold⌉₊ ≤ C * 10 * d.K * d.T := by
  have hK' : (0 : ℝ) < d.K := by exact_mod_cast hK
  have hT' : (0 : ℝ) < d.T := by exact_mod_cast hT
  have hq : 0 < d.J / (10 * d.K * d.T) := by positivity
  have hs := J_over_KT_le_threshold d
  have hpos : 0 < d.log_threshold := lt_of_lt_of_le hq hs
  rw [Nat.ceil_le, div_le_iff₀ hpos]
  push_cast
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  calc x ≤ C * d.J := hx
    _ = C * 10 * d.K * d.T * (d.J / (10 * d.K * d.T)) := by field_simp
    _ ≤ C * 10 * d.K * d.T * d.log_threshold := by gcongr

private theorem polynomial_power_inequality_witt_vector_valuation_filtration_3 {B : ℕ} (hK : 0 < d.K) (hT : 0 < d.T) (left_kernel_of_one_minus_eps : 1 ≤ d.J)
    (hsr : s + r ≤ d.K) (hL : ∀ a, d.L a ≤ B * d.J) (j : ℕ) (k : Fin (s + r)) :
    d.size j k ≤ (B + d.K ^ 2) * 10 * d.K * d.T := by
  have j_squared_eq_neg_one : (0 : ℝ) < d.J := by linarith
  have hB : (0 : ℝ) ≤ B * d.J := by positivity
  have nonvanishing_log_representation : (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (d.K : ℝ) ^ 2 * d.J := by
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : (((s + r) ^ 2 : ℕ) : ℝ) ≤ (d.K : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left hsr 2
    have h0 : (0 : ℝ) ≤ ((s + r) ^ 2 : ℕ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ (d.K : ℝ) ^ 2 := by positivity
    calc (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * 1 := by gcongr
      _ ≤ (d.K : ℝ) ^ 2 * 1 := by linarith
      _ ≤ (d.K : ℝ) ^ 2 * d.J := by gcongr
  unfold data_bundle_witt_vector_valuation_filtration_3.size
  split_ifs with h
  · apply ceiling_ratio_bound d hK hT j_squared_eq_neg_one
    have hm : max (d.L ⟨k, h.2⟩) 0 ≤ B * d.J := max_le (hL _) hB
    push_cast at nonvanishing_log_representation ⊢
    linarith
  · apply ceiling_ratio_bound d hK hT j_squared_eq_neg_one
    push_cast at nonvanishing_log_representation ⊢
    linarith

private theorem v_bound_by_size_and_T {Z : ℕ} (morphism_evaluation_at_points : ∀ j k, d.size j k ≤ Z) (hy : ∀ j, d.recursive_weight j ≤ d.T)
    (j : ℕ) : d.column_weight j ≤ d.T * ((s + r) * Z) + Z + (d.T + 3) * Z := by
  have hsum : ∑ i, d.size j i ≤ (s + r) * Z := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (d.size j) Z (fun i _ => morphism_evaluation_at_points j i)
  have hsup : Finset.univ.sup (d.size j) ≤ Z := Finset.sup_le fun i _ => morphism_evaluation_at_points j i
  have first_map_eq : d.size_at_zero j ≤ Z := by
    unfold data_bundle_witt_vector_valuation_filtration_3.size_at_zero
    split_ifs
    · exact morphism_evaluation_at_points _ _
    · exact Nat.zero_le _
  have hlast : d.size_at_pred j ≤ Z := by
    unfold data_bundle_witt_vector_valuation_filtration_3.size_at_pred
    split_ifs
    · exact morphism_evaluation_at_points _ _
    · exact Nat.zero_le _
  have h1 : d.T * ∑ i, d.size j i ≤ d.T * ((s + r) * Z) := Nat.mul_le_mul_left _ hsum
  have h_rxj_in_o := hy j
  unfold data_bundle_witt_vector_valuation_filtration_3.column_weight
  split_ifs
  · have : (d.recursive_weight j + 3) * d.size_at_zero j ≤ (d.T + 3) * Z :=
      Nat.mul_le_mul (by omega) first_map_eq
    omega
  · have : d.recursive_weight j * d.size_at_pred j ≤ (d.T + 3) * Z :=
      Nat.mul_le_mul (by omega) hlast
    omega

end Data

private theorem linear_form_bound_in_number_field {F : Type} [Field F] [NumberField F] {s r g : ℕ} (d : data_bundle_witt_vector_valuation_filtration_3 F s r)
    {γ : Type} [Fintype γ] (c : γ → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    {G : ℕ → ℕ} (h_height_bound_4 : height_growth_bound_algebraic_independence_bounding G)
    (hQ : ∀ a l, bounded_rational_expression ((g + 1) ^ 3) (Sum.elim c d.x) (V a l))
    (hx : ∑ l, ht (d.x l) ≤ d.K * d.J) (hsr : s + r ≤ d.K)
    (left_kernel_of_one_minus_eps : conductor_sum c + height_offset F ≤ d.J)
    (h_measure_bound_3 : ∀ a, d.L a ≤ ∑ l, ∑ b, ht (scaled_matrix_by_vector d.x V l b) + 2 * height_offset F) (a : Fin s) :
    d.L a ≤ ((d.K * d.K * (G ((g + 1) ^ 3) + 1) * (d.K + 1) + 2 : ℕ) : ℝ) * d.J := by
  set M : ℕ := G ((g + 1) ^ 3) with matrix_def_proof
  have hfe := height_one_le_one_height_place_bounds_2 F
  have hc0 : 0 ≤ ∑ q, ht (c q) := Finset.sum_nonneg fun q _ => height_nonneg_witt_vector_valuation_filtration_3_3 _
  have hx0 : ∀ l, 0 ≤ ht (d.x l) := fun l => height_nonneg_witt_vector_valuation_filtration_3_3 _
  have hxl : ∀ l, ht (d.x l) ≤ d.K * d.J := fun l =>
    (Finset.single_le_sum (fun l _ => hx0 l) (Finset.mem_univ l)).trans hx
  have height_sum_bound_4 : ∑ q, ht (c q) + 1 + height_offset F ≤ d.J := by
    unfold conductor_sum at left_kernel_of_one_minus_eps; linarith
  have hJ1 : 1 ≤ d.J := by linarith
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ d.K := Nat.cast_nonneg _
  have log_height_bound : ∀ l b, ht (scaled_matrix_by_vector d.x V l b) ≤ (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J := by
    intro l b
    have h1 := h_height_bound_4 ((g + 1) ^ 3) F _ (Sum.elim c d.x) (V b l) (hQ b l)
    rw [Fintype.sum_sum_type] at h1
    simp only [Sum.elim_inl, Sum.elim_inr] at h1
    have h2 := height_quotient_subadditive_witt_vector_valuation_filtration_3 (V b l) (d.x l)
    have h3 : ht (V b l) ≤ M * (d.J + d.K * d.J) := by
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hM)
    show ht (V b l / d.x l) ≤ _
    have h4 := hxl l
    push_cast
    nlinarith
  have hsum : ∑ l, ∑ b, ht (scaled_matrix_by_vector d.x V l b) ≤
      (((s + r) * s : ℕ) : ℝ) * ((((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J) := by
    calc ∑ l, ∑ b, ht (scaled_matrix_by_vector d.x V l b)
        ≤ ∑ _l : Fin s ⊕ Fin r, ∑ _b : Fin s, (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun b _ => log_height_bound l b
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
  have hss : (((s + r) * s : ℕ) : ℝ) ≤ ((d.K * d.K : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul hsr (by omega)
  have hP0 : (0 : ℝ) ≤ (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J := by positivity
  have h5 := mul_le_mul_of_nonneg_right hss hP0
  have reduction_coordinate_height_dichotomy : height_offset F ≤ d.J := by linarith
  calc d.L a ≤ _ := h_measure_bound_3 a
    _ ≤ ((d.K * d.K : ℕ) : ℝ) * ((((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J) + 2 * d.J := by
        linarith
    _ = _ := by push_cast; ring

theorem main_result_from_hypotheses_a : property_from_hypotheses_a := by
  intro hF h_height_bound_4 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC
  obtain ⟨hk, hs, hr, hsr, h_d_in_adjoin, h_kernel_bound_2, hKW, hθ, obtain_hyp, h_first, -, -, left_kernel_of_one_minus_eps, hx, -, hQ, -, hMin, -, -⟩ :=
    hP
  obtain ⟨-, hmono, -, h_measure_bound_3, -⟩ := hMin
  obtain ⟨h_c_witness, -, -, -⟩ := hC
  have hK : 0 < d.K := by omega
  have hT : 0 < d.T := by omega
  obtain ⟨N, h_g_le_n, hMN, hN⟩ := existence_of_bounding_natural_number hF g
  have h_pos_zero_two : (1 : ℝ) ≤ step_three 0 2 g := by
    have : 1 ≤ step_three 0 2 g := hN 1 (Nat.one_le_pow _ _ (by omega))
    exact_mod_cast this
  have hfe := height_one_le_one_height_place_bounds_2 F
  have hc1 : 1 ≤ conductor_sum c := by
    unfold conductor_sum
    have : 0 ≤ ∑ q, ht (c q) := Finset.sum_nonneg fun q _ => height_nonneg_witt_vector_valuation_filtration_3_3 _
    linarith
  have hJ' : conductor_sum c + height_offset F ≤ d.J :=
    le_trans (le_mul_of_one_le_left (by linarith) h_pos_zero_two) left_kernel_of_one_minus_eps
  have hL := linear_form_bound_in_number_field d c V h_height_bound_4 hQ hx hsr hJ' h_measure_bound_3
  have morphism_evaluation_at_points := polynomial_power_inequality_witt_vector_valuation_filtration_3 d hK hT (by linarith) hsr hL
  have hy := convexity_inequality d hk obtain_hyp
  have k_subset_k' : d.K + 1 ≤ (d.K + 1) ^ d.K := Nat.le_self_pow hK.ne' _
  have hKN : d.K ≤ N := by omega
  have h_degree_le_n : d.T ≤ N := by omega
  have threshold_bound_2 : (d.K * d.K * (step_three 0 1 ((g + 1) ^ 3) + 1) * (d.K + 1) + 2 + d.K ^ 2) * 10 * d.K *
      d.T ≤ (N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N := by
    gcongr
  have coefficients_realizable_as_mvpolynomials := poly_factorial_le_factorial_pow_six N
  have one_le_first : 1 ≤ d.first := le_max_left _ _
  have first_le_s : d.first ≤ s := by
    refine max_le hs ?_
    calc _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_filter_le _ _
      _ = s := by simp
  have homogeneous_scaling_identity : 0 ≤ d.log_threshold := by
    have := J_over_KT_le_threshold d
    have : 0 ≤ d.J / (10 * d.K * d.T) := by
      apply div_nonneg (by linarith)
      positivity
    linarith
  simp only [elimination_data_witt_vector_valuation_filtration_3.parameter_constraints_structure_lattice_approximation_construction, data_bundle_witt_vector_valuation_filtration_3.build_chain_data]
  refine ⟨one_le_first, first_le_s, by rw [d_equals_d_y]; exact hθ, h_c_witness, ?_, ?_, ?_⟩
  · intro j
    refine ⟨hN _ ?_, fun i => hN _ ?_⟩
    · refine le_trans (v_bound_by_size_and_T d morphism_evaluation_at_points hy j) (le_trans ?_ coefficients_realizable_as_mvpolynomials)
      calc d.T * ((s + r) * _) + _ + (d.T + 3) * _
          ≤ N * (N * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N)) +
            (N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N +
            (N + 3) * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N) := by
            gcongr
            omega
        _ = _ := by ring
    · refine le_trans (morphism_evaluation_at_points j i) (le_trans threshold_bound_2 (le_trans ?_ coefficients_realizable_as_mvpolynomials))
      exact Nat.le_mul_of_pos_left _ (by omega)
  · intro i hi1 norm_inv_two_i_complex_le_one
    have kernel_nonzero : (i : ℕ) + 1 ≠ d.first := by omega
    have hlast : d.size_at_pred (i + 1) = d.size (i + 1) i := by
      unfold data_bundle_witt_vector_valuation_filtration_3.size_at_pred
      rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      congr 1
    unfold data_bundle_witt_vector_valuation_filtration_3.column_weight
    rw [ite_eq_right_of_eq_false _ _ (eq_false kernel_nonzero), hlast, Nat.add_sub_cancel]
    exact le_tsub_add
  · refine ⟨d.size_at_zero d.first, ?_, ?_⟩
    · intro i hi
      have h0 : 0 < s + r := by omega
      unfold data_bundle_witt_vector_valuation_filtration_3.size_at_zero
      rw [dite_eq_left_of_eq_true (eq_true h0)]
      unfold data_bundle_witt_vector_valuation_filtration_3.size
      have ha : ((⟨0, h0⟩ : Fin (s + r)) : ℕ) < d.first ∧ ((⟨0, h0⟩ : Fin (s + r)) : ℕ) < s :=
        ⟨one_le_first, hs⟩
      have hb : (i : ℕ) < d.first ∧ (i : ℕ) < s := ⟨hi, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hb)]
      apply Nat.ceil_mono
      apply div_le_div_of_nonneg_right _ homogeneous_scaling_identity
      gcongr
      exact hmono (Fin.mk_le_mk.2 (Nat.zero_le _))
    · unfold data_bundle_witt_vector_valuation_filtration_3.column_weight
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      exact le_tsub_add

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField bounded_height_framework.field_jacobian_criterion_main

namespace lu_decomposition
variable {F : Type} [Field F]

theorem det_update_col_identity {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (c : ι → F) :
    ((1 : Matrix ι ι F).updateCol i₀ c).det = c i₀ := by
  have h : c = fun k => ∑ i, c i • (1 : Matrix ι ι F) k i := by
    ext k; simp [Matrix.one_apply]
  conv_lhs => rw [h]
  rw [Matrix.det_updateCol_sum, Matrix.det_one]
  simp

theorem mul_update_col_identity {ι κ : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (c : ι → F)
    (M : Matrix ι κ F) (l : ι) (k : κ) :
    ((1 : Matrix ι ι F).updateCol i₀ c * M) l k = c l * M i₀ k + if l = i₀ then 0 else M l k := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [Matrix.updateCol_self]
  congr 1
  rw [Finset.sum_congr rfl fun m hm => by
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hm)]]
  simp [Matrix.one_apply]

theorem scaled_inverse_column_decomposition {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (i₀ : ι) (a : ι → F)
    (u : F) (hu : u ≠ 0) (ha : a i₀ ≠ 0) (N : Matrix ι κ F) (Y : Matrix ι κ F)
    (B : Matrix κ κ F)
    (h : ((1 : Matrix ι ι F).updateCol i₀ fun l => a l / u)⁻¹ * N = Y * B) (l : ι) (k : κ) :
    u * N l k = ∑ i, (u * (if l = i₀ then 0 else Y l i) + a l * Y i₀ i) * B i k := by
  set A := (1 : Matrix ι ι F).updateCol i₀ fun l => a l / u with hA
  have det_bound_divisibility : IsUnit A.det := by
    rw [hA, det_update_col_identity]
    exact (div_ne_zero ha hu).isUnit
  have hN : N = A * (Y * B) := by
    rw [← h, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ det_bound_divisibility, Matrix.one_mul]
  rw [hN, hA, mul_update_col_identity]
  simp only [Matrix.mul_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  split_ifs
  · simp
    field_simp
  · field_simp
    ring

theorem lu_decomposition_exists (hD : irreducible_decomposition) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) :
    M = (choose_lu_decomposition M τ).1 * (choose_lu_decomposition M τ).2 ∧ ∀ i k, k < i → (choose_lu_decomposition M τ).2 i k = 0 := by
  unfold choose_lu_decomposition
  split_ifs with h
  · have hex : ∃ p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F, bounded_lu_decomposition M τ p.1 p.2 := by
      obtain ⟨Y, B, h_y_b⟩ := hD F ι n M τ h
      exact ⟨(Y, B), h_y_b⟩
    have := Classical.epsilon_spec hex
    exact ⟨this.1, this.2.1⟩
  · exact ⟨(Matrix.mul_one M).symm, fun i k hik => Matrix.one_apply_ne hik.ne'⟩

end lu_decomposition

open lu_decomposition in
theorem namespace_instantiation_witt_vector_valuation_filtration_3 : lu_decomposition := by
  intro hD F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  have hx : ∀ l, d.x l ≠ 0 := hP.2.2.2.2.2.2.2.2.2.2.2.1.ne_zero
  have hu : ∀ a, d.u a ≠ 0 := fun a => (hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 a).1
  have boolean_component_weight : ∀ b, d.inverse_flag b ≠ 0 := by
    intro b
    unfold data_bundle_witt_vector_valuation_filtration_3.inverse_flag
    split_ifs
    · exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos _)).ne')
    · exact one_ne_zero
  refine ⟨by simp [data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way, data_bundle_witt_vector_valuation_filtration_3.inverse_flag], fun f => ?_⟩
  dsimp only [data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way]
  refine ⟨fun l => ⟨?_, ?_⟩, rfl, fun j => ⟨?_, ?_, fun l k' => ?_, ?_⟩⟩
  · have hz : d.u (ch.shape f).real ^ (-((ch.shape f).e l)) =
        d.u (ch.shape f).real ^ (-((ch.shape f).e l)).toNat /
          d.u (ch.shape f).real ^ ((ch.shape f).e l).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hu _)]
      congr 1
      omega
    rw [hz]
    have := pow_ne_zero ((ch.shape f).e l).toNat (hu (ch.shape f).real)
    field_simp
  · exact div_mul_cancel₀ _ (mul_ne_zero (hx l) (zpow_ne_zero _ (hu _)))
  · intro h i
    simp [h]
  · intro q hq
    exact (lu_decomposition_exists hD _ _).2 _ _ hq
  · have hfr : (d.build_chain_data ch).param_matrix (d.sum_elim_three_way ch e) j l k' = d.param_matrix (ch.π j) j l k' := rfl
    change _ * _ * (d.build_chain_data ch).param_matrix (d.sum_elim_three_way ch e) j l k' = _
    rw [hfr]
    have hM : d.reduction_matrix ch (ch.shape f) j =
        (d.step_decomposition_threshold_weight_reduction_data ch f j).1 * (d.step_decomposition_threshold_weight_reduction_data ch f j).2 :=
      (lu_decomposition_exists hD _ _).1
    unfold data_bundle_witt_vector_valuation_filtration_3.reduction_matrix at hM
    rw [Matrix.mul_assoc] at hM
    by_cases hk : (ch.shape f).kind = 1
    · simp only [place_transition_matrix, hk, ↓reduceIte] at hM
      have height_bound_bilinear := scaled_inverse_column_decomposition (ch.shape f).i₀ (fun l => ((ch.shape f).e l : F)) _ (hu _)
        (by exact_mod_cast (hC.1 f).2.2 hk) _ _ _ hM l k'
      rw [Matrix.mul_diagonal] at height_bound_bilinear
      simp only [hk, true_and, ↓reduceIte]
      linear_combination height_bound_bilinear
    · simp only [place_transition_matrix, hk, ↓reduceIte, Matrix.one_mul] at hM
      have h3 := congrFun (congrFun hM l) k'
      rw [Matrix.mul_diagonal, Matrix.mul_apply] at h3
      simp only [hk, false_and, ↓reduceIte, mul_zero, add_zero, mul_assoc, ← Finset.mul_sum, ← h3]
      ring
  · rw [mul_assoc]
    exact div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (hu _)) (pow_ne_zero _ (boolean_component_weight _)))
end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField

private lemma diagonal_entry_nonzero_matrix_log_division_identities (hD : irreducible_decomposition) {F ι : Type} [Field F] {n : ℕ}
    (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (i : Fin n) : (choose_lu_decomposition M τ).2 i i ≠ 0 := by
  unfold choose_lu_decomposition
  split_ifs with h
  · obtain ⟨Y, B, h_y_b⟩ := hD F ι n M τ h
    have hs : bounded_lu_decomposition M τ (Classical.epsilon fun p :
        Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        bounded_lu_decomposition M τ p.1 p.2).1 (Classical.epsilon fun p : Matrix ι (Fin n) F ×
        Matrix (Fin n) (Fin n) F => bounded_lu_decomposition M τ p.1 p.2).2 :=
      Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        bounded_lu_decomposition M τ p.1 p.2) ⟨(Y, B), h_y_b⟩
    intro h0
    have hi := hs.2.2.1 i
    rw [h0, zero_mul] at hi
    exact h i.succ hi.symm
  · simp

private lemma d_nonzero {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : data_bundle_witt_vector_valuation_filtration_3 F s r)
    (b : Bool) : d.inverse_flag b ≠ 0 := by
  have homogeneous_scaling_identity : d.loc_scale ≠ 0 := (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
  cases b <;> simp [data_bundle_witt_vector_valuation_filtration_3.inverse_flag, homogeneous_scaling_identity]

theorem nonzero_property_from_galois_invariant_approximation : nonzero_property_from_hypotheses := by
  intro hD F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_extra_6, -, -, -, -, hK, -⟩ := hP
  refine ⟨fun l => h_extra_6.ne_zero l, fun a => ⟨(hK.1 a).1, d_nonzero d a⟩, fun j => ⟨?_, ?_⟩⟩
  · exact hC.2.2.1 j
  · intro f i
    exact diagonal_entry_nonzero_matrix_log_division_identities hD _ _ i

end bounded_height_framework.witt_vector_valuation_filtration

end
