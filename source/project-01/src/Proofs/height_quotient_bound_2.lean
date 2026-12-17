import Proofs.langlands_chamber_conditions

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial NumberField Module bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure number_field_data
open bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.field_jacobian_criterion_main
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

private theorem height_one_le_one_height_place_bounds_2 (F : Type) [Field F] [NumberField F] : 1 ≤ height_bound_constant_def F := by
  unfold height_bound_constant_def normalized_log_discriminant_algebraic_number_theory_minkowski
  have h1 : 0 ≤ Real.log (finrank ℚ F) :=
    Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have h2 : 0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  linarith

private theorem tower_iterate_size_bound (hF : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (g : ℕ) : ∃ N : ℕ, g ≤ N ∧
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

private theorem poly_factorial_inequality (N : ℕ) :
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

private theorem d_equals_d_y : d.codimension_irreducible_component_dimension_3 s = d.y := by
  rw [data_bundle_witt_vector_valuation_filtration_3.codimension_irreducible_component_dimension_3]
  simp

private theorem recursive_inequality_on_d_function {j : ℕ} (hj : j < s) :
    d.codimension_irreducible_component_dimension_3 j + 12 * (d.K + 1) ≤ 2 * (j + 3) * (d.codimension_irreducible_component_dimension_3 (j + 1) + 12 * (d.K + 1)) := by
  have hn : ¬ s ≤ j := by omega
  conv_lhs => rw [data_bundle_witt_vector_valuation_filtration_3.codimension_irreducible_component_dimension_3]
  simp only [hn, ↓reduceIte]
  nlinarith [Nat.zero_le (j * d.K), Nat.zero_le (d.codimension_irreducible_component_dimension_3 (j + 1))]

private theorem factorial_weighted_bound (n : ℕ) : ∀ j, s - j = n → j ≤ s →
    (j + 2).factorial * (d.codimension_irreducible_component_dimension_3 j + 12 * (d.K + 1)) ≤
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
    calc (j + 2).factorial * (d.codimension_irreducible_component_dimension_3 j + 12 * (d.K + 1))
        ≤ (j + 2).factorial * (2 * (j + 3) * (d.codimension_irreducible_component_dimension_3 (j + 1) + 12 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ (recursive_inequality_on_d_function d hjs)
      _ = 2 * ((j + 1 + 2).factorial * (d.codimension_irreducible_component_dimension_3 (j + 1) + 12 * (d.K + 1))) := by
          rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.factorial_succ (j + 2)]
          ring
      _ ≤ 2 * (2 ^ n * (s + 2).factorial * (d.y + 12 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ h
      _ = 2 ^ (n + 1) * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by ring

private theorem convexity_inequality {k : ℕ} (hk : 0 < k)
    (hT : 20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T)
    (j : ℕ) : d.codimension_irreducible_component_dimension_3 j ≤ d.T := by
  have key : d.codimension_irreducible_component_dimension_3 j ≤ 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
    rcases le_or_gt s j with h | h
    · rw [data_bundle_witt_vector_valuation_filtration_3.codimension_irreducible_component_dimension_3]
      simp only [h, ↓reduceIte]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by positivity))
    · have h1 := factorial_weighted_bound d (s - j) j rfl h.le
      calc d.codimension_irreducible_component_dimension_3 j ≤ (j + 2).factorial * (d.codimension_irreducible_component_dimension_3 j + 12 * (d.K + 1)) :=
            le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
        _ ≤ 2 ^ (s - j) * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := h1
        _ ≤ 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
  calc d.codimension_irreducible_component_dimension_3 j ≤ _ := key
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

private theorem v_bound_by_size_and_T {Z : ℕ} (morphism_evaluation_at_points : ∀ j k, d.size j k ≤ Z) (hy : ∀ j, d.codimension_irreducible_component_dimension_3 j ≤ d.T)
    (j : ℕ) : d.shifted_n j ≤ d.T * ((s + r) * Z) + Z + (d.T + 3) * Z := by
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
  unfold data_bundle_witt_vector_valuation_filtration_3.shifted_n
  split_ifs
  · have : (d.codimension_irreducible_component_dimension_3 j + 3) * d.size_at_zero j ≤ (d.T + 3) * Z :=
      Nat.mul_le_mul (by omega) first_map_eq
    omega
  · have : d.codimension_irreducible_component_dimension_3 j * d.size_at_pred j ≤ (d.T + 3) * Z :=
      Nat.mul_le_mul (by omega) hlast
    omega

end Data

private theorem linear_form_bound_in_number_field {F : Type} [Field F] [NumberField F] {s r g : ℕ} (d : data_bundle_witt_vector_valuation_filtration_3 F s r)
    {γ : Type} [Fintype γ] (c : γ → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    {G : ℕ → ℕ} (h_height_bound_16 : height_bound_from_witness G)
    (hQ : ∀ a l, bounded_rational_expression ((g + 1) ^ 3) (Sum.elim c d.x) (V a l))
    (hx : ∑ l, ht (d.x l) ≤ d.K * d.J) (hsr : s + r ≤ d.K)
    (left_kernel_of_one_minus_eps : conductor_sum c + height_bound_constant_def F ≤ d.J)
    (h_measure_bound_6 : ∀ a, d.L a ≤ ∑ l, ∑ b, ht (scaled_matrix_by_vector d.x V l b) + 2 * height_bound_constant_def F) (a : Fin s) :
    d.L a ≤ ((d.K * d.K * (G ((g + 1) ^ 3) + 1) * (d.K + 1) + 2 : ℕ) : ℝ) * d.J := by
  set M : ℕ := G ((g + 1) ^ 3) with matrix_def_proof
  have hfe := height_one_le_one_height_place_bounds_2 F
  have hc0 : 0 ≤ ∑ q, ht (c q) := Finset.sum_nonneg fun q _ => height_nonneg_witt_vector_valuation_filtration_3_3 _
  have hx0 : ∀ l, 0 ≤ ht (d.x l) := fun l => height_nonneg_witt_vector_valuation_filtration_3_3 _
  have hxl : ∀ l, ht (d.x l) ≤ d.K * d.J := fun l =>
    (Finset.single_le_sum (fun l _ => hx0 l) (Finset.mem_univ l)).trans hx
  have height_sum_bound_4 : ∑ q, ht (c q) + 1 + height_bound_constant_def F ≤ d.J := by
    unfold conductor_sum at left_kernel_of_one_minus_eps; linarith
  have hJ1 : 1 ≤ d.J := by linarith
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ d.K := Nat.cast_nonneg _
  have log_height_bound_2 : ∀ l b, ht (scaled_matrix_by_vector d.x V l b) ≤ (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J := by
    intro l b
    have h1 := h_height_bound_16 ((g + 1) ^ 3) F _ (Sum.elim c d.x) (V b l) (hQ b l)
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
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun b _ => log_height_bound_2 l b
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
  have hss : (((s + r) * s : ℕ) : ℝ) ≤ ((d.K * d.K : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul hsr (by omega)
  have hP0 : (0 : ℝ) ≤ (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J := by positivity
  have h5 := mul_le_mul_of_nonneg_right hss hP0
  have reduction_coordinate_height_dichotomy : height_bound_constant_def F ≤ d.J := by linarith
  calc d.L a ≤ _ := h_measure_bound_6 a
    _ ≤ ((d.K * d.K : ℕ) : ℝ) * ((((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J) + 2 * d.J := by
        linarith
    _ = _ := by push_cast; ring

theorem main_result_from_hypotheses_a : property_from_hypotheses_a := by
  intro hF h_height_bound_16 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC
  obtain ⟨hk, hs, hr, hsr, h_d_in_adjoin, h_kernel_bound_3, hKW, hθ, obtain_hyp, h_first_3, -, -, left_kernel_of_one_minus_eps, hx, -, hQ, -, hMin, -, -⟩ :=
    hP
  obtain ⟨-, hmono, -, h_measure_bound_6, -⟩ := hMin
  obtain ⟨h_c_witness, -, -, -⟩ := hC
  have hK : 0 < d.K := by omega
  have hT : 0 < d.T := by omega
  obtain ⟨N, h_g_le_n, hMN, hN⟩ := tower_iterate_size_bound hF g
  have h_pos_zero_two : (1 : ℝ) ≤ step_three 0 2 g := by
    have : 1 ≤ step_three 0 2 g := hN 1 (Nat.one_le_pow _ _ (by omega))
    exact_mod_cast this
  have hfe := height_one_le_one_height_place_bounds_2 F
  have hc1 : 1 ≤ conductor_sum c := by
    unfold conductor_sum
    have : 0 ≤ ∑ q, ht (c q) := Finset.sum_nonneg fun q _ => height_nonneg_witt_vector_valuation_filtration_3_3 _
    linarith
  have hJ' : conductor_sum c + height_bound_constant_def F ≤ d.J :=
    le_trans (le_mul_of_one_le_left (by linarith) h_pos_zero_two) left_kernel_of_one_minus_eps
  have hL := linear_form_bound_in_number_field d c V h_height_bound_16 hQ hx hsr hJ' h_measure_bound_6
  have morphism_evaluation_at_points := polynomial_power_inequality_witt_vector_valuation_filtration_3 d hK hT (by linarith) hsr hL
  have hy := convexity_inequality d hk obtain_hyp
  have k_subset_k' : d.K + 1 ≤ (d.K + 1) ^ d.K := Nat.le_self_pow hK.ne' _
  have hKN : d.K ≤ N := by omega
  have h_degree_le_n : d.T ≤ N := by omega
  have threshold_bound_4 : (d.K * d.K * (step_three 0 1 ((g + 1) ^ 3) + 1) * (d.K + 1) + 2 + d.K ^ 2) * 10 * d.K *
      d.T ≤ (N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N := by
    gcongr
  have coefficients_realizable_as_mvpolynomials := poly_factorial_inequality N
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
  simp only [elimination_data_witt_vector_valuation_filtration_3.parameter_constraints_germ_weight_and_complexity_bounds, data_bundle_witt_vector_valuation_filtration_3.build_chain_data]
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
    · refine le_trans (morphism_evaluation_at_points j i) (le_trans threshold_bound_4 (le_trans ?_ coefficients_realizable_as_mvpolynomials))
      exact Nat.le_mul_of_pos_left _ (by omega)
  · intro i hi1 norm_inv_two_i_complex_le_one
    have kernel_nonzero : (i : ℕ) + 1 ≠ d.first := by omega
    have hlast : d.size_at_pred (i + 1) = d.size (i + 1) i := by
      unfold data_bundle_witt_vector_valuation_filtration_3.size_at_pred
      rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      congr 1
    unfold data_bundle_witt_vector_valuation_filtration_3.shifted_n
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
    · unfold data_bundle_witt_vector_valuation_filtration_3.shifted_n
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      exact le_tsub_add

end bounded_height_framework_2.witt_vector_valuation_filtration
