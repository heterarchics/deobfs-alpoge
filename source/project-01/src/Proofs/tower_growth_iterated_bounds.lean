import Proofs.height_place_inequality_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht)

namespace tower_growth_bounds_2

theorem iterated_map_zero_monotone : Monotone (tower_growth_function_number_field_approximation_and_witt_vectors 0) := fun a b h => by
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  exact Nat.pow_le_pow_left (by omega) _

theorem iterated_map_zero_lower_bound (b : ℕ) : b ≤ tower_growth_function_number_field_approximation_and_witt_vectors 0 b := by
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  exact le_trans (by omega) (Nat.le_self_pow (by norm_num) (0 + b + 2))

theorem growth_function_iterates_monotone {i j : ℕ} (b : ℕ) (h : i ≤ j) : (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[i] b ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[j] b :=
  Monotone.monotone_iterate_of_le_map iterated_map_zero_monotone (iterated_map_zero_lower_bound b) h

theorem iterated_map_zero_cubic_bound (g : ℕ) : (g + 1) ^ 3 ≤ tower_growth_function_number_field_approximation_and_witt_vectors 0 g := by
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  calc (g + 1) ^ 3 ≤ (0 + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (0 + g + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem iterated_map_ten_fold_bound (g : ℕ) : step_three 0 1 ((g + 1) ^ 3) ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[10] g := by
  unfold step_three
  rw [show (9 : ℕ) ^ 1 = 9 by norm_num, Function.iterate_succ_apply]
  exact iterated_map_zero_monotone.iterate 9 (iterated_map_zero_cubic_bound g)

theorem iterated_map_zero_polynomial_bound (X : ℕ) : X * (X * (X * (X + 1) + 1) + 2) ≤ tower_growth_function_number_field_approximation_and_witt_vectors 0 X := by
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  calc X * (X * (X * (X + 1) + 1) + 2) ≤ (0 + X + 2) ^ 4 := by ring_nf; nlinarith [Nat.zero_le X]
    _ ≤ (0 + X + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem iterated_map_two_level_bound {k N g : ℕ} (hk : k ≤ g) (hN : N ≤ g) :
    k * (N * (step_three 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2) ≤ step_three 0 2 g := by
  set X := (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[10] g with hX
  have h_g_le_x : g ≤ X := growth_function_iterates_monotone (i := 0) g (Nat.zero_le 10)
  have h₁ : step_three 0 1 ((g + 1) ^ 3) ≤ X := iterated_map_ten_fold_bound g
  calc k * (N * (step_three 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2)
      ≤ X * (X * (X * (X + 1) + 1) + 2) := by gcongr <;> omega
    _ ≤ tower_growth_function_number_field_approximation_and_witt_vectors 0 X := iterated_map_zero_polynomial_bound X
    _ = (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[11] g := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ step_three 0 2 g := growth_function_iterates_monotone g (by norm_num)

theorem finite_place_integral_bound_finite_place_norm_bound {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (t : 𝓞 F) :
    w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t

theorem infinite_place_bound_on_ring_of_integers {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (t : 𝓞 F) : w (t : F) ≤ Real.exp (number_field_data.log_house t) := by
  unfold number_field_data.log_house
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← InfinitePlace.norm_embedding_eq]
  exact le_trans (norm_embedding_le_house _ _) (le_max_right _ _)

theorem ht_div_le {F : Type} [Field F] [NumberField F] (a b : F) : ht (a / b) ≤ ht a + ht b := by
  unfold diophantine_approximation_height_bounds.ht
  rw [← add_div, div_eq_mul_inv a b]
  gcongr
  exact le_trans (Height.logHeight₁_mul_le _ _) (by rw [Height.logHeight₁_inv])

theorem field_quantity_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ height_bound_constant_def F := by
  unfold height_bound_constant_def
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hR : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    unfold normalized_log_discriminant_algebraic_number_theory_minkowski
    exact div_nonneg (Real.log_nonneg hD) (by positivity)
  linarith [Real.log_nonneg hd]

theorem ht_nonneg_height_degree_bounds_3 {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a := by
  unfold diophantine_approximation_height_bounds.ht
  exact div_nonneg (Height.zero_le_logHeight₁ a) (Nat.cast_nonneg _)

end tower_growth_bounds_2

open tower_growth_bounds_2 in
theorem bounded_height_existence_holds : tower_growth_bounds_2 := by
  intro _ h_intro_9 h_extra_param_2 F _ _ k s r g 𝓛 c x V A J hk hs h_k_le_g hsr _ hV left_kernel_of_one_minus_eps h_j_bound_4
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  apply h_j_bound_4
  have build_W_prime_M_F_from_E : (k : ℝ) * (((s + r : ℕ) : ℝ) * ((step_three 0 1 ((g + 1) ^ 3) : ℕ) * ((s + r : ℕ) + 1) + 1)
      + 2) ≤ (step_three 0 2 g : ℕ) := by exact_mod_cast iterated_map_two_level_bound h_k_le_g hsr
  have norm_pos_2 : 0 < ((step_three 0 2 g : ℕ) : ℝ) := by
    have h₁ : 0 < tower_growth_function_number_field_approximation_and_witt_vectors 0 g := by unfold tower_growth_function_number_field_approximation_and_witt_vectors; positivity
    exact_mod_cast lt_of_lt_of_le h₁ (growth_function_iterates_monotone (i := 1) g (by norm_num : 1 ≤ 9 ^ 2))
  set G : ℝ := ((step_three 0 2 g : ℕ) : ℝ) with h_zero
  set G₁ : ℝ := ((step_three 0 1 ((g + 1) ^ 3) : ℕ) : ℝ) with g_one_def
  set N : ℝ := ((s + r : ℕ) : ℝ) with card_def_2
  have hG₁ : 0 ≤ G₁ := Nat.cast_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  clear_value G G₁ N
  have hfe := field_quantity_nonneg F
  have term_ckstkk : 1 ≤ conductor_sum c := by
    unfold conductor_sum
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_nonneg_height_degree_bounds_3 (c k)]
  rw [mul_add] at left_kernel_of_one_minus_eps
  have h_height_sum_le : G * conductor_sum c ≤ J := by nlinarith
  have g_times_const_le_j : G * height_bound_constant_def F ≤ J := by nlinarith
  have j_squared_eq_neg_one : 0 ≤ J := by nlinarith
  have hS : G * ∑ l, ht (x l) ≤ N * J := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (x l) ≤ ∑ _l : Fin s ⊕ Fin r, J := Finset.sum_le_sum fun l _ => (hcon l).le
      _ = N * J := by simp [card_def_2]
  let i₀ : Fin s := ⟨0, hs⟩
  have hVl : ∀ l, ht (V i₀ l) ≤ G₁ * (conductor_sum c + ∑ l, ht (x l)) := by
    intro l
    have h := h_extra_param_2 ((g + 1) ^ 3) F (𝓛.γ ⊕ (Fin s ⊕ Fin r)) (Sum.elim c x) (V i₀ l) (hV i₀ l)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [← g_one_def] at h
    calc ht (V i₀ l) ≤ _ := h
      _ = G₁ * (conductor_sum c + ∑ l, ht (x l)) := by unfold conductor_sum; ring
  have opaque_theorem_in_namespace_Y : ∀ l, G * ht (V i₀ l / x l) ≤ (G₁ * (N + 1) + 1) * J := by
    intro l
    have h₁ := ht_div_le (V i₀ l) (x l)
    have h₂ := hVl l
    have h₃ := (hcon l).le
    calc G * ht (V i₀ l / x l) ≤ G * (G₁ * (conductor_sum c + ∑ l, ht (x l)) + ht (x l)) := by
          gcongr; linarith
      _ = G₁ * (G * conductor_sum c + G * ∑ l, ht (x l)) + G * ht (x l) := by ring
      _ ≤ G₁ * (J + N * J) + J := by gcongr
      _ = (G₁ * (N + 1) + 1) * J := by ring
  have hsum : G * ∑ l, ht (V i₀ l / x l) ≤ N * ((G₁ * (N + 1) + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (V i₀ l / x l) ≤ ∑ _l : Fin s ⊕ Fin r, (G₁ * (N + 1) + 1) * J :=
          Finset.sum_le_sum fun l _ => opaque_theorem_in_namespace_Y l
      _ = N * ((G₁ * (N + 1) + 1) * J) := by simp [card_def_2]
  have hB : (k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * height_bound_constant_def F) ≤ J := by
    have h_extra_18 : G * (∑ l, ht (V i₀ l / x l) + 2 * height_bound_constant_def F) ≤
        (N * (G₁ * (N + 1) + 1) + 2) * J := by
      calc G * (∑ l, ht (V i₀ l / x l) + 2 * height_bound_constant_def F)
          = G * ∑ l, ht (V i₀ l / x l) + 2 * (G * height_bound_constant_def F) := by ring
        _ ≤ N * ((G₁ * (N + 1) + 1) * J) + 2 * J := by gcongr
        _ = (N * (G₁ * (N + 1) + 1) + 2) * J := by ring
    have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    refine le_of_mul_le_mul_left ?_ norm_pos_2
    calc G * ((k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * height_bound_constant_def F))
        = k * (G * (∑ l, ht (V i₀ l / x l) + 2 * height_bound_constant_def F)) := by ring
      _ ≤ k * ((N * (G₁ * (N + 1) + 1) + 2) * J) := by gcongr
      _ = (k * (N * (G₁ * (N + 1) + 1) + 2)) * J := by ring
      _ ≤ G * J := by gcongr
  have hb_cast_k : ∑ l, ht (V i₀ l / x l) + 2 * height_bound_constant_def F ≤ J / k := by
    rw [le_div_iff₀ (by exact_mod_cast hk), mul_comm]
    exact hB
  obtain ⟨m, y, hm0, -, hy⟩ := h_intro_9 F (Fin s ⊕ Fin r) Finset.univ fun l => V i₀ l / x l
  have hypothesis_name : ∀ l, Matrix.vecMul (Pi.single i₀ (m : F)) V l / x l = (y l : F) := by
    intro l
    rw [Matrix.single_vecMul, (hy l (Finset.mem_univ _)).1]
    simp [Matrix.row, mul_div_assoc]
  refine ⟨Pi.single i₀ (m : F), ?_, ?_, ?_⟩
  · intro h
    apply hm0
    have h' := congr_fun h i₀
    simpa using h'
  · intro w
    refine ⟨0, by simp, fun l => ?_⟩
    rw [hypothesis_name, zero_mul, sub_zero]
    exact finite_place_integral_bound_finite_place_norm_bound w _
  · intro w l
    rw [hypothesis_name]
    exact le_trans (infinite_place_bound_on_ring_of_integers w _)
      (Real.exp_le_exp.mpr (le_trans (hy l (Finset.mem_univ _)).2 hb_cast_k))

end bounded_height_framework_2.witt_vector_valuation_filtration
