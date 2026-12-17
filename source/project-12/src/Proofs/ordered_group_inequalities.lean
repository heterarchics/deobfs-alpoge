import Proofs.valuation_derivation_props

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

section
theorem mul_lt_mul_right_valuation_derivation_core {a b c : Γ} (h : a < b) (hc : c ≠ 0) : a * c < b * c := by
  by_contra h'
  push_neg at h'
  have h2 := mul_le_mul' h' (le_refl c⁻¹)
  rw [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2
  exact absurd h (not_lt.2 h2)

theorem mul_lt_mul_left_2 {a b c : Γ} (h : a < b) (hc : c ≠ 0) : c * a < c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_lt_mul_right_valuation_derivation_core h hc

theorem mul_lt_cancel_right_valuation_derivation_core {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra h'
  push_neg at h'
  exact absurd h (not_lt.2 (mul_le_mul' h' le_rfl))

theorem mul_lt_cancel_left {a b c : Γ} (h : c * a < c * b) : a < b :=
  mul_lt_cancel_right_valuation_derivation_core (by rwa [mul_comm c a, mul_comm c b] at h)

theorem mul_le_cancel_left {a b c : Γ} (h : c * a ≤ c * b) (hc : c ≠ 0) : a ≤ b := by
  rw [mul_comm c a, mul_comm c b] at h
  have h2 := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2

theorem division_power_inequality {N y X : Γ} (hN : N ≠ 0) (n : ℕ) (h : N * (y / N ^ (n + 1)) < X) : y < X * N ^ n := by
  have e : N * (y / N ^ (n + 1)) = y / N ^ n := by
    first
    | (rw [pow_succ, mul_comm (N ^ n) N, mul_div_assoc', mul_div_mul_left y (N ^ n) hN])
    | field_simp
  rw [e] at h
  exact (div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero n hN))).1 h

theorem fraction_power_identity (M E N : Γ) : (M / N * (E / N ^ 2)) ^ 2 = (M * E) ^ 2 / N ^ 6 := by
  first
  | (rw [div_mul_div_comm, div_pow, ← pow_succ', ← pow_mul])
  | field_simp
theorem div_pow_two_mul_div_pow_two (P E N : Γ) : P / N ^ 2 * (E / N ^ 2) = P * E / N ^ 4 := by
  first
  | (rw [div_mul_div_comm, ← pow_add])
  | field_simp
theorem div_pow_three_sq (m N : Γ) : (m / N ^ 3) ^ 2 = m ^ 2 / N ^ 6 := by
  first
  | (rw [div_pow, ← pow_mul])
  | field_simp
theorem mul_pow_simplify_6 (X N : Γ) : N * N * (X * N ^ 4) = X * N ^ 6 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem pow_seven_mul_pow_six (X N : Γ) : N ^ 7 * (X * N ^ 6) = X * N ^ 13 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem rearrange_pow_eight (M E : Γ) : E * (M ^ 8 * M * E) = M ^ 7 * (M * E) ^ 2 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem mul_pow_eight_nine (P Q N : Γ) : P * (N ^ 8 * N * Q) = P * Q * N ^ 9 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem split_pow_thirteen (X N : Γ) : X * N ^ 13 = X * N ^ 4 * N ^ 9 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem wronskian_antisymmetric (a : Fin 4 → F) (i j : Fin 4) : pairwise_wronskian D a j i = -pairwise_wronskian D a i j := by
  simp only [pairwise_wronskian]; ring

theorem wronskian_diagonal_zero (a : Fin 4 → F) (i : Fin 4) : pairwise_wronskian D a i i = 0 := by
  simp only [pairwise_wronskian]; ring

theorem wronskian_pluecker_relation (a : Fin 4 → F) (i j k : Fin 4) :
    a k * pairwise_wronskian D a i j = a j * pairwise_wronskian D a i k - a i * pairwise_wronskian D a j k := by
  simp only [pairwise_wronskian]; ring

theorem derivative_pow_eight (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  first
  | (rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]; norm_num <;> ring)
  | (rw [Derivation.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]; ring)
  | (simp [Derivation.leibniz_pow]; ring)

theorem wronskian_identity_char_zero [CharZero F] (b : Fin 4 → F) (e : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 2 ^ 7 * pairwise_wronskian D b 2 3 = b 0 ^ 7 * pairwise_wronskian D b 0 3 - b 1 ^ 7 * pairwise_wronskian D b 1 3 := by
  have hQ : 8 * b 0 ^ 7 * D (b 0) + 8 * b 3 ^ 7 * D (b 3) = 8 * b 1 ^ 7 * D (b 1) + 8 * b 2 ^ 7 * D (b 2) := by
    have h := congrArg D e
    rw [map_add, map_add, derivative_pow_eight D, derivative_pow_eight D, derivative_pow_eight D, derivative_pow_eight D] at h
    exact h
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ z_sub_x_ne_zero
  simp only [pairwise_wronskian]
  linear_combination (-8 * D (b 3)) * e + b 3 * hQ

theorem wronskian_cofactor_0 (a c : Fin 4 → F) :
    three_by_three_determinant_minor D a c 0 = Matrix.det !![a 1, D (a 1), c 1; a 2, D (a 2), c 2; a 3, D (a 3), c 3] := by
  unfold three_by_three_determinant_minor; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem wronskian_cofactor_2 (a c : Fin 4 → F) :
    three_by_three_determinant_minor D a c 2 = Matrix.det !![a 0, D (a 0), c 0; a 1, D (a 1), c 1; a 3, D (a 3), c 3] := by
  unfold three_by_three_determinant_minor; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem wronskian_cofactor_3 (a c : Fin 4 → F) :
    three_by_three_determinant_minor D a c 3 = Matrix.det !![a 0, D (a 0), c 0; a 1, D (a 1), c 1; a 2, D (a 2), c 2] := by
  unfold three_by_three_determinant_minor; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem wronskian_cyclic_shift (x y : Fin 4 → F) :
    three_by_three_determinant_minor D ![x 2, x 3, x 0, x 1] ![y 2, y 3, y 0, y 1] 0 = three_by_three_determinant_minor D x y 2 := by
  rw [wronskian_cofactor_0, wronskian_cofactor_2]; simp [Matrix.det_fin_three] <;> ring
theorem determinant_reverse_order_index0 (x y : Fin 4 → F) :
    three_by_three_determinant_minor D ![x 3, x 2, x 1, x 0] ![y 3, y 2, y 1, y 0] 0 = -three_by_three_determinant_minor D x y 3 := by
  rw [wronskian_cofactor_0, wronskian_cofactor_3]; simp [Matrix.det_fin_three] <;> ring
theorem determinant_swap_pairs_index2 (x y : Fin 4 → F) :
    three_by_three_determinant_minor D ![x 1, x 0, x 3, x 2] ![y 1, y 0, y 3, y 2] 2 = -three_by_three_determinant_minor D x y 3 := by
  rw [wronskian_cofactor_2, wronskian_cofactor_3]; simp [Matrix.det_fin_three] <;> ring

theorem compose_map_array_distributes (δ : F → F) (b : Fin 4 → F) (i j k l : Fin 4) :
    δ ∘ ![b i, b j, b k, b l] = ![(δ ∘ b) i, (δ ∘ b) j, (δ ∘ b) k, (δ ∘ b) l] := by
  funext x; fin_cases x <;> rfl

theorem det_cyclic_shift_2_0 (δ : F → F) (b : Fin 4 → F) : valuation_family_main_theorem.scaled_cross_difference D δ (valuation_family_main_theorem.four_permutations 2 b) 0 = valuation_family_main_theorem.scaled_cross_difference D δ b 2 := by
  show 4 * three_by_three_determinant_minor D ![b 2, b 3, b 0, b 1] (δ ∘ ![b 2, b 3, b 0, b 1]) 0 = 4 * three_by_three_determinant_minor D b (δ ∘ b) 2
  rw [compose_map_array_distributes δ b 2 3 0 1, wronskian_cyclic_shift]
theorem det_cyclic_shift_3_0_sign (δ : F → F) (b : Fin 4 → F) : valuation_family_main_theorem.scaled_cross_difference D δ (valuation_family_main_theorem.four_permutations 3 b) 0 = -valuation_family_main_theorem.scaled_cross_difference D δ b 3 := by
  show 4 * three_by_three_determinant_minor D ![b 3, b 2, b 1, b 0] (δ ∘ ![b 3, b 2, b 1, b 0]) 0 = -(4 * three_by_three_determinant_minor D b (δ ∘ b) 3)
  rw [compose_map_array_distributes δ b 3 2 1 0, determinant_reverse_order_index0]; ring
theorem det_cyclic_shift_1_2_sign (δ : F → F) (b : Fin 4 → F) : valuation_family_main_theorem.scaled_cross_difference D δ (valuation_family_main_theorem.four_permutations 1 b) 2 = -valuation_family_main_theorem.scaled_cross_difference D δ b 3 := by
  show 4 * three_by_three_determinant_minor D ![b 1, b 0, b 3, b 2] (δ ∘ ![b 1, b 0, b 3, b 2]) 2 = -(4 * three_by_three_determinant_minor D b (δ ∘ b) 3)
  rw [compose_map_array_distributes δ b 1 0 3 2, determinant_swap_pairs_index2]; ring

theorem norm_invariant_under_permutation_valuation_derivation_core (w : Valuation F Γ) (x c : Fin 4 → F) (h1 : ∀ i, ∃ j, c i = x j)
    (h2 : ∀ j, ∃ i, c i = x j) : norm_sup w c = norm_sup w x := by
  apply le_antisymm
  · show (Finset.univ.sup fun i => w (c i)) ≤ _
    apply Finset.sup_le; intro i _; obtain ⟨j, hj⟩ := h1 i; rw [hj]; exact each_entry_le_max_valuation w x j
  · show (Finset.univ.sup fun i => w (x i)) ≤ _
    apply Finset.sup_le; intro j _; obtain ⟨i, hi⟩ := h2 j; rw [← hi]; exact each_entry_le_max_valuation w c i
end

end bounded_height_framework.valuation_derivation_core

namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem det_bound_under_valuation [CharZero F] (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (s : valuation_family_main_theorem.sub_equiv_inductive D b)
    {X : Γ} (hem : valuation_family_main_theorem.term_qmmesj w b < 1) (h1 : (valuation_family_main_theorem.term_qmmesj w b * pair_sup D w b) ^ 2 ≤ X)
    (h2 : valuation_family_main_theorem.def_valuation_family_main_theorem_6 D w b * pair_sup D w b ≤ X) (h3 : valuation_family_main_theorem.sup_of_transformed_values D w δ b < X) :
    valuation_family_main_theorem.extended_model D w δ b 2 ^ 2 < X ∧ valuation_family_main_theorem.def_valuation_family_main_theorem_6 D w b * pair_sup D w b < X := by
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (s.ne i)
  obtain ⟨N, hNe⟩ : ∃ N, norm_sup w b = N := ⟨_, rfl⟩
  obtain ⟨E, sorted_enumeration_tail⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) = E := ⟨_, rfl⟩
  obtain ⟨M, norm_sum_eq_m⟩ : ∃ M, max (w (b 0)) (w (b 1)) = M := ⟨_, rfl⟩
  have hle : ∀ i, w (b i) ≤ N := fun i => by rw [← hNe]; exact each_entry_le_max_valuation w b i
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hb 0)) (hle 0))
  have h_intro_14 : ∀ n : ℕ, 0 < N ^ n := fun n => zero_lt_iff.2 (pow_ne_zero n hN)
  have h_one_le_prod : ∀ i j, w (pairwise_wronskian D b i j) ≤ E := fun i j => by
    rw [← sorted_enumeration_tail]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) (Finset.mem_univ (i, j))
  have perm_valuation_pair : w (pairwise_wronskian D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (s.coprime_quadruple_derivative_nonzero 0 1 (by decide))
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 perm_valuation_pair) (h_one_le_prod 0 1))
  have hX : X ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' h3)
  have corollary_Q : w (b 0) ≤ M := by rw [← norm_sum_eq_m]; exact le_max_left _ _
  have hb1 : w (b 1) ≤ M := by rw [← norm_sum_eq_m]; exact le_max_right _ _
  have hMN : M < N := by
    have h := hem
    unfold valuation_family_main_theorem.term_qmmesj at h
    rw [hNe, norm_sum_eq_m] at h
    exact (div_lt_one₀ (zero_lt_iff.2 hN)).1 h
  have four_a_sq_bound : X * N ^ 4 ≠ 0 := mul_ne_zero hX (pow_ne_zero 4 hN)
  have h_entropy_subadd : X * N ^ 6 ≠ 0 := mul_ne_zero hX (pow_ne_zero 6 hN)
  have h_coeff_eq_9 : (M * E) ^ 2 ≤ X * N ^ 6 := by
    have h := h1
    unfold valuation_family_main_theorem.term_qmmesj pair_sup at h
    rw [hNe, norm_sum_eq_m, sorted_enumeration_tail, fraction_power_identity] at h
    exact (div_le_iff₀ (h_intro_14 6)).1 h
  have h2' : w (pairwise_wronskian D b 0 1) * E ≤ X * N ^ 4 := by
    have h := h2
    unfold valuation_family_main_theorem.def_valuation_family_main_theorem_6 pair_sup at h
    rw [hNe, sorted_enumeration_tail, div_pow_two_mul_div_pow_two] at h
    exact (div_le_iff₀ (h_intro_14 4)).1 h
  have hbe : w (b 0 ^ 8 - b 1 ^ 8) ≤ M ^ 8 := by
    apply Valuation.map_sub_le <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le' corollary_Q 8
    · exact pow_le_pow_left₀ zero_le' hb1 8
  have h_b_e_scaling : w (b 1 ^ 8 - b 0 ^ 8) ≤ M ^ 8 := by
    apply Valuation.map_sub_le <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le' hb1 8
    · exact pow_le_pow_left₀ zero_le' corollary_Q 8
  have pow_inequality : M ^ 8 < N ^ 8 := pow_lt_pow_left₀ hMN zero_le' (by norm_num)
  have poly_bound : M ^ 7 < N ^ 7 := pow_lt_pow_left₀ hMN zero_le' (by norm_num)
  have h23 : w (b 2) = N ∧ w (b 3) = N := by
    have hmax : max (w (b 2)) (w (b 3)) = N := by
      apply le_antisymm (max_le (hle 2) (hle 3))
      obtain ⟨i, hi⟩ := max_valuation_attained_valuation_derivation_core_3 w b
      rw [hNe] at hi
      fin_cases i
      · exact absurd ((le_of_eq hi.symm).trans corollary_Q) (not_le.2 hMN)
      · exact absurd ((le_of_eq hi.symm).trans hb1) (not_le.2 hMN)
      · exact (le_of_eq hi.symm).trans (le_max_left _ _)
      · exact (le_of_eq hi.symm).trans (le_max_right _ _)
    apply equal_valuations_from_eighth_power_diff w hN hmax
    have e2 : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -s.eq
    rw [e2]; exact lt_of_le_of_lt hbe pow_inequality
  obtain ⟨exists_lift_with_decomposition, h_decomp_5⟩ := h23
  have swap_flag : ∀ i j, w (pairwise_wronskian D b j i) = w (pairwise_wronskian D b i j) := fun i j => by
    rw [wronskian_antisymmetric D, Valuation.map_neg]
  have weight_bound_5 : N * w (pairwise_wronskian D b 0 1) ≤ M * E := by
    have h := congrArg w (wronskian_pluecker_relation D b 0 1 3)
    rw [map_mul, h_decomp_5] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul]
    · exact mul_le_mul' hb1 (h_one_le_prod 0 3)
    · exact mul_le_mul' corollary_Q (h_one_le_prod 1 3)
  have h_bound_39 : N ^ 7 * w (pairwise_wronskian D b 2 3) ≤ M ^ 7 * E := by
    have h := congrArg w (wronskian_identity_char_zero D b s.eq)
    rw [map_mul, map_pow, exists_lift_with_decomposition] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul, map_pow]
    · exact mul_le_mul' (pow_le_pow_left₀ zero_le' corollary_Q 7) (h_one_le_prod 0 3)
    · exact mul_le_mul' (pow_le_pow_left₀ zero_le' hb1 7) (h_one_le_prod 1 3)
  have h_weight_bound_5 : N * w (pairwise_wronskian D b 0 3) ≤ max (N * w (pairwise_wronskian D b 0 2)) (M * w (pairwise_wronskian D b 2 3)) := by
    have h := congrArg w (wronskian_pluecker_relation D b 0 3 2)
    rw [map_mul, exists_lift_with_decomposition] at h
    rw [h]
    refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' h_decomp_5.le le_rfl
    · exact mul_le_mul' corollary_Q (swap_flag 2 3).le
  have finite_witness_polynomial_ideals : N * w (pairwise_wronskian D b 1 2) ≤ max (N * w (pairwise_wronskian D b 1 3)) (M * w (pairwise_wronskian D b 2 3)) := by
    have h := congrArg w (wronskian_pluecker_relation D b 1 2 3)
    rw [map_mul, h_decomp_5] at h
    rw [h]
    refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' exists_lift_with_decomposition.le le_rfl
    · exact mul_le_mul' hb1 le_rfl
  have binary_field_element_circuit_complexity_encoding_2 : w (pairwise_wronskian D b 0 1) < E :=
    mul_lt_cancel_left (lt_of_le_of_lt weight_bound_5 (mul_lt_mul_right_valuation_derivation_core hMN hE))
  have h_w_lt_e_2 : w (pairwise_wronskian D b 2 3) < E :=
    mul_lt_cancel_left (lt_of_le_of_lt h_bound_39 (mul_lt_mul_right_valuation_derivation_core poly_bound hE))
  have weight_subadditive_2 : w (pairwise_wronskian D b 0 3) ≤ max (w (pairwise_wronskian D b 0 2)) (w (pairwise_wronskian D b 2 3)) :=
    mul_le_cancel_left (h_weight_bound_5.trans (max_le (mul_le_mul' le_rfl (le_max_left _ _))
      (mul_le_mul' hMN.le (le_max_right _ _)))) hN
  have weight_triangle_ineq : w (pairwise_wronskian D b 1 2) ≤ max (w (pairwise_wronskian D b 1 3)) (w (pairwise_wronskian D b 2 3)) :=
    mul_le_cancel_left (finite_witness_polynomial_ideals.trans (max_le (mul_le_mul' le_rfl (le_max_left _ _))
      (mul_le_mul' hMN.le (le_max_right _ _)))) hN
  have norm_sq_eq_x : ∀ k, valuation_family_main_theorem.Le_one_valuation_le_one D w δ (valuation_family_main_theorem.four_permutations k b) < X := fun k =>
    lt_of_le_of_lt (Finset.le_sup (f := fun k => valuation_family_main_theorem.Le_one_valuation_le_one D w δ (valuation_family_main_theorem.four_permutations k b)) (Finset.mem_univ k)) h3
  have exponential_inverse_for_level_two : w (valuation_family_main_theorem.scaled_cross_difference D δ b 2) ^ 2 < X * N ^ 6 := by
    have h := norm_sq_eq_x 2
    have hA : norm_sup w (valuation_family_main_theorem.four_permutations 2 b) = N := by rw [← hNe]; exact max_valuation_invariant_under_perm w b
    have h0 : w (valuation_family_main_theorem.four_permutations 2 b 0) = norm_sup w (valuation_family_main_theorem.four_permutations 2 b) := by rw [hA]; exact exists_lift_with_decomposition
    unfold valuation_family_main_theorem.Le_one_valuation_le_one at h
    rw [if_pos h0, hA] at h
    have e : valuation_family_main_theorem.def_valuation_family_main_theorem_4 D δ (valuation_family_main_theorem.four_permutations 2 b) = (valuation_family_main_theorem.scaled_cross_difference D δ (valuation_family_main_theorem.four_permutations 2 b) 0 ^ 2 +
        b 3 * b 0 * pairwise_wronskian D b 3 1 * pairwise_wronskian D b 0 1) / b 2 ^ 7 := rfl
    rw [e, map_div₀, map_pow, exists_lift_with_decomposition] at h
    have h' := division_power_inequality hN 6 h
    have hT : w (b 3 * b 0 * pairwise_wronskian D b 3 1 * pairwise_wronskian D b 0 1) < X * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, h_decomp_5, swap_flag 1 3]
      calc N * w (b 0) * w (pairwise_wronskian D b 1 3) * w (pairwise_wronskian D b 0 1)
          ≤ N * M * (w (pairwise_wronskian D b 0 1) * E) := by
            rw [mul_assoc (N * w (b 0))]
            exact mul_le_mul' (mul_le_mul' le_rfl corollary_Q) (by rw [mul_comm]; exact mul_le_mul' le_rfl (h_one_le_prod 1 3))
        _ ≤ N * M * (X * N ^ 4) := mul_le_mul' le_rfl h2'
        _ < N * N * (X * N ^ 4) := mul_lt_mul_right_valuation_derivation_core (mul_lt_mul_left_2 hMN hN) four_a_sq_bound
        _ = X * N ^ 6 := mul_pow_simplify_6 X N
    rw [← det_cyclic_shift_2_0 D δ b, ← map_pow]
    have e2 : valuation_family_main_theorem.scaled_cross_difference D δ (valuation_family_main_theorem.four_permutations 2 b) 0 ^ 2 = (valuation_family_main_theorem.scaled_cross_difference D δ (valuation_family_main_theorem.four_permutations 2 b) 0 ^ 2 +
        b 3 * b 0 * pairwise_wronskian D b 3 1 * pairwise_wronskian D b 0 1) - b 3 * b 0 * pairwise_wronskian D b 3 1 * pairwise_wronskian D b 0 1 := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h' hT)
  have m_ge_three : w (valuation_family_main_theorem.scaled_cross_difference D δ b 3) ^ 2 < X * N ^ 6 := by
    have h := norm_sq_eq_x 3
    have hA : norm_sup w (valuation_family_main_theorem.four_permutations 3 b) = N := by
      rw [← hNe]
      refine norm_invariant_under_permutation_valuation_derivation_core w b _ (fun i => ?_) (fun j => ?_)
      · fin_cases i
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
      · fin_cases j
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
    have h0 : w (valuation_family_main_theorem.four_permutations 3 b 0) = norm_sup w (valuation_family_main_theorem.four_permutations 3 b) := by rw [hA]; exact h_decomp_5
    unfold valuation_family_main_theorem.Le_one_valuation_le_one at h
    rw [if_pos h0, hA] at h
    have e : valuation_family_main_theorem.def_valuation_family_main_theorem_4 D δ (valuation_family_main_theorem.four_permutations 3 b) = (valuation_family_main_theorem.scaled_cross_difference D δ (valuation_family_main_theorem.four_permutations 3 b) 0 ^ 2 +
        b 2 * b 1 * pairwise_wronskian D b 2 0 * pairwise_wronskian D b 1 0) / b 3 ^ 7 := rfl
    rw [e, map_div₀, map_pow, h_decomp_5] at h
    have h' := division_power_inequality hN 6 h
    have hT : w (b 2 * b 1 * pairwise_wronskian D b 2 0 * pairwise_wronskian D b 1 0) < X * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, exists_lift_with_decomposition, swap_flag 0 2, swap_flag 0 1]
      calc N * w (b 1) * w (pairwise_wronskian D b 0 2) * w (pairwise_wronskian D b 0 1)
          ≤ N * M * (w (pairwise_wronskian D b 0 1) * E) := by
            rw [mul_assoc (N * w (b 1))]
            exact mul_le_mul' (mul_le_mul' le_rfl hb1) (by rw [mul_comm]; exact mul_le_mul' le_rfl (h_one_le_prod 0 2))
        _ ≤ N * M * (X * N ^ 4) := mul_le_mul' le_rfl h2'
        _ < N * N * (X * N ^ 4) := mul_lt_mul_right_valuation_derivation_core (mul_lt_mul_left_2 hMN hN) four_a_sq_bound
        _ = X * N ^ 6 := mul_pow_simplify_6 X N
    have ratio_bilinear_derivation_difference : valuation_family_main_theorem.scaled_cross_difference D δ b 3 = -valuation_family_main_theorem.scaled_cross_difference D δ (valuation_family_main_theorem.four_permutations 3 b) 0 := by rw [det_cyclic_shift_3_0_sign D δ b]; ring
    rw [ratio_bilinear_derivation_difference, Valuation.map_neg, ← map_pow]
    have e2 : valuation_family_main_theorem.scaled_cross_difference D δ (valuation_family_main_theorem.four_permutations 3 b) 0 ^ 2 = (valuation_family_main_theorem.scaled_cross_difference D δ (valuation_family_main_theorem.four_permutations 3 b) 0 ^ 2 +
        b 2 * b 1 * pairwise_wronskian D b 2 0 * pairwise_wronskian D b 1 0) - b 2 * b 1 * pairwise_wronskian D b 2 0 * pairwise_wronskian D b 1 0 := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h' hT)
  have h13 : w (pairwise_wronskian D b 1 3) * w (pairwise_wronskian D b 0 1) < X * N ^ 4 := by
    have h := norm_sq_eq_x 0
    have hA : norm_sup w (valuation_family_main_theorem.four_permutations 0 b) = N := hNe
    have quadratic_form_real_part_nonnegativity : ¬ w (valuation_family_main_theorem.four_permutations 0 b 0) = norm_sup w (valuation_family_main_theorem.four_permutations 0 b) := by
      rw [hA]; exact ne_of_lt (lt_of_le_of_lt corollary_Q hMN)
    have norm_inv_two_complex_le_one : w (valuation_family_main_theorem.four_permutations 0 b 2) = norm_sup w (valuation_family_main_theorem.four_permutations 0 b) := by rw [hA]; exact exists_lift_with_decomposition
    unfold valuation_family_main_theorem.Le_one_valuation_le_one at h
    rw [if_neg quadratic_form_real_part_nonnegativity, if_pos norm_inv_two_complex_le_one, hA] at h
    have e : valuation_family_main_theorem.def_valuation_family_main_theorem_5 D δ (valuation_family_main_theorem.four_permutations 0 b) = (b 0 ^ 7 * valuation_family_main_theorem.scaled_cross_difference D δ b 2 ^ 2 + pairwise_wronskian D b 1 3 *
        (b 2 ^ 8 * b 3 * pairwise_wronskian D b 0 1 + (b 0 ^ 8 - b 1 ^ 8) * b 0 * pairwise_wronskian D b 1 3)) / b 2 ^ 14 := rfl
    rw [e, map_div₀, map_pow, exists_lift_with_decomposition] at h
    have h' := division_power_inequality hN 13 h
    have hA1 : w (b 0 ^ 7 * valuation_family_main_theorem.scaled_cross_difference D δ b 2 ^ 2) < X * N ^ 13 := by
      rw [map_mul, map_pow, map_pow]
      calc w (b 0) ^ 7 * w (valuation_family_main_theorem.scaled_cross_difference D δ b 2) ^ 2 ≤ N ^ 7 * w (valuation_family_main_theorem.scaled_cross_difference D δ b 2) ^ 2 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le' (hle 0) 7) le_rfl
        _ < N ^ 7 * (X * N ^ 6) := mul_lt_mul_left_2 exponential_inverse_for_level_two (pow_ne_zero 7 hN)
        _ = X * N ^ 13 := pow_seven_mul_pow_six X N
    have hA2 : w (pairwise_wronskian D b 1 3 * ((b 0 ^ 8 - b 1 ^ 8) * b 0 * pairwise_wronskian D b 1 3)) < X * N ^ 13 := by
      rw [map_mul, map_mul, map_mul]
      calc w (pairwise_wronskian D b 1 3) * (w (b 0 ^ 8 - b 1 ^ 8) * w (b 0) * w (pairwise_wronskian D b 1 3))
          ≤ E * (M ^ 8 * M * E) := mul_le_mul' (h_one_le_prod 1 3) (mul_le_mul' (mul_le_mul' hbe corollary_Q) (h_one_le_prod 1 3))
        _ = M ^ 7 * (M * E) ^ 2 := rearrange_pow_eight M E
        _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul' le_rfl h_coeff_eq_9
        _ < N ^ 7 * (X * N ^ 6) := mul_lt_mul_right_valuation_derivation_core poly_bound h_entropy_subadd
        _ = X * N ^ 13 := pow_seven_mul_pow_six X N
    have ratio_bilinear_derivation_difference : pairwise_wronskian D b 1 3 * (b 2 ^ 8 * b 3 * pairwise_wronskian D b 0 1) = (b 0 ^ 7 * valuation_family_main_theorem.scaled_cross_difference D δ b 2 ^ 2 + pairwise_wronskian D b 1 3 *
        (b 2 ^ 8 * b 3 * pairwise_wronskian D b 0 1 + (b 0 ^ 8 - b 1 ^ 8) * b 0 * pairwise_wronskian D b 1 3)) -
        b 0 ^ 7 * valuation_family_main_theorem.scaled_cross_difference D δ b 2 ^ 2 - pairwise_wronskian D b 1 3 * ((b 0 ^ 8 - b 1 ^ 8) * b 0 * pairwise_wronskian D b 1 3) := by ring
    have log_bound : w (pairwise_wronskian D b 1 3 * (b 2 ^ 8 * b 3 * pairwise_wronskian D b 0 1)) < X * N ^ 13 := by
      rw [ratio_bilinear_derivation_difference]
      exact lt_of_le_of_lt ((Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl))
        (max_lt (max_lt h' hA1) hA2)
    rw [map_mul, map_mul, map_mul, map_pow, exists_lift_with_decomposition, h_decomp_5, mul_pow_eight_nine, split_pow_thirteen] at log_bound
    exact mul_lt_cancel_right_valuation_derivation_core log_bound
  have h_height_bound_7 : w (pairwise_wronskian D b 0 2) * w (pairwise_wronskian D b 0 1) < X * N ^ 4 := by
    have h := norm_sq_eq_x 1
    have hA : norm_sup w (valuation_family_main_theorem.four_permutations 1 b) = N := by
      rw [← hNe]
      refine norm_invariant_under_permutation_valuation_derivation_core w b _ (fun i => ?_) (fun j => ?_)
      · fin_cases i
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
      · fin_cases j
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    have quadratic_form_real_part_nonnegativity : ¬ w (valuation_family_main_theorem.four_permutations 1 b 0) = norm_sup w (valuation_family_main_theorem.four_permutations 1 b) := by
      rw [hA]; exact ne_of_lt (lt_of_le_of_lt hb1 hMN)
    have norm_inv_two_complex_le_one : w (valuation_family_main_theorem.four_permutations 1 b 2) = norm_sup w (valuation_family_main_theorem.four_permutations 1 b) := by rw [hA]; exact h_decomp_5
    unfold valuation_family_main_theorem.Le_one_valuation_le_one at h
    rw [if_neg quadratic_form_real_part_nonnegativity, if_pos norm_inv_two_complex_le_one, hA] at h
    have e : valuation_family_main_theorem.def_valuation_family_main_theorem_5 D δ (valuation_family_main_theorem.four_permutations 1 b) = (b 1 ^ 7 * valuation_family_main_theorem.scaled_cross_difference D δ (valuation_family_main_theorem.four_permutations 1 b) 2 ^ 2 + pairwise_wronskian D b 0 2 *
        (b 3 ^ 8 * b 2 * pairwise_wronskian D b 1 0 + (b 1 ^ 8 - b 0 ^ 8) * b 1 * pairwise_wronskian D b 0 2)) / b 3 ^ 14 := rfl
    rw [e, det_cyclic_shift_1_2_sign D δ b, map_div₀, map_pow, h_decomp_5] at h
    have h' := division_power_inequality hN 13 h
    have hA1 : w (b 1 ^ 7 * (-valuation_family_main_theorem.scaled_cross_difference D δ b 3) ^ 2) < X * N ^ 13 := by
      rw [map_mul, map_pow, map_pow, Valuation.map_neg]
      calc w (b 1) ^ 7 * w (valuation_family_main_theorem.scaled_cross_difference D δ b 3) ^ 2 ≤ N ^ 7 * w (valuation_family_main_theorem.scaled_cross_difference D δ b 3) ^ 2 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le' (hle 1) 7) le_rfl
        _ < N ^ 7 * (X * N ^ 6) := mul_lt_mul_left_2 m_ge_three (pow_ne_zero 7 hN)
        _ = X * N ^ 13 := pow_seven_mul_pow_six X N
    have hA2 : w (pairwise_wronskian D b 0 2 * ((b 1 ^ 8 - b 0 ^ 8) * b 1 * pairwise_wronskian D b 0 2)) < X * N ^ 13 := by
      rw [map_mul, map_mul, map_mul]
      calc w (pairwise_wronskian D b 0 2) * (w (b 1 ^ 8 - b 0 ^ 8) * w (b 1) * w (pairwise_wronskian D b 0 2))
          ≤ E * (M ^ 8 * M * E) := mul_le_mul' (h_one_le_prod 0 2) (mul_le_mul' (mul_le_mul' h_b_e_scaling hb1) (h_one_le_prod 0 2))
        _ = M ^ 7 * (M * E) ^ 2 := rearrange_pow_eight M E
        _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul' le_rfl h_coeff_eq_9
        _ < N ^ 7 * (X * N ^ 6) := mul_lt_mul_right_valuation_derivation_core poly_bound h_entropy_subadd
        _ = X * N ^ 13 := pow_seven_mul_pow_six X N
    have ratio_bilinear_derivation_difference : pairwise_wronskian D b 0 2 * (b 3 ^ 8 * b 2 * pairwise_wronskian D b 1 0) = (b 1 ^ 7 * (-valuation_family_main_theorem.scaled_cross_difference D δ b 3) ^ 2 + pairwise_wronskian D b 0 2 *
        (b 3 ^ 8 * b 2 * pairwise_wronskian D b 1 0 + (b 1 ^ 8 - b 0 ^ 8) * b 1 * pairwise_wronskian D b 0 2)) -
        b 1 ^ 7 * (-valuation_family_main_theorem.scaled_cross_difference D δ b 3) ^ 2 - pairwise_wronskian D b 0 2 * ((b 1 ^ 8 - b 0 ^ 8) * b 1 * pairwise_wronskian D b 0 2) := by ring
    have log_bound : w (pairwise_wronskian D b 0 2 * (b 3 ^ 8 * b 2 * pairwise_wronskian D b 1 0)) < X * N ^ 13 := by
      rw [ratio_bilinear_derivation_difference]
      exact lt_of_le_of_lt ((Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl))
        (max_lt (max_lt h' hA1) hA2)
    rw [map_mul, map_mul, map_mul, map_pow, h_decomp_5, exists_lift_with_decomposition, swap_flag 0 1, mul_pow_eight_nine, split_pow_thirteen] at log_bound
    exact mul_lt_cancel_right_valuation_derivation_core log_bound
  have cubic_residual_term : w (pairwise_wronskian D b 0 1) * w (pairwise_wronskian D b 0 1) < X * N ^ 4 := lt_of_lt_of_le (mul_lt_mul_left_2 binary_field_element_circuit_complexity_encoding_2 perm_valuation_pair) h2'
  have uniform_lifting_and_separation : w (pairwise_wronskian D b 0 1) * w (pairwise_wronskian D b 2 3) < X * N ^ 4 := lt_of_lt_of_le (mul_lt_mul_left_2 h_w_lt_e_2 perm_valuation_pair) h2'
  have weight_product_bound_2 : w (pairwise_wronskian D b 0 1) * w (pairwise_wronskian D b 0 2) < X * N ^ 4 := by rw [mul_comm]; exact h_height_bound_7
  have ideal_radical_lift : w (pairwise_wronskian D b 0 1) * w (pairwise_wronskian D b 1 3) < X * N ^ 4 := by rw [mul_comm]; exact h13
  have sf : ∀ i, w (pairwise_wronskian D b i i) = 0 := fun i => by rw [wronskian_diagonal_zero D, map_zero]
  have key : ∀ i j, w (pairwise_wronskian D b i j) ≤ w (pairwise_wronskian D b 0 2) ∨ w (pairwise_wronskian D b i j) ≤ w (pairwise_wronskian D b 1 3) ∨
      w (pairwise_wronskian D b i j) ≤ w (pairwise_wronskian D b 0 1) ∨ w (pairwise_wronskian D b i j) ≤ w (pairwise_wronskian D b 2 3) := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl (by rw [sf]; exact zero_le')
      | exact Or.inl le_rfl
      | exact Or.inr (Or.inl le_rfl)
      | exact Or.inr (Or.inr (Or.inl le_rfl))
      | exact Or.inr (Or.inr (Or.inr le_rfl))
      | exact Or.inl (le_of_eq (swap_flag _ _))
      | exact Or.inr (Or.inl (le_of_eq (swap_flag _ _)))
      | exact Or.inr (Or.inr (Or.inl (le_of_eq (swap_flag _ _))))
      | exact Or.inr (Or.inr (Or.inr (le_of_eq (swap_flag _ _))))
      | exact (le_max_iff.1 weight_subadditive_2).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 ((swap_flag _ _).trans_le weight_subadditive_2)).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 weight_triangle_ineq).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 ((swap_flag _ _).trans_le weight_triangle_ineq)).elim (fun h => Or.inr (Or.inl h))
          (fun h => Or.inr (Or.inr (Or.inr h)))
  have base : ∀ i j, w (pairwise_wronskian D b 0 1) * w (pairwise_wronskian D b i j) < X * N ^ 4 := fun i j => by
    rcases key i j with h | h | h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) weight_product_bound_2
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) ideal_radical_lift
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) cubic_residual_term
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) uniform_lifting_and_separation
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
  rw [sorted_enumeration_tail] at hq
  have h_weighted_bound_3 : w (pairwise_wronskian D b 0 1) * E < X * N ^ 4 := by rw [hq]; exact base q.1 q.2
  unfold valuation_family_main_theorem.extended_model valuation_family_main_theorem.def_valuation_family_main_theorem_6 pair_sup
  rw [hNe, sorted_enumeration_tail, div_pow_two_mul_div_pow_two, div_pow_three_sq]
  exact ⟨(div_lt_iff₀ (h_intro_14 6)).2 exponential_inverse_for_level_two, (div_lt_iff₀ (h_intro_14 4)).2 h_weighted_bound_3⟩

theorem instance_valuation_derivation_core_2 : h_permutation_agree.nat_power_inequalities := by
  intro K F _ _ _ _ D w δ b X _ s hem h1 h2 h3
  exact det_bound_under_valuation w δ s hem h1 h2 h3

end
end bounded_height_framework.valuation_derivation_core
