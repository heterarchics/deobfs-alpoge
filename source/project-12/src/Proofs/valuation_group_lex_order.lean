import Proofs.diophantine_valuation_bounds

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField

namespace valuation_group_fundamental


theorem rep {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, -valuation_int_part γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [log_cubed_bound, valuation_int_part]

theorem real_part_mk (r : ℝ) (n : ℤ) :
    log_cubed_bound ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [log_cubed_bound]

theorem int_part_mk (r : ℝ) (n : ℤ) :
    valuation_int_part ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [valuation_int_part]

theorem mk_lt_iff (r s : ℝ) (m n : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex (s, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔
      r < s ∨ r = s ∧ m < n := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem first_component_multiplicative {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y := by
  rw [rep hx, rep hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, real_part_mk]

theorem second_component_multiplicative {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  rw [rep hx, rep hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, int_part_mk]
  ring


section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_min_char_fin4 (w : Valuation F Γ) (a : Fin 4 → F) :
    norm_sup w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem norm_shift_invariant (w : Valuation F Γ) (a : Fin 4 → F) : norm_sup w (swap_last_two a) = norm_sup w a := by
  rw [valuation_min_char_fin4, valuation_min_char_fin4]; simp [swap_last_two, max_comm]

theorem second_max_ratio_formula (w : Valuation F Γ) (a : Fin 4 → F) :
    term_qmmesj w (swap_last_two a) = max (w (a 2)) (w (a 3)) / norm_sup w a := by
  rw [term_qmmesj, norm_shift_invariant]; simp [swap_last_two]

theorem swap_involution_valuation_group_fundamental (a : Fin 4 → F) : swap_last_two (swap_last_two a) = a := by
  funext i; fin_cases i <;> rfl

theorem valuation_two_le_one (w : Valuation F Γ) : w 2 ≤ 1 := by
  have : (2 : F) = 1 + 1 := by norm_num
  rw [this]; exact (Valuation.map_add w 1 1).trans (by simp)

theorem valuation_four_eq_two_sq (w : Valuation F Γ) : w 4 = w 2 ^ 2 := by
  rw [← map_pow]; norm_num

theorem valuation_four_le_one (w : Valuation F Γ) : w 4 ≤ 1 := by
  rw [valuation_four_eq_two_sq]; exact pow_le_one₀ zero_le (valuation_two_le_one w)

theorem norm_nonzero_of_nonzero (w : Valuation F Γ) (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) : norm_sup w a ≠ 0 := by
  rw [valuation_min_char_fin4]; intro h0
  have : w (a 0) ≤ 0 := h0 ▸ le_max_of_le_left (le_max_left _ _)
  exact h 0 ((Valuation.zero_iff w).mp (le_antisymm this zero_le))

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem flip_false_is_id (a : Fin 4 → F) : conditional_swap false a = a := rfl
theorem flip_true_eq_rotate (a : Fin 4 → F) : conditional_swap true a = swap_last_two a := rfl

theorem norm_invariant_under_flip (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) : norm_sup w (conditional_swap s a) = norm_sup w a := by
  cases s
  · rfl
  · exact norm_shift_invariant w a

theorem eq_under_condition (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (s : Bool)
    (hR : def_valuation_family_main_theorem_9 D w δ (conditional_swap s a)) : term_qmmesj w (conditional_swap s a) = min_pair_ratio w a := by
  have hN : 0 < norm_sup w a := zero_lt_iff.mpr (norm_nonzero_of_nonzero w a ha)
  have hM : norm_sup w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := valuation_min_char_fin4 w a
  have hem : term_qmmesj w a = max (w (a 0)) (w (a 1)) / norm_sup w a := rfl
  have hr1_witness := second_max_ratio_formula w a
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w a = min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / norm_sup w a := rfl
  set p := max (w (a 0)) (w (a 1))
  set q := max (w (a 2)) (w (a 3))
  have intertwining_structured_decomposition_partition_3 : p ≤ norm_sup w a := hM ▸ le_max_left _ _
  have q_ne_zero_2 : q ≤ norm_sup w a := hM ▸ le_max_right _ _
  cases s
  · rw [flip_false_is_id] at hR ⊢
    rw [hem, eval2_homogeneous_scaling_compatible_embedding_lifting]; congr 1
    unfold def_valuation_family_main_theorem_9 at hR
    split_ifs at hR with h
    · rw [hem, div_lt_one₀ hN] at h
      have : p < q := by
        rw [hM] at h; rcases lt_max_iff.mp h with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      exact (min_eq_left this.le).symm
    · rw [hem, div_lt_one₀ hN, not_lt] at h
      have h1 := hR.1
      rw [hr1_witness, div_eq_one_iff_eq hN.ne'] at h1
      rw [le_antisymm intertwining_structured_decomposition_partition_3 h, h1, min_self]
  · rw [flip_true_eq_rotate] at hR ⊢
    rw [hr1_witness, eval2_homogeneous_scaling_compatible_embedding_lifting]; congr 1
    unfold def_valuation_family_main_theorem_9 at hR
    split_ifs at hR with h
    · rw [hr1_witness, div_lt_one₀ hN] at h
      have : q < p := by
        rw [hM] at h; rcases lt_max_iff.mp h with h | h
        · exact h
        · exact absurd h (lt_irrefl _)
      exact (min_eq_right this.le).symm
    · rw [hr1_witness, div_lt_one₀ hN, not_lt] at h
      have h1 := hR.1
      rw [swap_involution_valuation_group_fundamental, hem, div_eq_one_iff_eq hN.ne'] at h1
      rw [le_antisymm q_ne_zero_2 h, h1, min_self]

theorem eq_diff_under_sum_condition (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    diff_eighth_powers a = a 2 ^ 8 - a 3 ^ 8 := by
  rw [diff_eighth_powers]; linear_combination heq

theorem invariant_under_flip_with_sum_condition (w : Valuation F Γ) (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (s : Bool) : term_ajacic w (conditional_swap s a) = term_ajacic w a := by
  cases s
  · rfl
  · rw [flip_true_eq_rotate, term_ajacic, term_ajacic, norm_shift_invariant, eq_diff_under_sum_condition a heq]; rfl

theorem valuation_pairs_equal_under_conditions (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : witt_congruence_pair w a) :
    w (a 0) = w (a 1) ∧ w (a 2) = w (a 3) := by
  have hN : 0 < norm_sup w a := zero_lt_iff.mpr (norm_nonzero_of_nonzero w a ha)
  have n_def_eq : 0 < norm_sup w a ^ 8 := pow_pos hN 8
  set m := min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3)))
  have hb : w (diff_eighth_powers a) < m ^ 8 := by
    have h1 : term_ajacic w a < (m / norm_sup w a) ^ 8 :=
      lt_of_lt_of_le hn (mul_le_of_le_one_left zero_le (valuation_four_le_one w))
    rw [term_ajacic, div_pow] at h1
    exact (div_lt_div_iff_of_pos_right n_def_eq).mp h1
  have key : ∀ x y : F, diff_eighth_powers a = x ^ 8 - y ^ 8 → m ≤ max (w x) (w y) → w x = w y := by
    intro x y hxy hm
    by_contra kernel_nonzero_3
    have iterate_grow_bound : m ^ 8 ≤ max (w x) (w y) ^ 8 := pow_le_pow_left₀ zero_le hm 8
    rcases lt_or_gt_of_ne kernel_nonzero_3 with h | h
    · have z_sub_x_ne_zero : w (x ^ 8) < w (y ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [hxy, Valuation.map_sub_eq_of_lt_right _ z_sub_x_ne_zero, map_pow] at hb
      rw [max_eq_right h.le] at iterate_grow_bound; exact absurd (lt_of_lt_of_le hb iterate_grow_bound) (lt_irrefl _)
    · have z_sub_x_ne_zero : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [hxy, Valuation.map_sub_eq_of_lt_left _ z_sub_x_ne_zero, map_pow] at hb
      rw [max_eq_left h.le] at iterate_grow_bound; exact absurd (lt_of_lt_of_le hb iterate_grow_bound) (lt_irrefl _)
  exact ⟨key _ _ rfl (min_le_left _ _), key _ _ (eq_diff_under_sum_condition a heq) (min_le_right _ _)⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem eq_sigma_reindex (a : Fin 4 → F) (k : Fin 4) : swap_last_two a k = a (![2, 3, 0, 1] k) := by
  fin_cases k <;> rfl

theorem sup_rotate_le_sup (w : Valuation F Γ) (a : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D (swap_last_two a) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2) := by
  apply Finset.sup_le
  rintro ⟨i, j⟩ -
  have : pairwise_wronskian D (swap_last_two a) i j = pairwise_wronskian D a (![2, 3, 0, 1] i) (![2, 3, 0, 1] j) := by
    simp only [pairwise_wronskian, eq_sigma_reindex]
  rw [this]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (_, _))

theorem invariant_under_flip (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) :
    pair_sup D w (conditional_swap s a) = pair_sup D w a := by
  cases s
  · rfl
  · rw [flip_true_eq_rotate, pair_sup, pair_sup, norm_shift_invariant]
    congr 1
    apply le_antisymm (sup_rotate_le_sup w a)
    have := sup_rotate_le_sup (D := D) w (swap_last_two a)
    rwa [swap_involution_valuation_group_fundamental] at this

theorem invariant_under_flip_2 (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) :
    cross_pair_norm D w (conditional_swap s a) = cross_pair_norm D w a := by
  cases s
  · rfl
  · rw [flip_true_eq_rotate, cross_pair_norm, cross_pair_norm, norm_shift_invariant, max_comm]; rfl

theorem bounded_by_norm_times (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (i j : Fin 4) :
    w (pairwise_wronskian D a i j) ≤ pair_sup D w a * norm_sup w a ^ 2 := by
  have hN : 0 < norm_sup w a ^ 2 := pow_pos (zero_lt_iff.mpr (norm_nonzero_of_nonzero w a ha)) 2
  rw [pair_sup, div_mul_cancel₀ _ hN.ne']
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem discriminant_expansion_with_xy (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x * y = a 1 * a 3) :
    def_valuation_family_main_theorem_2 D a ^ 2 =
      (pairwise_wronskian D a 3 1 / y ^ 2) ^ 4 * (diff_eighth_powers a / y ^ 8) ^ 2 / ((x / y) ^ 4 * (4 * (x / y) ^ 8)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : def_valuation_family_main_theorem_2 D a = pairwise_wronskian D a 3 1 ^ 2 * diff_eighth_powers a / (2 * (a 1 * a 3) ^ 6) := by
    simp only [def_valuation_family_main_theorem_2, lam]; field_simp
  rw [e, ← hxy]; field_simp; ring

theorem valuation_of_discriminant_bounded (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h_solution_exists : sub_equiv_inductive D a)
    (hz : exists_transformed_bound D w δ a X) (hn : witt_congruence_pair w a) (h2 : (2 : F) ≠ 0) : w (def_valuation_family_main_theorem_2 D a) ≤ X := by
  obtain ⟨s, hR, hz2, -⟩ := hz
  have ha := h_solution_exists.ne
  have hN : 0 < norm_sup w a := zero_lt_iff.mpr (norm_nonzero_of_nonzero w a ha)
  obtain ⟨height_zero_one_bound, h23⟩ := valuation_pairs_equal_under_conditions w a ha h_solution_exists.eq hn
  have hem := eq_under_condition w δ a ha s hR
  have hpos : term_hjnnub D w (conditional_swap s a) ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
  rw [term_hjnnub, hem, invariant_under_flip_with_sum_condition w a h_solution_exists.eq, invariant_under_flip] at hpos
  rw [max_eq_right hn.le] at hpos
  have hnA : norm_sup w a = max (w (a 1)) (w (a 3)) := by rw [valuation_min_char_fin4, height_zero_one_bound, h23, max_self, max_self]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w a = min (w (a 1)) (w (a 3)) / norm_sup w a := by
    rw [min_pair_ratio, height_zero_one_bound, h23, max_self, max_self]
  have hep : w (pairwise_wronskian D a 3 1) / norm_sup w a ^ 2 ≤ pair_sup D w a := by
    rw [div_le_iff₀ (pow_pos hN 2)]; exact bounded_by_norm_times w a ha 3 1
  have hw1 : w (a 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (ha 1)
  have h_decomp_5 : w (a 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (ha 3)
  have h_sc_ne_zero : 0 < min_pair_ratio w a := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; apply div_pos _ hN
    rcases min_choice (w (a 1)) (w (a 3)) with h | h <;> rw [h] <;> exact zero_lt_iff.mpr ‹_›
  have hden : 0 < min_pair_ratio w a ^ 4 * (w 4 * min_pair_ratio w a ^ 8) := by
    have : (0 : Γ) < w 4 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2))
    exact mul_pos (pow_pos h_sc_ne_zero 4) (mul_pos this (pow_pos h_sc_ne_zero 8))
  suffices h : w (def_valuation_family_main_theorem_2 D a) ^ 2 ≤ X ^ 2 from
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  refine le_trans ?_ hpos
  calc w (def_valuation_family_main_theorem_2 D a) ^ 2
      = (w (pairwise_wronskian D a 3 1) / norm_sup w a ^ 2) ^ 4 * term_ajacic w a ^ 2 / (min_pair_ratio w a ^ 4 * (w 4 * min_pair_ratio w a ^ 8)) := by
        rw [term_ajacic, eval2_homogeneous_scaling_compatible_embedding_lifting, hnA]
        rcases le_total (w (a 1)) (w (a 3)) with h | h
        · rw [min_eq_left h, max_eq_right h, ← map_pow,
            discriminant_expansion_with_xy a ha (a 1) (a 3) (ha 1) (ha 3) rfl]
          simp only [map_div₀, map_mul, map_pow]
        · rw [min_eq_right h, max_eq_left h, ← map_pow,
            discriminant_expansion_with_xy a ha (a 3) (a 1) (ha 3) (ha 1) (mul_comm _ _)]
          simp only [map_div₀, map_mul, map_pow]
    _ ≤ pair_sup D w a ^ 4 * term_ajacic w a ^ 2 / (min_pair_ratio w a ^ 4 * (w 4 * min_pair_ratio w a ^ 8)) := by
        rw [div_le_div_iff_of_pos_right hden]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hep 4) le_rfl
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

def ratio_over_lam (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (a 0 ^ 7 * pairwise_wronskian D a 1 0 / a 1) / (2 * a 1 ^ 4 * a 3 ^ 4)
def auxiliary_expr_a23 (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (a 2 ^ 7 * pairwise_wronskian D a 3 2 / a 3) / (2 * a 1 ^ 4 * a 3 ^ 4)

theorem derivative_of_power_sum_identity (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (z_sub_x_ne_zero : (8 : F) ≠ 0) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  apply mul_left_cancel₀ z_sub_x_ne_zero
  norm_num at h
  linear_combination h

theorem discriminant_as_difference (a : Fin 4 → F) (h_solution_exists : sub_equiv_inductive D a) (z_sub_x_ne_zero : (8 : F) ≠ 0) : def_valuation_family_main_theorem_2 D a = auxiliary_expr_a23 D a - ratio_over_lam D a := by
  have h1 := h_solution_exists.ne 1
  have h3 := h_solution_exists.ne 3
  have hd := derivative_of_power_sum_identity (D := D) a h_solution_exists.eq z_sub_x_ne_zero
  have coefficients_realizable_as_mvpolynomials : a 1 * a 2 ^ 7 * pairwise_wronskian D a 3 2 - a 0 ^ 7 * a 3 * pairwise_wronskian D a 1 0 = pairwise_wronskian D a 3 1 * diff_eighth_powers a := by
    simp only [pairwise_wronskian, diff_eighth_powers]
    linear_combination (-(a 1 * a 3)) * hd + (a 1 * D (a 3)) * h_solution_exists.eq
  have v_le_bound_expr : a 2 ^ 7 * pairwise_wronskian D a 3 2 / a 3 - a 0 ^ 7 * pairwise_wronskian D a 1 0 / a 1 = lam D a * diff_eighth_powers a := by
    rw [lam]; field_simp
    linear_combination coefficients_realizable_as_mvpolynomials
  simp only [def_valuation_family_main_theorem_2, ratio_over_lam, auxiliary_expr_a23]
  rw [← sub_div, ← mul_sub, v_le_bound_expr]; ring
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valuation_of_two_positive_valuation_group_fundamental (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) : 0 < w 2 :=
  zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h2)

theorem valuation_ratio_bound_valuation_group_fundamental (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : cross_pair_norm D w a * pair_sup D w a ≤ w 2 * X) (i j : Fin 4) (g : F)
    (hg : w g ≤ max (w (pairwise_wronskian D a 0 1)) (w (pairwise_wronskian D a 2 3))) :
    w (pairwise_wronskian D a i j) * w g / (w 2 * norm_sup w a ^ 4) ≤ X := by
  have hN : 0 < norm_sup w a := zero_lt_iff.mpr (norm_nonzero_of_nonzero w a ha)
  have hN2 : 0 < norm_sup w a ^ 2 := pow_pos hN 2
  rw [div_le_iff₀ (mul_pos (valuation_of_two_positive_valuation_group_fundamental w h2) (pow_pos hN 4))]
  have hg' : w g ≤ cross_pair_norm D w a * norm_sup w a ^ 2 := by
    rw [cross_pair_norm, div_mul_cancel₀ _ hN2.ne']; exact hg
  calc w (pairwise_wronskian D a i j) * w g ≤ (pair_sup D w a * norm_sup w a ^ 2) * (cross_pair_norm D w a * norm_sup w a ^ 2) :=
        mul_le_mul' (bounded_by_norm_times w a ha i j) hg'
    _ = (cross_pair_norm D w a * pair_sup D w a) * norm_sup w a ^ 4 := by
        rw [show norm_sup w a ^ 4 = norm_sup w a ^ 2 * norm_sup w a ^ 2 by rw [← pow_add]]
        simp only [mul_comm, mul_assoc, mul_left_comm]
    _ ≤ (w 2 * X) * norm_sup w a ^ 4 := mul_le_mul' hnn le_rfl
    _ = X * (w 2 * norm_sup w a ^ 4) := by simp only [mul_comm, mul_left_comm]

theorem valuation_of_aux_a01_bounded (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : cross_pair_norm D w a * pair_sup D w a ≤ w 2 * X) (height_zero_one_bound : w (a 0) = w (a 1)) (hnA : norm_sup w a = w (a 3)) :
    w (ratio_over_lam D a) ≤ X * (w (a 1) / w (a 3)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : ratio_over_lam D a = pairwise_wronskian D a 3 1 * pairwise_wronskian D a 1 0 / (2 * a 3 ^ 4) * (a 1 / a 3) * (a 0 / a 1) ^ 7 := by
    simp only [ratio_over_lam, lam]; field_simp
  have hw1 : w (a 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr h1
  rw [e, map_mul, map_mul, map_pow, map_div₀ w (a 0), height_zero_one_bound, div_self hw1, one_pow, mul_one,
    map_div₀ w (a 1) (a 3)]
  apply mul_le_mul' _ le_rfl
  have := valuation_ratio_bound_valuation_group_fundamental w a ha X h2 hnn 3 1 (pairwise_wronskian D a 1 0) (by
    rw [show pairwise_wronskian D a 1 0 = -pairwise_wronskian D a 0 1 by simp only [pairwise_wronskian]; ring, Valuation.map_neg]
    exact le_max_left _ _)
  rw [hnA] at this
  simpa only [map_div₀, map_mul, map_pow] using this

theorem valuation_of_aux_a23_bounded (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : cross_pair_norm D w a * pair_sup D w a ≤ w 2 * X) (h23 : w (a 2) = w (a 3)) (hnA : norm_sup w a = w (a 1)) :
    w (auxiliary_expr_a23 D a) ≤ X * (w (a 3) / w (a 1)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : auxiliary_expr_a23 D a = pairwise_wronskian D a 3 1 * pairwise_wronskian D a 3 2 / (2 * a 1 ^ 4) * (a 3 / a 1) * (a 2 / a 3) ^ 7 := by
    simp only [auxiliary_expr_a23, lam]; field_simp
  have h_decomp_5 : w (a 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr h3
  rw [e, map_mul, map_mul, map_pow, map_div₀ w (a 2), h23, div_self h_decomp_5, one_pow, mul_one,
    map_div₀ w (a 3) (a 1)]
  apply mul_le_mul' _ le_rfl
  have := valuation_ratio_bound_valuation_group_fundamental w a ha X h2 hnn 3 1 (pairwise_wronskian D a 3 2) (by
    rw [show pairwise_wronskian D a 3 2 = -pairwise_wronskian D a 2 3 by simp only [pairwise_wronskian]; ring, Valuation.map_neg]
    exact le_max_right _ _)
  rw [hnA] at this
  simpa only [map_div₀, map_mul, map_pow] using this

theorem joint_valuation_bounds_on_aux_expressions (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (hX : X ≠ 0)
    (h_solution_exists : sub_equiv_inductive D a) (h2 : (2 : F) ≠ 0) (z_sub_x_ne_zero : (8 : F) ≠ 0) (hz : exists_transformed_bound D w δ a X) (hn : witt_congruence_pair w a)
    (hnn : cross_pair_norm D w a * pair_sup D w a ≤ w 2 * X) :
    w (ratio_over_lam D a) ≤ X ∧ w (auxiliary_expr_a23 D a) ≤ X ∧ (w (a 1) < w (a 3) → w (ratio_over_lam D a) < X) ∧
      (w (a 3) < w (a 1) → w (auxiliary_expr_a23 D a) < X) := by
  have ha := h_solution_exists.ne
  obtain ⟨height_zero_one_bound, h23⟩ := valuation_pairs_equal_under_conditions w a ha h_solution_exists.eq hn
  have hE := valuation_of_discriminant_bounded w δ a X h_solution_exists hz hn h2
  have he := discriminant_as_difference a h_solution_exists z_sub_x_ne_zero
  have h_log_height_nonneg_3 : 0 < X := zero_lt_iff.mpr hX
  have hw1 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 1))
  have h_decomp_5 : 0 < w (a 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 3))
  have hnA : norm_sup w a = max (w (a 1)) (w (a 3)) := by rw [valuation_min_char_fin4, height_zero_one_bound, h23, max_self, max_self]
  rcases le_total (w (a 1)) (w (a 3)) with h | h
  · have hA := valuation_of_aux_a01_bounded w a ha X h2 hnn height_zero_one_bound (by rw [hnA, max_eq_right h])
    have hA' : w (ratio_over_lam D a) ≤ X :=
      hA.trans (mul_le_of_le_one_right zero_le ((div_le_one₀ h_decomp_5).mpr h))
    have hB : w (auxiliary_expr_a23 D a) ≤ X := by
      rw [show auxiliary_expr_a23 D a = def_valuation_family_main_theorem_2 D a + ratio_over_lam D a by rw [he]; ring]
      exact (Valuation.map_add w _ _).trans (max_le hE hA')
    refine ⟨hA', hB, fun hl => ?_, fun hl => absurd h (not_le.mpr hl)⟩
    exact lt_of_le_of_lt hA (mul_lt_of_lt_one_right h_log_height_nonneg_3 ((div_lt_one₀ h_decomp_5).mpr hl))
  · have hB := valuation_of_aux_a23_bounded w a ha X h2 hnn h23 (by rw [hnA, max_eq_left h])
    have hB' : w (auxiliary_expr_a23 D a) ≤ X :=
      hB.trans (mul_le_of_le_one_right zero_le ((div_le_one₀ hw1).mpr h))
    have hA : w (ratio_over_lam D a) ≤ X := by
      rw [show ratio_over_lam D a = auxiliary_expr_a23 D a - def_valuation_family_main_theorem_2 D a by rw [he]; ring]
      exact (Valuation.map_sub w _ _).trans (max_le hB' hE)
    refine ⟨hA, hB', fun hl => absurd h (not_le.mpr hl), fun hl => ?_⟩
    exact lt_of_le_of_lt hB (mul_lt_of_lt_one_right h_log_height_nonneg_3 ((div_lt_one₀ hw1).mpr hl))

theorem discriminant_bound_from_quadratic_condition (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h_solution_exists : sub_equiv_inductive D a)
    (hz : exists_transformed_bound D w δ a X) (hX : X ≤ w 2 * (min_pair_ratio w a * pair_sup D w a) ^ 2) :
    cross_pair_norm D w a * pair_sup D w a ≤ w 2 * X := by
  obtain ⟨s, hR, hz2, hN⟩ := hz
  have hem := eq_under_condition w δ a h_solution_exists.ne s hR
  rw [conditional_bound_or_sup, if_pos, invariant_under_flip_2, invariant_under_flip] at hN
  · exact hN
  · rw [hz2, hem, invariant_under_flip]; exact pow_le_pow_left₀ zero_le hX 2
end

theorem valuation_pow_gamma_ordered_group_construction {x : Γ} (hx : x ≠ 0) (n : ℕ) : log_cubed_bound (x ^ n) = n * log_cubed_bound x := by
  induction n with
  | zero => simp [log_cubed_bound]; rfl
  | succ n ih => rw [pow_succ, first_component_multiplicative (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem residue_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) : valuation_int_part (x ^ n) = n * valuation_int_part x := by
  induction n with
  | zero => simp [valuation_int_part]; rfl
  | succ n ih => rw [pow_succ, second_component_multiplicative (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem quotient_rule_valuation_group_fundamental {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : log_cubed_bound (x / y) = log_cubed_bound x - log_cubed_bound y := by
  have := first_component_multiplicative (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at this; linarith

theorem log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent : log_cubed_bound (1 : Γ) = 0 := by simp [log_cubed_bound]; rfl

theorem gamma_lt_via_norm {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : log_cubed_bound x < log_cubed_bound y) : x < y := by
  rw [rep hx, rep hy, mk_lt_iff]; exact Or.inl h

theorem valuation_strict_mono_under_equal_image {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x < y) (specialized_chart_implication : valuation_int_part x = valuation_int_part y) :
    log_cubed_bound x < log_cubed_bound y := by
  rw [rep hx, rep hy, mk_lt_iff, specialized_chart_implication] at h
  rcases h with h | ⟨_, h⟩
  · exact h
  · exact absurd h (lt_irrefl _)

theorem nonneg_of_le_eq_zero {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) (hl : log_cubed_bound x = log_cubed_bound y)
    (specialized_chart_implication : valuation_int_part y = 0) : 0 ≤ valuation_int_part x := by
  by_contra hc
  apply absurd h (not_le.mpr _)
  rw [rep hx, rep hy, mk_lt_iff, hl, specialized_chart_implication]
  exact Or.inr ⟨rfl, by omega⟩

theorem eq_of_val_and_v_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : log_cubed_bound x = log_cubed_bound y) (h2 : valuation_int_part x = valuation_int_part y) :
    x = y := by
  rw [rep hx, rep hy, h1, h2]

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem strict_mono_val_of_lt (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g h : F} (hgh : S.base_valuation g < S.base_valuation h) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    intro h0; rw [h0, map_zero] at hgh; exact absurd hgh (not_lt.mpr zero_le)
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hh)
  have h_val_ne_zero_5 := (Valuation.ne_zero_iff S.base_valuation).mpr hg
  have h_ne_zero_iff := (Valuation.ne_zero_iff S.base_valuation).mpr hh
  have l := valuation_strict_mono_under_equal_image h_val_ne_zero_5 h_ne_zero_iff hgh (by rw [S.valuation_int_zero, S.valuation_int_zero])
  rw [← S.size d, ← S.size d] at l
  exact gamma_lt_via_norm ((Valuation.ne_zero_iff _).mpr hg) ((Valuation.ne_zero_iff _).mpr hh) l

theorem val_eq_max_of_bounded (S : complex_structure_derivation_valuation_complex 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (specialized_chart_implication : valuation_int_part X = 0)
    (h0 : S.base_valuation g = X) (hd : ∀ d, S.w d g ≤ X) : ∀ d, S.w d g = X := by
  have hg : g ≠ 0 := by intro h; rw [h, map_zero] at h0; exact hX h0.symm
  have nd : ∀ d, S.w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hg
  have hl : ∀ d, log_cubed_bound (S.w d g) = log_cubed_bound X := fun d => by rw [S.size d, h0]
  have hnn : ∀ d, 0 ≤ valuation_int_part (S.w d g) := fun d => nonneg_of_le_eq_zero (nd d) hX (hd d) (hl d) specialized_chart_implication
  intro d
  have hle := single_le_finsum d (S.fin g) hnn
  rw [S.sum g] at hle
  exact eq_of_val_and_v_eq (nd d) hX (hl d) (by rw [specialized_chart_implication]; exact le_antisymm hle (hnn d))

theorem val_lt_of_strict_dir (S : complex_structure_derivation_valuation_complex 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (specialized_chart_implication : valuation_int_part X = 0)
    (h0 : S.base_valuation g ≤ X) (hd : ∀ d, S.w d g ≤ X) (d1 : S.Dir) (h1 : S.w d1 g < X) : S.base_valuation g < X := by
  by_contra hc
  have := val_eq_max_of_bounded S g X hX specialized_chart_implication (le_antisymm h0 (not_lt.mp hc)) hd d1
  exact absurd h1 (by rw [this]; exact lt_irrefl _)
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem val_poly_bound (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (hn : witt_congruence_pair w a) :
    w (diff_eighth_powers a) < w 4 * min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ^ 8 := by
  have n_def_eq : 0 < norm_sup w a ^ 8 := pow_pos (zero_lt_iff.mpr (norm_nonzero_of_nonzero w a ha)) 8
  have h := hn
  rw [witt_congruence_pair, term_ajacic, min_pair_ratio, div_pow, ← mul_div_assoc] at h
  exact (div_lt_div_iff_of_pos_right n_def_eq).mp h

theorem val_poly_bound_with_eq (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : witt_congruence_pair w a) :
    w (diff_eighth_powers a) < w (4 * a 1 ^ 8) ∧ w (diff_eighth_powers a) < w (4 * a 3 ^ 8) := by
  obtain ⟨height_zero_one_bound, h23⟩ := valuation_pairs_equal_under_conditions w a ha heq hn
  have h := val_poly_bound w a ha hn
  rw [height_zero_one_bound, h23, max_self, max_self] at h
  rw [map_mul, map_pow, map_mul, map_pow]
  exact ⟨h.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (min_le_left _ _) 8)),
    h.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (min_le_right _ _) 8))⟩

theorem condition_from_bounds_valuation_group_fundamental (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (h1 : w (diff_eighth_powers a) < w (4 * a 1 ^ 8)) (h3 : w (diff_eighth_powers a) < w (4 * a 3 ^ 8)) : witt_congruence_pair w a := by
  have n_def_eq : 0 < norm_sup w a ^ 8 := pow_pos (zero_lt_iff.mpr (norm_nonzero_of_nonzero w a ha)) 8
  rw [witt_congruence_pair, term_ajacic, min_pair_ratio, div_pow, ← mul_div_assoc, div_lt_div_iff_of_pos_right n_def_eq]
  rw [map_mul, map_pow] at h1 h3
  rcases min_choice (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h <;> rw [h]
  · exact h1.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (le_max_right _ _) 8))
  · exact h3.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (le_max_right _ _) 8))

theorem preserved_across_dirs (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : witt_congruence_pair S.base_valuation a) : witt_congruence_pair (S.w d) a := by
  obtain ⟨h1, h3⟩ := val_poly_bound_with_eq S.base_valuation a ha heq hn
  exact condition_from_bounds_valuation_group_fundamental (S.w d) a ha (strict_mono_val_of_lt S d h1) (strict_mono_val_of_lt S d h3)

theorem from_val_conditions (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h_solution_exists : sub_equiv_inductive D a)
    (hz : exists_transformed_bound D w δ a X) (eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w a = 1) (hX : X < w 2 * pair_sup D w a ^ 2) : witt_congruence_pair w a := by
  obtain ⟨s, hR, hz2, -⟩ := hz
  have hem := eq_under_condition w δ a h_solution_exists.ne s hR
  have hpos : term_hjnnub D w (conditional_swap s a) ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
  rw [term_hjnnub, hem, eval2_homogeneous_scaling_compatible_embedding_lifting, invariant_under_flip_with_sum_condition w a h_solution_exists.eq, invariant_under_flip, one_pow, one_pow, mul_one, one_mul] at hpos
  by_contra hn
  rw [witt_congruence_pair, eval2_homogeneous_scaling_compatible_embedding_lifting, one_pow, mul_one, not_lt] at hn
  rw [max_eq_left hn] at hpos
  have hnb : term_ajacic w a ≠ 0 := by
    rw [term_ajacic]; apply div_ne_zero
    · rw [Valuation.ne_zero_iff, diff_eighth_powers]; exact sub_ne_zero.mpr h_solution_exists.off.1
    · exact pow_ne_zero _ (norm_nonzero_of_nonzero w a h_solution_exists.ne)
  rw [pow_two (term_ajacic w a), ← mul_assoc, mul_div_cancel_right₀ _ hnb] at hpos
  have h1 : (w 2 * pair_sup D w a ^ 2) ^ 2 ≤ X ^ 2 := by
    rw [mul_pow, ← valuation_four_eq_two_sq, ← pow_mul, mul_comm]
    exact (mul_le_mul' le_rfl hn).trans hpos
  exact absurd h1 (not_le.mpr (pow_lt_pow_left₀ hX zero_le two_ne_zero))

theorem eq_zero_2 (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) : valuation_int_part (pair_sup D S.base_valuation a) = 0 := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.base_valuation (a i))
  rw [pair_sup, hq, norm_sup, hi, ← map_pow, ← map_div₀]
  exact S.valuation_int_zero _

theorem dir_nonzero (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : witt_congruence_pair S.base_valuation a) (eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio S.base_valuation a = 1) :
    log_cubed_bound (min_pair_ratio (S.w d) a) = 0 ∧ min_pair_ratio (S.w d) a ≠ 0 := by
  obtain ⟨height_zero_one_bound, h23⟩ := valuation_pairs_equal_under_conditions S.base_valuation a ha heq hn
  obtain ⟨h_upper_unipotent_apply, h_log_sum_two_three⟩ := valuation_pairs_equal_under_conditions (S.w d) a ha heq (preserved_across_dirs S d a ha heq hn)
  have hN := norm_nonzero_of_nonzero S.base_valuation a ha
  have h13 : S.base_valuation (a 1) = S.base_valuation (a 3) := by
    rw [min_pair_ratio, div_eq_one_iff_eq hN, valuation_min_char_fin4, height_zero_one_bound, h23, max_self, max_self] at eval2_homogeneous_scaling_compatible_embedding_lifting
    exact le_antisymm ((le_max_left _ _).trans (eval2_homogeneous_scaling_compatible_embedding_lifting ▸ min_le_right _ _))
      ((le_max_right _ _).trans (eval2_homogeneous_scaling_compatible_embedding_lifting ▸ min_le_left _ _))
  have n1 : S.w d (a 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 1)
  have degree_triple : S.w d (a 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 3)
  have h_log_neg_inv : log_cubed_bound (S.w d (a 1)) = log_cubed_bound (S.w d (a 3)) := by rw [S.size, S.size, h13]
  have injection_witness : min_pair_ratio (S.w d) a = min (S.w d (a 1)) (S.w d (a 3)) / max (S.w d (a 1)) (S.w d (a 3)) := by
    rw [min_pair_ratio, valuation_min_char_fin4, h_upper_unipotent_apply, h_log_sum_two_three, max_self, max_self]
  have exists_orthogonal_nilpotent_element : log_cubed_bound (min (S.w d (a 1)) (S.w d (a 3))) = log_cubed_bound (S.w d (a 1)) := by
    rcases min_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h]; exact h_log_neg_inv.symm
  have hmax : log_cubed_bound (max (S.w d (a 1)) (S.w d (a 3))) = log_cubed_bound (S.w d (a 1)) := by
    rcases max_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h]; exact h_log_neg_inv.symm
  have extended_model : min (S.w d (a 1)) (S.w d (a 3)) ≠ 0 := by
    rcases min_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h] <;> assumption
  have height_max_height_cardinality_instances : max (S.w d (a 1)) (S.w d (a 3)) ≠ 0 := by
    rcases max_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h] <;> assumption
  rw [injection_witness]
  exact ⟨by rw [quotient_rule_valuation_group_fundamental extended_model height_max_height_cardinality_instances, exists_orthogonal_nilpotent_element, hmax, sub_self], div_ne_zero extended_model height_max_height_cardinality_instances⟩

theorem bound_under_direction (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (X L : Γ) (h_log_height_nonneg_3 : X ≠ 0) (specialized_chart_implication : valuation_int_part X = 0)
    (hn : witt_congruence_pair S.base_valuation a) (eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio S.base_valuation a = 1) (l_pos : transition_coefficient_ratio D S.base_valuation a = L)
    (h_theta_3 : transition_coefficient_ratio D (S.w d) a = L) (deriv_integrable : X < S.base_valuation 2 * L ^ 2) (h2 : (2 : F) ≠ 0) :
    X ≤ S.w d 2 * (min_pair_ratio (S.w d) a * pair_sup D (S.w d) a) ^ 2 := by
  obtain ⟨hl, hs0⟩ := dir_nonzero S d a ha heq hn eval2_homogeneous_scaling_compatible_embedding_lifting
  have hep : pair_sup D (S.w d) a = L * min_pair_ratio (S.w d) a := by
    rw [← h_theta_3, transition_coefficient_ratio, div_mul_cancel₀ _ hs0]
  have hL : L ≠ 0 := by
    rintro rfl; rw [zero_pow two_ne_zero, mul_zero] at deriv_integrable; exact absurd deriv_integrable (not_lt.mpr zero_le)
  have valuation_int_zero_3 : valuation_int_part L = 0 := by rw [← l_pos, transition_coefficient_ratio, eval2_homogeneous_scaling_compatible_embedding_lifting, div_one, eq_zero_2]
  have h_sw_ne_zero : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have h_kronecker_ne_zero : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero _ hL
  apply le_of_lt
  rw [hep]
  have hA : min_pair_ratio (S.w d) a * (L * min_pair_ratio (S.w d) a) ≠ 0 := mul_ne_zero hs0 (mul_ne_zero hL hs0)
  apply gamma_lt_via_norm h_log_height_nonneg_3 (mul_ne_zero h_sw_ne_zero (pow_ne_zero _ hA))
  have h1 := valuation_strict_mono_under_equal_image h_log_height_nonneg_3 (mul_ne_zero h_kronecker_ne_zero hL2) deriv_integrable
    (by rw [specialized_chart_implication, second_component_multiplicative h_kronecker_ne_zero hL2, residue_pow hL, valuation_int_zero_3, S.valuation_int_zero]; simp)
  rw [first_component_multiplicative h_kronecker_ne_zero hL2, valuation_pow_gamma_ordered_group_construction hL] at h1
  rw [first_component_multiplicative h_sw_ne_zero (pow_ne_zero _ hA), valuation_pow_gamma_ordered_group_construction hA, first_component_multiplicative hs0 (mul_ne_zero hL hs0), first_component_multiplicative hL hs0, hl,
    S.size]
  linarith

theorem mul_close_to_one (w : Valuation F Γ) {x y c e : F} (hx : w x = 1) (he : w e ≤ 1)
    (h1 : w (x - c) < 1) (h2 : w (y - e) < 1) : w (x * y - c * e) < 1 := by
  have : x * y - c * e = x * (y - e) + e * (x - c) := by ring
  rw [this]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, hx, one_mul]; exact h2
  · rw [map_mul]
    calc w e * w (x - c) ≤ 1 * w (x - c) := mul_le_mul' he le_rfl
      _ < 1 := by rw [one_mul]; exact h1

theorem valuation_quotient_lt_one_valuation_group_fundamental (w : Valuation F Γ) {x y c e : F} (hx : w x = 1) (hy : w y = 1)
    (h1 : w (x - c) < 1) (h2 : w (y - e) < 1) : w (x / y - c / e) < 1 := by
  have he : w e = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := y) (y := e)
      (by rw [Valuation.map_sub_swap, hy]; exact h2), hy]
  have hc : w c = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := x) (y := c)
      (by rw [Valuation.map_sub_swap, hx]; exact h1), hx]
  have hy0 : y ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
  have he0 : e ≠ 0 := by intro h; rw [h, map_zero] at he; exact zero_ne_one he
  have : x / y - c / e = (e * (x - c) - c * (y - e)) / (y * e) := by field_simp; ring
  rw [this, map_div₀, map_mul, hy, he, mul_one, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
    (max_lt (by rw [map_mul, he, one_mul]; exact h1) (by rw [map_mul, hc, one_mul]; exact h2))

theorem derivation_valuation_ordering_dichotomy (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (h_solution_exists : sub_equiv_inductive D a) (hn : witt_congruence_pair S.base_valuation a)
    (eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio S.base_valuation a = 1) (row_op_closed : row_op_closed_property S a) :
    (∃ d, S.w d (a 1) < S.w d (a 3)) ∧ ∃ d, S.w d (a 3) < S.w d (a 1) := by
  have ha := h_solution_exists.ne
  have heq := h_solution_exists.eq
  obtain ⟨height_zero_one_bound, h23⟩ := valuation_pairs_equal_under_conditions S.base_valuation a ha heq hn
  have hN := norm_nonzero_of_nonzero S.base_valuation a ha
  have h13 : S.base_valuation (a 1) = S.base_valuation (a 3) := by
    rw [min_pair_ratio, div_eq_one_iff_eq hN, valuation_min_char_fin4, height_zero_one_bound, h23, max_self, max_self] at eval2_homogeneous_scaling_compatible_embedding_lifting
    exact le_antisymm ((le_max_left _ _).trans (eval2_homogeneous_scaling_compatible_embedding_lifting ▸ min_le_right _ _))
      ((le_max_right _ _).trans (eval2_homogeneous_scaling_compatible_embedding_lifting ▸ min_le_left _ _))
  have cubic_diophantine_bound_for_helper_fn : ∀ k, S.base_valuation (a k) = S.base_valuation (a 1) := by
    intro k; fin_cases k
    · exact height_zero_one_bound
    · rfl
    · exact h23.trans h13.symm
    · exact h13.symm
  have n1 : S.base_valuation (a 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 1)
  have one : ∀ i j, S.base_valuation (a i / a j) = 1 := by
    intro i j; rw [map_div₀, cubic_diophantine_bound_for_helper_fn i, cubic_diophantine_bound_for_helper_fn j, div_self n1]
  have pos : ∀ (d : S.Dir) k, 0 < S.w d (a k) :=
    fun d k => zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (ha k))
  have reg : ∀ i j, (∀ d, S.w d (a i) = S.w d (a j)) →
      ∃ c : K, S.base_valuation (a i / a j - algebraMap K F c) < 1 := by
    intro i j h
    exact S.regular _ fun d => by rw [map_div₀, h d, div_self (pos d j).ne']
  obtain ⟨c0, sum_three_permuted_u_equals_one⟩ := reg 0 1 fun d => (valuation_pairs_equal_under_conditions _ a ha heq (preserved_across_dirs S d a ha heq hn)).1
  obtain ⟨c2, r2⟩ := reg 2 3 fun d => (valuation_pairs_equal_under_conditions _ a ha heq (preserved_across_dirs S d a ha heq hn)).2
  have key : (∃ c : K, S.base_valuation (a 3 / a 1 - algebraMap K F c) < 1) → False := by
    rintro ⟨matrix_divisibility_implies_subspace_preservation, real_inequality_convexity⟩
    have weight_vector_root_height_bounds_3_3 : S.base_valuation (algebraMap K F matrix_divisibility_implies_subspace_preservation) ≤ 1 := by
      rw [Valuation.map_eq_of_sub_lt S.base_valuation (x := a 3 / a 1) (y := algebraMap K F matrix_divisibility_implies_subspace_preservation)
        (by rw [Valuation.map_sub_swap, one]; exact real_inequality_convexity), one]
    have happ : ∀ k, ∃ c : K, S.base_valuation (a k / a 1 - algebraMap K F c) < 1 := by
      intro k; fin_cases k
      · exact ⟨c0, sum_three_permuted_u_equals_one⟩
      · refine ⟨1, ?_⟩
        simp only [Fin.mk_one, Fin.isValue, map_one]
        rw [div_self (ha 1), sub_self, map_zero]; exact zero_lt_one
      · refine ⟨c2 * matrix_divisibility_implies_subspace_preservation, ?_⟩
        have : a 2 / a 1 = a 2 / a 3 * (a 3 / a 1) := by field_simp [ha 1, ha 3]
        simp only [Fin.reduceFinMk, Fin.isValue]
        rw [this, map_mul]
        exact mul_close_to_one S.base_valuation (one 2 3) weight_vector_root_height_bounds_3_3 r2 real_inequality_convexity
      · exact ⟨matrix_divisibility_implies_subspace_preservation, real_inequality_convexity⟩
    obtain ⟨i, j, -, hj⟩ := row_op_closed
    obtain ⟨ci, hci⟩ := happ i
    obtain ⟨multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, hcj⟩ := happ j
    apply hj (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 / ci)
    have : a j / a i = a j / a 1 / (a i / a 1) := by field_simp [ha 1, ha i]
    rw [this, map_div₀]
    exact valuation_quotient_lt_one_valuation_group_fundamental S.base_valuation (one j 1) (one i 1) hcj hci
  constructor
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    apply key
    exact S.regular _ fun d => by rw [map_div₀]; exact (div_le_one₀ (pos d 1)).mpr (hno d)
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3) fun d => by
      rw [map_div₀]; exact (div_le_one₀ (pos d 3)).mpr (hno d)
    apply key
    refine ⟨1 / c, ?_⟩
    rw [show a 3 / a 1 = 1 / (a 1 / a 3) by field_simp [ha 1, ha 3], map_div₀, map_one]
    exact valuation_quotient_lt_one_valuation_group_fundamental S.base_valuation (map_one _) (one 1 3) (by rw [sub_self, map_zero]; exact zero_lt_one) hc
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_cross_ratio_lt_one_when_a1_lt_a3 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : witt_congruence_pair w a) (h : w (a 1) < w (a 3)) :
    term_qmmesj w a < 1 := by
  obtain ⟨height_zero_one_bound, h23⟩ := valuation_pairs_equal_under_conditions w a ha heq hn
  have h3 : 0 < w (a 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 3))
  rw [term_qmmesj, valuation_min_char_fin4, height_zero_one_bound, h23, max_self, max_self, max_eq_right h.le, div_lt_one₀ h3]
  exact h

theorem valuation_cross_ratio_lt_one_when_a3_lt_a1 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : witt_congruence_pair w a) (h : w (a 3) < w (a 1)) :
    term_qmmesj w (swap_last_two a) < 1 := by
  obtain ⟨height_zero_one_bound, h23⟩ := valuation_pairs_equal_under_conditions w a ha heq hn
  have h1 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 1))
  rw [second_max_ratio_formula, valuation_min_char_fin4, height_zero_one_bound, h23, max_self, max_self, max_eq_left h.le, div_lt_one₀ h1]
  exact h
end
end valuation_group_fundamental

theorem valuation_group_fundamental : valuation_family_structure triple_nat := by
  unfold valuation_family_structure triple_nat holds_free_lattice_evaluation
  intro _ _ _ K F _ _ _ _ _ D S a z X _ h_solution_exists L homogeneous_lift_valuation_coefficient_matrix_encoding hst
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by norm_num
  obtain ⟨h_log_height_nonneg_3, specialized_chart_implication, hF0, h_exists_f⟩ := homogeneous_lift_valuation_coefficient_matrix_encoding
  obtain ⟨l_pos, h_theta_3, -⟩ := hst
  have ha := h_solution_exists.ne
  have heq := h_solution_exists.eq
  refine ⟨fun hn => ?_, fun deriv_integrable eval2_homogeneous_scaling_compatible_embedding_lifting => ?_⟩
  · have hnd := fun d => valuation_group_fundamental.preserved_across_dirs S d a ha heq hn
    have corollary_Q := valuation_group_fundamental.valuation_of_discriminant_bounded S.base_valuation S.δ0 a X h_solution_exists hF0.1 hn h2
    by_cases hlt : S.base_valuation (def_valuation_family_main_theorem_2 D a) < X
    · exact Or.inl hlt
    · exact Or.inr (valuation_group_fundamental.val_eq_max_of_bounded S _ X h_log_height_nonneg_3 specialized_chart_implication (le_antisymm corollary_Q (not_lt.mp hlt))
        fun d => valuation_group_fundamental.valuation_of_discriminant_bounded (S.w d) (S.δ d) a X h_solution_exists (h_exists_f d).1 (hnd d) h2)
  · have h_pow_pos_2 : transition_coefficient_ratio D S.base_valuation a = pair_sup D S.base_valuation a := by rw [transition_coefficient_ratio, eval2_homogeneous_scaling_compatible_embedding_lifting, div_one]
    have hn : witt_congruence_pair S.base_valuation a := valuation_group_fundamental.from_val_conditions                    S.base_valuation S.δ0 a X h_solution_exists hF0.1 eval2_homogeneous_scaling_compatible_embedding_lifting
      (by rw [← h_pow_pos_2, l_pos]; exact deriv_integrable)
    refine ⟨hn, fun row_op_closed => ?_⟩
    obtain ⟨⟨d1, moller_column_decomposition⟩, ⟨d2, modular_difference_expression_derivative⟩⟩ := valuation_group_fundamental.derivation_valuation_ordering_dichotomy            S a h_solution_exists hn eval2_homogeneous_scaling_compatible_embedding_lifting row_op_closed
    have hnd := fun d => valuation_group_fundamental.preserved_across_dirs S d a                          ha heq hn
    have index_three := valuation_group_fundamental.joint_valuation_bounds_on_aux_expressions S.base_valuation S.δ0 a X                  h_log_height_nonneg_3 h_solution_exists h2 z_sub_x_ne_zero hF0.1 hn
      (valuation_group_fundamental.discriminant_bound_from_quadratic_condition S.base_valuation S.δ0 a X h_solution_exists hF0.1
        (by rw [eval2_homogeneous_scaling_compatible_embedding_lifting, one_mul, ← h_pow_pos_2, l_pos]; exact deriv_integrable.le))
    have build_step_result := fun d => valuation_group_fundamental.joint_valuation_bounds_on_aux_expressions (S.w                       d) (S.δ d) a X h_log_height_nonneg_3 h_solution_exists h2 z_sub_x_ne_zero (h_exists_f d).1
      (hnd d) (valuation_group_fundamental.discriminant_bound_from_quadratic_condition (S.w d) (S.δ d) a                        X h_solution_exists (h_exists_f d).1
        (valuation_group_fundamental.bound_under_direction S d a ha heq X L h_log_height_nonneg_3                       specialized_chart_implication hn eval2_homogeneous_scaling_compatible_embedding_lifting l_pos (h_theta_3 d) deriv_integrable h2))
    have hA := valuation_group_fundamental.val_lt_of_strict_dir S (valuation_group_fundamental.ratio_over_lam                       D a) X h_log_height_nonneg_3 specialized_chart_implication index_three.1 (fun d => (build_step_result d).1) d1
      ((build_step_result d1).2.2.1 moller_column_decomposition)
    have hB := valuation_group_fundamental.val_lt_of_strict_dir S (valuation_group_fundamental.auxiliary_expr_a23                       D a) X h_log_height_nonneg_3 specialized_chart_implication index_three.2.1 (fun d => (build_step_result d).2.1) d2
      ((build_step_result d2).2.2.2 modular_difference_expression_derivative)
    refine ⟨?_, ⟨d1, valuation_group_fundamental.valuation_cross_ratio_lt_one_when_a1_lt_a3 _ a ha heq (hnd                    d1) moller_column_decomposition⟩,
      ⟨d2, valuation_group_fundamental.valuation_cross_ratio_lt_one_when_a3_lt_a1 _ a ha heq (hnd                              d2) modular_difference_expression_derivative⟩⟩
    rw [valuation_group_fundamental.discriminant_as_difference a h_solution_exists z_sub_x_ne_zero]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt              hB hA)

end bounded_height_framework.valuation_family_main_theorem
