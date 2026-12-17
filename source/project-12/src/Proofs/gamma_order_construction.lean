import Proofs.diophantine_valuation_bounds

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField

namespace main_theorem_2

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem eq_mk_of_ne_zero {x : Γ} (hx : x ≠ 0) : x = mk (log_cubed_bound x) (-valuation_int_part x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, log_cubed_bound, valuation_int_part, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem real_part_mk (r : ℝ) (n : ℤ) : log_cubed_bound (mk r n) = r := by
  simp [log_cubed_bound, mk]

theorem int_part_mk (r : ℝ) (n : ℤ) : valuation_int_part (mk r n) = -n := by
  simp [valuation_int_part, mk]

theorem mk_le_mk_iff_gamma_order_cross_ratio {r r' : ℝ} {n n' : ℤ} : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

theorem mk_lt_mk_iff_gamma_order_cross_ratio {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem fin_four_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

theorem nonneg_sum_zero_implies_zero_gamma_order_cross_ratio {ι : Type} (f : ι → ℤ) (hfin : {d | f d ≠ 0}.Finite) (hsum : ∑ᶠ d, f d = 0)
    (hpos : ∀ d, 0 ≤ f d) (d0 : ι) : f d0 = 0 := by
  classical
  set s : Finset ι := hfin.toFinset ∪ {d0} with hs
  have hsub : Function.support f ⊆ ↑s := by
    intro d hd
    exact Finset.mem_union_left _ (hfin.mem_toFinset.mpr hd)
  rw [finsum_eq_sum_of_support_subset f hsub] at hsum
  have h1 := Finset.single_le_sum (fun i _ => hpos i) (show d0 ∈ s by simp [hs])
  have h2 := hpos d0
  have h3 := Finset.sum_nonneg (fun i (_ : i ∈ s) => hpos i)
  omega

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valuation_lt_implies_dir_lt (S : complex_structure_derivation_valuation_complex 2 K F D) {x y : F} (h : S.base_valuation x < S.base_valuation y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  by_cases hx : x = 0
  · subst hx
    simp only [map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  have e1 := eq_mk_of_ne_zero ((Valuation.ne_zero_iff S.base_valuation).mpr hx)
  have e2 := eq_mk_of_ne_zero ((Valuation.ne_zero_iff S.base_valuation).mpr hy)
  rw [S.valuation_int_zero] at e1 e2
  rw [e1, e2, mk_lt_mk_iff_gamma_order_cross_ratio] at h
  have ratio_bilinear_derivation_difference := eq_mk_of_ne_zero ((Valuation.ne_zero_iff (S.w d)).mpr hx)
  have bounded_rational_projection_from_linear_map := eq_mk_of_ne_zero ((Valuation.ne_zero_iff (S.w d)).mpr hy)
  rw [S.size] at ratio_bilinear_derivation_difference bounded_rational_projection_from_linear_map
  rw [ratio_bilinear_derivation_difference, bounded_rational_projection_from_linear_map, mk_lt_mk_iff_gamma_order_cross_ratio]
  rcases h with h | ⟨_, h⟩
  · exact Or.inl h
  · simp at h

theorem dir_val_le_val_implies_int_part_nonneg (S : complex_structure_derivation_valuation_complex 2 K F D) {g : F} (hg : g ≠ 0) (d : S.Dir)
    (h : S.w d g ≤ S.base_valuation g) : 0 ≤ valuation_int_part (S.w d g) := by
  have e1 := eq_mk_of_ne_zero ((Valuation.ne_zero_iff S.base_valuation).mpr hg)
  rw [S.valuation_int_zero] at e1
  have ratio_bilinear_derivation_difference := eq_mk_of_ne_zero ((Valuation.ne_zero_iff (S.w d)).mpr hg)
  rw [S.size] at ratio_bilinear_derivation_difference
  rw [ratio_bilinear_derivation_difference, e1, mk_le_mk_iff_gamma_order_cross_ratio] at h
  rcases h with h | ⟨_, h⟩
  · exact absurd h (lt_irrefl _)
  · omega

theorem int_part_zero_implies_dir_eq_val (S : complex_structure_derivation_valuation_complex 2 K F D) {g : F} (hg : g ≠ 0) (d : S.Dir) (h : valuation_int_part (S.w d g) = 0) :
    S.w d g = S.base_valuation g := by
  have e1 := eq_mk_of_ne_zero ((Valuation.ne_zero_iff S.base_valuation).mpr hg)
  rw [S.valuation_int_zero] at e1
  have ratio_bilinear_derivation_difference := eq_mk_of_ne_zero ((Valuation.ne_zero_iff (S.w d)).mpr hg)
  rw [S.size] at ratio_bilinear_derivation_difference
  rw [ratio_bilinear_derivation_difference, h]
  exact e1.symm

def max_val_first_pair (w : Valuation F Γ) (a : Fin 4 → F) : Γ := max (w (a 0)) (w (a 1))

def max_val_second_pair (w : Valuation F Γ) (a : Fin 4 → F) : Γ := max (w (a 2)) (w (a 3))

def s_x_pow_two_eq_t_pow_n (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) : Γ :=
  Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)

def cross_ratio_gamma_order_cross_ratio (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : F := pairwise_wronskian D a i j / (a i * a j)

theorem valuation_min_char_fin4 (w : Valuation F Γ) (a : Fin 4 → F) : norm_sup w a = max (max_val_first_pair w a) (max_val_second_pair w a) := by
  unfold norm_sup max_val_first_pair max_val_second_pair
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem disc_four_eq_ratio (w : Valuation F Γ) (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) :
    transition_coefficient_ratio D w a = s_x_pow_two_eq_t_pow_n D w a / (max_val_first_pair w a * max_val_second_pair w a) := by
  have h1 : max_val_first_pair w a ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).mpr (h 0)) (le_max_left _ _))
  have h2 : max_val_second_pair w a ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).mpr (h 2)) (le_max_left _ _))
  have hN : max (max_val_first_pair w a) (max_val_second_pair w a) ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr h1) (le_max_left _ _))
  have hn : min (max_val_first_pair w a) (max_val_second_pair w a) ≠ 0 := by
    rcases min_choice (max_val_first_pair w a) (max_val_second_pair w a) with e | e <;> rw [e] <;> assumption
  show s_x_pow_two_eq_t_pow_n D w a / norm_sup w a ^ 2 / (min (max_val_first_pair w a) (max_val_second_pair w a) / norm_sup w a) = _
  rw [valuation_min_char_fin4, ← max_mul_min (max_val_first_pair w a) (max_val_second_pair w a)]
  field_simp

theorem disc_two_pos (w : Valuation F Γ) {a : Fin 4 → F} (hs : sub_equiv_inductive D a) : 0 < s_x_pow_two_eq_t_pow_n D w a :=
  lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide)))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (0, 1)))

theorem cross_val_bound (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (pairwise_wronskian D a i j) ≤ s_x_pow_two_eq_t_pow_n D w a :=
  Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem cross_diag_zero (a : Fin 4 → F) (i : Fin 4) : pairwise_wronskian D a i i = 0 := by
  simp only [pairwise_wronskian]; ring

theorem cross_antisym (a : Fin 4 → F) (i j : Fin 4) : pairwise_wronskian D a j i = -pairwise_wronskian D a i j := by
  simp only [pairwise_wronskian]; ring

theorem cross_expansion (a : Fin 4 → F) (i j k : Fin 4) :
    a k * pairwise_wronskian D a i j = a i * pairwise_wronskian D a k j - a j * pairwise_wronskian D a k i := by
  simp only [pairwise_wronskian]; ring

theorem pair_diff_identity (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) (i j k l : Fin 4) :
    cross_ratio_gamma_order_cross_ratio D a k l - cross_ratio_gamma_order_cross_ratio D a i j = cross_ratio_gamma_order_cross_ratio D a j l - cross_ratio_gamma_order_cross_ratio D a i k := by
  unfold cross_ratio_gamma_order_cross_ratio pairwise_wronskian
  have := h i; have := h j; have := h k; have := h l
  field_simp
  ring

theorem eighth_power_deriv_consequence [CharZero F] {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D he
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at h
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ z_sub_x_ne_zero
  linear_combination h

theorem cross_identity_one {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 2 ^ 7 * b 1 * pairwise_wronskian D b 2 3 - b 0 ^ 7 * b 3 * pairwise_wronskian D b 0 1 = diff_eighth_powers b * pairwise_wronskian D b 1 3 := by
  unfold diff_eighth_powers pairwise_wronskian
  linear_combination (-(b 1 * D (b 3))) * he + (b 1 * b 3) * hD

theorem cross_identity_two {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 3 ^ 7 * b 0 * pairwise_wronskian D b 2 3 - b 1 ^ 7 * b 2 * pairwise_wronskian D b 0 1 = diff_eighth_powers b * pairwise_wronskian D b 0 2 := by
  unfold diff_eighth_powers pairwise_wronskian
  linear_combination (-(b 0 * D (b 2))) * he + (b 0 * b 2) * hD

end main_theorem_2

namespace main_theorem_2

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem frac_ineq_equiv {x m T N : Γ} (hN : 0 < N) : x / N ^ 2 < m / N * (T / N ^ 2) ↔ N * x < m * T := by
  rw [div_mul_div_comm, div_lt_div_iff₀ (pow_pos hN 2) (mul_pos hN (pow_pos hN 2))]
  rw [show x * (N * N ^ 2) = (N * x) * N ^ 2 by ac_rfl]
  exact mul_lt_mul_iff_of_pos_right (pow_pos hN 2)

theorem val_eighth_power_collapse (w : Valuation F Γ) {x y : F} {N : Γ} (hmax : max (w x) (w y) = N)
    (h : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hmax ▸ le_max_left _ _
  have hy : w y ≤ N := hmax ▸ le_max_right _ _
  rcases max_choice (w x) (w y) with e | e
  · have h_alpha_coord_eq : w x = N := e ▸ hmax
    refine ⟨h_alpha_coord_eq, ?_⟩
    by_contra kernel_nonzero_3
    have hlt : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, h_alpha_coord_eq]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hy kernel_nonzero_3) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hlt, map_pow, h_alpha_coord_eq] at h
    exact lt_irrefl _ h
  · have h_10 : w y = N := e ▸ hmax
    refine ⟨?_, h_10⟩
    by_contra kernel_nonzero_3
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, h_10]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hx kernel_nonzero_3) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hlt, map_pow, h_10] at h
    exact lt_irrefl _ h

theorem norm_shift_invariant (w : Valuation F Γ) (a : Fin 4 → F) : norm_sup w (swap_last_two a) = norm_sup w a := by
  rw [valuation_min_char_fin4, valuation_min_char_fin4, max_comm]
  rfl

theorem as_composition (a : Fin 4 → F) : swap_last_two a = fun i => a (i + 2) := by
  funext i
  rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> rfl

theorem disc_two_shift_invariant (w : Valuation F Γ) (a : Fin 4 → F) : s_x_pow_two_eq_t_pow_n D w (swap_last_two a) = s_x_pow_two_eq_t_pow_n D w a := by
  have e : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  unfold s_x_pow_two_eq_t_pow_n
  rw [as_composition]
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · apply Finset.sup_le
    intro q _
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D (fun i => a (i + 2)) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
    have h2 : pairwise_wronskian D (fun i => a (i + 2)) (q.1 + 2) (q.2 + 2) = pairwise_wronskian D a q.1 q.2 := by
      simp only [pairwise_wronskian, e]
    rw [h2] at this
    exact this

theorem sup_icIci_family [CharZero F] (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F}
    (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (kernel_nonzero_3 : ∀ i, b i ≠ 0) (hT : 0 < s_x_pow_two_eq_t_pow_n D w b)
    (hR : def_valuation_family_main_theorem_9 D w δ b) :
    max_val_second_pair w b * w (pairwise_wronskian D b 0 1) < max_val_first_pair w b * s_x_pow_two_eq_t_pow_n D w b ∧ max_val_first_pair w b * w (pairwise_wronskian D b 2 3) < max_val_second_pair w b * s_x_pow_two_eq_t_pow_n D w b ∧
    w (pairwise_wronskian D b 0 1) < s_x_pow_two_eq_t_pow_n D w b ∧ w (pairwise_wronskian D b 2 3) < s_x_pow_two_eq_t_pow_n D w b := by
  have hx : ∀ i, 0 < w (b i) := fun i => (Valuation.pos_iff w).mpr (kernel_nonzero_3 i)
  have hm1 : 0 < max_val_first_pair w b := lt_of_lt_of_le (hx 0) (le_max_left _ _)
  have hNe : norm_sup w b = max (max_val_first_pair w b) (max_val_second_pair w b) := valuation_min_char_fin4 w b
  have hN : 0 < norm_sup w b := by rw [hNe]; exact lt_of_lt_of_le hm1 (le_max_left _ _)
  have neg_one_mem_n : max_val_first_pair w b ≤ norm_sup w b := hNe ▸ le_max_left _ _
  have double_poly_le_norm : max_val_second_pair w b ≤ norm_sup w b := hNe ▸ le_max_right _ _
  unfold def_valuation_family_main_theorem_9 at hR
  split_ifs at hR with hem
  · have hr1_witness : max_val_first_pair w b < norm_sup w b := by
      have h := hem
      unfold term_qmmesj at h
      rw [div_lt_iff₀ hN, one_mul] at h
      exact h
    have h1 : norm_sup w b * w (pairwise_wronskian D b 0 1) < max_val_first_pair w b * s_x_pow_two_eq_t_pow_n D w b := by
      have h := hR.1
      unfold def_valuation_family_main_theorem_6 term_qmmesj pair_sup at h
      exact (frac_ineq_equiv hN).mp h
    have exponential_inverse_for_level_two : max_val_second_pair w b = norm_sup w b := by
      rcases lt_max_iff.mp (hNe ▸ hr1_witness) with h | h
      · exact absurd h (lt_irrefl _)
      · rw [hNe, max_eq_right h.le]
    have valuation_subring_matrix_transfer : w (pairwise_wronskian D b 0 1) < s_x_pow_two_eq_t_pow_n D w b :=
      (mul_lt_mul_iff_of_pos_left hN).mp (h1.trans_le (mul_le_mul' neg_one_mem_n le_rfl))
    have hbe : w (diff_eighth_powers b) ≤ max_val_first_pair w b ^ 8 := by
      unfold diff_eighth_powers
      refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_pow]
      · exact pow_le_pow_left' (le_max_left _ _) 8
      · exact pow_le_pow_left' (le_max_right _ _) 8
    have iterate_grow_bound : max_val_first_pair w b ^ 8 < norm_sup w b ^ 8 := pow_lt_pow_left₀ hr1_witness zero_le (by norm_num)
    have h_hecke_relation_exists := val_eighth_power_collapse w (x := b 2) (y := b 3) (N := norm_sup w b) exponential_inverse_for_level_two (by
      rw [show b 2 ^ 8 - b 3 ^ 8 = diff_eighth_powers b by unfold diff_eighth_powers; linear_combination -he]
      exact hbe.trans_lt iterate_grow_bound)
    have hD := eighth_power_deriv_consequence (D := D) he
    have hB : norm_sup w b ^ 7 * (max_val_first_pair w b * w (pairwise_wronskian D b 2 3)) ≤ max_val_first_pair w b ^ 8 * s_x_pow_two_eq_t_pow_n D w b := by
      have aeval_homogeneous_scaling_span_integrality_transcendence : max_val_first_pair w b ^ 7 * (norm_sup w b * w (pairwise_wronskian D b 0 1)) < max_val_first_pair w b ^ 8 * s_x_pow_two_eq_t_pow_n D w b := by
        rw [show max_val_first_pair w b ^ 8 * s_x_pow_two_eq_t_pow_n D w b = max_val_first_pair w b ^ 7 * (max_val_first_pair w b * s_x_pow_two_eq_t_pow_n D w b) by
          rw [pow_succ, mul_assoc]]
        exact mul_lt_mul_of_pos_left h1 (pow_pos hm1 7)
      by_cases hk : w (b 0) ≤ w (b 1)
      · have hx1 : w (b 1) = max_val_first_pair w b := (max_eq_right hk).symm
        have e := cross_identity_one he hD
        have boolean_component_weight := w.map_add (b 0 ^ 7 * b 3 * pairwise_wronskian D b 0 1) (diff_eighth_powers b * pairwise_wronskian D b 1 3)
        rw [← eq_add_of_sub_eq' e] at boolean_component_weight
        simp only [map_mul, map_pow, h_hecke_relation_exists.1, h_hecke_relation_exists.2, hx1] at boolean_component_weight
        rw [show norm_sup w b ^ 7 * (max_val_first_pair w b * w (pairwise_wronskian D b 2 3)) =
          norm_sup w b ^ 7 * max_val_first_pair w b * w (pairwise_wronskian D b 2 3) from (mul_assoc _ _ _).symm]
        refine boolean_component_weight.trans (max_le ?_ ?_)
        · refine le_trans ?_ aeval_homogeneous_scaling_span_integrality_transcendence.le
          rw [show max_val_first_pair w b ^ 7 * (norm_sup w b * w (pairwise_wronskian D b 0 1)) =
            max_val_first_pair w b ^ 7 * norm_sup w b * w (pairwise_wronskian D b 0 1) from (mul_assoc _ _ _).symm]
          exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (le_max_left _ _) 7) le_rfl) le_rfl
        · exact mul_le_mul' hbe (cross_val_bound w b 1 3)
      · have hx0 : w (b 0) = max_val_first_pair w b := (max_eq_left (le_of_not_ge hk)).symm
        have e := cross_identity_two he hD
        have boolean_component_weight := w.map_add (b 1 ^ 7 * b 2 * pairwise_wronskian D b 0 1) (diff_eighth_powers b * pairwise_wronskian D b 0 2)
        rw [← eq_add_of_sub_eq' e] at boolean_component_weight
        simp only [map_mul, map_pow, h_hecke_relation_exists.1, h_hecke_relation_exists.2, hx0] at boolean_component_weight
        rw [show norm_sup w b ^ 7 * (max_val_first_pair w b * w (pairwise_wronskian D b 2 3)) =
          norm_sup w b ^ 7 * max_val_first_pair w b * w (pairwise_wronskian D b 2 3) from (mul_assoc _ _ _).symm]
        refine boolean_component_weight.trans (max_le ?_ ?_)
        · refine le_trans ?_ aeval_homogeneous_scaling_span_integrality_transcendence.le
          rw [show max_val_first_pair w b ^ 7 * (norm_sup w b * w (pairwise_wronskian D b 0 1)) =
            max_val_first_pair w b ^ 7 * norm_sup w b * w (pairwise_wronskian D b 0 1) from (mul_assoc _ _ _).symm]
          exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (le_max_right _ _) 7) le_rfl) le_rfl
        · exact mul_le_mul' hbe (cross_val_bound w b 0 2)
    have field_extension_transfer : 0 < norm_sup w b ^ 7 := pow_pos hN 7
    have h_iterate_bound_3 : max_val_first_pair w b ^ 7 < norm_sup w b ^ 7 := pow_lt_pow_left₀ hr1_witness zero_le (by norm_num)
    have lie_adjoint_and_bilinear_forms : w (pairwise_wronskian D b 2 3) < s_x_pow_two_eq_t_pow_n D w b := by
      have h2 : norm_sup w b ^ 7 * (max_val_first_pair w b * w (pairwise_wronskian D b 2 3)) < norm_sup w b ^ 7 * (max_val_first_pair w b * s_x_pow_two_eq_t_pow_n D w b) := by
        refine hB.trans_lt ?_
        rw [show max_val_first_pair w b ^ 8 * s_x_pow_two_eq_t_pow_n D w b = max_val_first_pair w b ^ 7 * (max_val_first_pair w b * s_x_pow_two_eq_t_pow_n D w b) by
          rw [pow_succ, mul_assoc]]
        exact mul_lt_mul_of_pos_right h_iterate_bound_3 (mul_pos hm1 hT)
      exact (mul_lt_mul_iff_of_pos_left hm1).mp ((mul_lt_mul_iff_of_pos_left field_extension_transfer).mp h2)
    have A2 : max_val_first_pair w b * w (pairwise_wronskian D b 2 3) < max_val_second_pair w b * s_x_pow_two_eq_t_pow_n D w b := by
      rw [exponential_inverse_for_level_two]
      have h2 : norm_sup w b ^ 7 * (max_val_first_pair w b * w (pairwise_wronskian D b 2 3)) < norm_sup w b ^ 7 * (norm_sup w b * s_x_pow_two_eq_t_pow_n D w b) := by
        refine hB.trans_lt ?_
        rw [show norm_sup w b ^ 7 * (norm_sup w b * s_x_pow_two_eq_t_pow_n D w b) = norm_sup w b ^ 8 * s_x_pow_two_eq_t_pow_n D w b by
          rw [pow_succ (norm_sup w b) 7, mul_assoc]]
        exact mul_lt_mul_of_pos_right iterate_grow_bound hT
      exact (mul_lt_mul_iff_of_pos_left field_extension_transfer).mp h2
    exact ⟨by rw [exponential_inverse_for_level_two]; exact h1, A2, valuation_subring_matrix_transfer, lie_adjoint_and_bilinear_forms⟩
  · have elem_max_eq_norm_sup : max_val_first_pair w b = norm_sup w b := by
      refine le_antisymm neg_one_mem_n ?_
      have h := not_lt.mp hem
      unfold term_qmmesj at h
      rw [le_div_iff₀ hN, one_mul] at h
      exact h
    have h_double_poly_eq_norm : max_val_second_pair w b = norm_sup w b := by
      have h := hR.1
      unfold term_qmmesj at h
      rw [norm_shift_invariant] at h
      exact (div_eq_one_iff_eq hN.ne').mp h
    have hnn : max (w (pairwise_wronskian D b 0 1)) (w (pairwise_wronskian D b 2 3)) < s_x_pow_two_eq_t_pow_n D w b := by
      have h := hR.2.2.1
      unfold cross_pair_norm pair_sup at h
      exact (div_lt_div_iff_of_pos_right (pow_pos hN 2)).mp h
    have valuation_subring_matrix_transfer := lt_of_le_of_lt (le_max_left _ _) hnn
    have lie_adjoint_and_bilinear_forms := lt_of_le_of_lt (le_max_right _ _) hnn
    rw [elem_max_eq_norm_sup, h_double_poly_eq_norm]
    exact ⟨mul_lt_mul_of_pos_left valuation_subring_matrix_transfer hN, mul_lt_mul_of_pos_left lie_adjoint_and_bilinear_forms hN, valuation_subring_matrix_transfer, lie_adjoint_and_bilinear_forms⟩

theorem key_bound [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} (hs : sub_equiv_inductive D a)
    (s : Bool) (hR : def_valuation_family_main_theorem_9 D w δ (conditional_swap s a)) :
    max_val_second_pair w a * w (pairwise_wronskian D a 0 1) < max_val_first_pair w a * s_x_pow_two_eq_t_pow_n D w a ∧ max_val_first_pair w a * w (pairwise_wronskian D a 2 3) < max_val_second_pair w a * s_x_pow_two_eq_t_pow_n D w a ∧
    w (pairwise_wronskian D a 0 1) < s_x_pow_two_eq_t_pow_n D w a ∧ w (pairwise_wronskian D a 2 3) < s_x_pow_two_eq_t_pow_n D w a := by
  cases s
  · exact sup_icIci_family w δ hs.eq hs.ne (disc_two_pos w hs) hR
  · have he : swap_last_two a 0 ^ 8 + swap_last_two a 3 ^ 8 = swap_last_two a 1 ^ 8 + swap_last_two a 2 ^ 8 := by
      show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
      linear_combination -hs.eq
    have kernel_nonzero_3 : ∀ i, swap_last_two a i ≠ 0 := by
      intro i
      rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> exact hs.ne _
    have hT : 0 < s_x_pow_two_eq_t_pow_n D w (swap_last_two a) := by rw [disc_two_shift_invariant]; exact disc_two_pos w hs
    have h := sup_icIci_family w δ he kernel_nonzero_3 hT hR
    rw [disc_two_shift_invariant] at h
    exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

end main_theorem_2

namespace main_theorem_2

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem first_pair_valuation_le_max (w : Valuation F Γ) (a : Fin 4 → F) {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    w (a i) ≤ max_val_first_pair w a := by
  rcases hi with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem second_pair_valuation_le_min (w : Valuation F Γ) (a : Fin 4 → F) {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    w (a i) ≤ max_val_second_pair w a := by
  rcases hi with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem cross_pair_valuation_symmetric (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    w (pairwise_wronskian D a j i) = w (pairwise_wronskian D a i j) := by
  rw [cross_antisym a i j, Valuation.map_neg]

theorem cross_pair_eq_max_diff_under_inequalities (w : Valuation F Γ) {a : Fin 4 → F} (kernel_nonzero_3 : ∀ i, a i ≠ 0) (hT : 0 < s_x_pow_two_eq_t_pow_n D w a)
    (A1 : max_val_second_pair w a * w (pairwise_wronskian D a 0 1) < max_val_first_pair w a * s_x_pow_two_eq_t_pow_n D w a)
    (A2 : max_val_first_pair w a * w (pairwise_wronskian D a 2 3) < max_val_second_pair w a * s_x_pow_two_eq_t_pow_n D w a)
    (valuation_subring_matrix_transfer : w (pairwise_wronskian D a 0 1) < s_x_pow_two_eq_t_pow_n D w a) (lie_adjoint_and_bilinear_forms : w (pairwise_wronskian D a 2 3) < s_x_pow_two_eq_t_pow_n D w a)
    (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) (hxk : w (a k) = max_val_first_pair w a)
    (hxl : w (a l) = max_val_second_pair w a) : s_x_pow_two_eq_t_pow_n D w a = w (pairwise_wronskian D a k l) := by
  have hm1 : 0 < max_val_first_pair w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (kernel_nonzero_3 0)) (le_max_left _ _)
  have exponential_inverse_for_level_two : 0 < max_val_second_pair w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (kernel_nonzero_3 2)) (le_max_left _ _)
  have hp1 : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
      w (pairwise_wronskian D a i j) ≤ w (pairwise_wronskian D a 0 1) := by
    rintro i j (rfl | rfl) (rfl | rfl)
    · simp [cross_diag_zero]
    · exact le_rfl
    · rw [cross_pair_valuation_symmetric w a 0 1]
    · simp [cross_diag_zero]
  have hp2 : ∀ i j : Fin 4, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) →
      w (pairwise_wronskian D a i j) ≤ w (pairwise_wronskian D a 2 3) := by
    rintro i j (rfl | rfl) (rfl | rfl)
    · simp [cross_diag_zero]
    · exact le_rfl
    · rw [cross_pair_valuation_symmetric w a 2 3]
    · simp [cross_diag_zero]
  have hc : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      w (pairwise_wronskian D a i j) ≤ w (pairwise_wronskian D a k l) ∨ w (pairwise_wronskian D a i j) < s_x_pow_two_eq_t_pow_n D w a := by
    intro i j hi hj
    have s1 : max_val_first_pair w a * w (pairwise_wronskian D a i j) ≤ max_val_first_pair w a * w (pairwise_wronskian D a k j) ∨
        max_val_first_pair w a * w (pairwise_wronskian D a i j) ≤ max_val_second_pair w a * w (pairwise_wronskian D a 0 1) := by
      have boolean_component_weight := w.map_sub (a i * pairwise_wronskian D a k j) (a j * pairwise_wronskian D a k i)
      rw [← cross_expansion a i j k, map_mul, map_mul, map_mul, hxk] at boolean_component_weight
      rcases le_max_iff.mp boolean_component_weight with h | h
      · exact Or.inl (h.trans (mul_le_mul' (first_pair_valuation_le_max w a hi) le_rfl))
      · exact Or.inr (h.trans (mul_le_mul' (second_pair_valuation_le_min w a hj) (hp1 k i hk hi)))
    have s2 : max_val_second_pair w a * w (pairwise_wronskian D a k j) ≤ max_val_first_pair w a * w (pairwise_wronskian D a 2 3) ∨
        max_val_second_pair w a * w (pairwise_wronskian D a k j) ≤ max_val_second_pair w a * w (pairwise_wronskian D a k l) := by
      have boolean_component_weight := w.map_sub (a k * pairwise_wronskian D a l j) (a j * pairwise_wronskian D a l k)
      rw [← cross_expansion a k j l, map_mul, map_mul, map_mul, hxl, hxk] at boolean_component_weight
      rcases le_max_iff.mp boolean_component_weight with h | h
      · exact Or.inl (h.trans (mul_le_mul' le_rfl (hp2 l j hl hj)))
      · refine Or.inr (h.trans (mul_le_mul' (second_pair_valuation_le_min w a hj) ?_))
        rw [cross_pair_valuation_symmetric w a k l]
    rcases s1 with s1 | s1
    · rcases s2 with s2 | s2
      · right
        have h3 : w (pairwise_wronskian D a k j) < s_x_pow_two_eq_t_pow_n D w a :=
          (mul_lt_mul_iff_of_pos_left exponential_inverse_for_level_two).mp (s2.trans_lt A2)
        exact (mul_lt_mul_iff_of_pos_left hm1).mp
          (s1.trans_lt (mul_lt_mul_of_pos_left h3 hm1))
      · left
        have h3 : w (pairwise_wronskian D a k j) ≤ w (pairwise_wronskian D a k l) := le_of_mul_le_mul_left s2 exponential_inverse_for_level_two
        exact le_of_mul_le_mul_left (s1.trans (mul_le_mul' le_rfl h3)) hm1
    · right
      exact (mul_lt_mul_iff_of_pos_left hm1).mp (s1.trans_lt A1)
  have hc' : ∀ i j : Fin 4, (j = 0 ∨ j = 1) → (i = 2 ∨ i = 3) →
      w (pairwise_wronskian D a i j) ≤ w (pairwise_wronskian D a k l) ∨ w (pairwise_wronskian D a i j) < s_x_pow_two_eq_t_pow_n D w a := by
    intro i j hj hi
    rw [cross_pair_valuation_symmetric w a j i]
    exact hc j i hj hi
  have cubic_diophantine_bound_for_helper_fn : ∀ i j : Fin 4, w (pairwise_wronskian D a i j) ≤ w (pairwise_wronskian D a k l) ∨ w (pairwise_wronskian D a i j) < s_x_pow_two_eq_t_pow_n D w a := by
    intro i j
    rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> rcases fin_four_cases j with rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl (by rw [cross_diag_zero, map_zero]; exact zero_le)
      | exact Or.inr valuation_subring_matrix_transfer
      | exact Or.inr (by rw [cross_pair_valuation_symmetric w a 0 1]; exact valuation_subring_matrix_transfer)
      | exact Or.inr lie_adjoint_and_bilinear_forms
      | exact Or.inr (by rw [cross_pair_valuation_symmetric w a 2 3]; exact lie_adjoint_and_bilinear_forms)
      | exact hc _ _ (by decide) (by decide)
      | exact hc' _ _ (by decide) (by decide)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))
  have hq' : s_x_pow_two_eq_t_pow_n D w a = w (pairwise_wronskian D a q.1 q.2) := hq
  refine le_antisymm ?_ (cross_val_bound w a k l)
  rcases cubic_diophantine_bound_for_helper_fn q.1 q.2 with h | h
  · rw [hq']; exact h
  · rw [← hq'] at h; exact absurd h (lt_irrefl _)

theorem eq_cross_pair_valuation (w : Valuation F Γ) {a : Fin 4 → F} (hs : sub_equiv_inductive D a)
    (A1 : max_val_second_pair w a * w (pairwise_wronskian D a 0 1) < max_val_first_pair w a * s_x_pow_two_eq_t_pow_n D w a)
    (A2 : max_val_first_pair w a * w (pairwise_wronskian D a 2 3) < max_val_second_pair w a * s_x_pow_two_eq_t_pow_n D w a)
    (valuation_subring_matrix_transfer : w (pairwise_wronskian D a 0 1) < s_x_pow_two_eq_t_pow_n D w a) (lie_adjoint_and_bilinear_forms : w (pairwise_wronskian D a 2 3) < s_x_pow_two_eq_t_pow_n D w a)
    (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) (hxk : w (a k) = max_val_first_pair w a)
    (hxl : w (a l) = max_val_second_pair w a) : transition_coefficient_ratio D w a = w (cross_ratio_gamma_order_cross_ratio D a k l) := by
  rw [disc_four_eq_ratio w a hs.ne, cross_ratio_gamma_order_cross_ratio, Valuation.map_div, map_mul, hxk, hxl,
    cross_pair_eq_max_diff_under_inequalities w hs.ne (disc_two_pos w hs) A1 A2 valuation_subring_matrix_transfer lie_adjoint_and_bilinear_forms k l hk hl hxk hxl]

def ceil_t_pow (w : Valuation F Γ) (a : Fin 4 → F) : Fin 4 := if w (a 0) ≤ w (a 1) then 1 else 0

def argmin_second_pair (w : Valuation F Γ) (a : Fin 4 → F) : Fin 4 := if w (a 2) ≤ w (a 3) then 3 else 2

theorem argmax_first_pair_correct (w : Valuation F Γ) (a : Fin 4 → F) :
    (ceil_t_pow w a = 0 ∨ ceil_t_pow w a = 1) ∧ w (a (ceil_t_pow w a)) = max_val_first_pair w a := by
  unfold ceil_t_pow max_val_first_pair
  split_ifs with h
  · exact ⟨Or.inr rfl, (max_eq_right h).symm⟩
  · exact ⟨Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm⟩

theorem argmin_second_pair_correct (w : Valuation F Γ) (a : Fin 4 → F) :
    (argmin_second_pair w a = 2 ∨ argmin_second_pair w a = 3) ∧ w (a (argmin_second_pair w a)) = max_val_second_pair w a := by
  unfold argmin_second_pair max_val_second_pair
  split_ifs with h
  · exact ⟨Or.inr rfl, (max_eq_right h).symm⟩
  · exact ⟨Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm⟩

theorem cross_pair_nonzero {a : Fin 4 → F} (hs : sub_equiv_inductive D a) {k l : Fin 4} (hk : k = 0 ∨ k = 1)
    (hl : l = 2 ∨ l = 3) : cross_ratio_gamma_order_cross_ratio D a k l ≠ 0 := by
  have exists_compatible_beta : k ≠ l := by
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> decide
  exact div_ne_zero (hs.coprime_quadruple_derivative_nonzero k l exists_compatible_beta) (mul_ne_zero (hs.ne k) (hs.ne l))

theorem same_pair_lt_cross_pair_valuation (w : Valuation F Γ) {a : Fin 4 → F} (hs : sub_equiv_inductive D a)
    (A1 : max_val_second_pair w a * w (pairwise_wronskian D a 0 1) < max_val_first_pair w a * s_x_pow_two_eq_t_pow_n D w a)
    (A2 : max_val_first_pair w a * w (pairwise_wronskian D a 2 3) < max_val_second_pair w a * s_x_pow_two_eq_t_pow_n D w a)
    (valuation_subring_matrix_transfer : w (pairwise_wronskian D a 0 1) < s_x_pow_two_eq_t_pow_n D w a) (lie_adjoint_and_bilinear_forms : w (pairwise_wronskian D a 2 3) < s_x_pow_two_eq_t_pow_n D w a)
    (drop_first_var_aeval product_le_c_m_sq_both_le_m relative_measure_of_cell_submodule : Fin 4) (transition_matrix_existence : drop_first_var_aeval = 0 ∨ drop_first_var_aeval = 1) (from_membership : product_le_c_m_sq_both_le_m = 0 ∨ product_le_c_m_sq_both_le_m = 1) (h_last_bound : relative_measure_of_cell_submodule = 2 ∨ relative_measure_of_cell_submodule = 3)
    (hx0 : w (a drop_first_var_aeval) = max_val_first_pair w a) (hx1 : w (a product_le_c_m_sq_both_le_m) = max_val_first_pair w a) (hxl : w (a relative_measure_of_cell_submodule) = max_val_second_pair w a) :
    w (cross_ratio_gamma_order_cross_ratio D a drop_first_var_aeval product_le_c_m_sq_both_le_m) < w (cross_ratio_gamma_order_cross_ratio D a drop_first_var_aeval relative_measure_of_cell_submodule) := by
  have hpos : 0 < w (cross_ratio_gamma_order_cross_ratio D a drop_first_var_aeval relative_measure_of_cell_submodule) := (Valuation.pos_iff w).mpr (cross_pair_nonzero hs transition_matrix_existence h_last_bound)
  have hm1 : 0 < max_val_first_pair w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 0)) (le_max_left _ _)
  have exponential_inverse_for_level_two : 0 < max_val_second_pair w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 2)) (le_max_left _ _)
  have hr : w (cross_ratio_gamma_order_cross_ratio D a drop_first_var_aeval relative_measure_of_cell_submodule) = s_x_pow_two_eq_t_pow_n D w a / (max_val_first_pair w a * max_val_second_pair w a) := by
    rw [← eq_cross_pair_valuation w hs A1 A2 valuation_subring_matrix_transfer lie_adjoint_and_bilinear_forms drop_first_var_aeval relative_measure_of_cell_submodule transition_matrix_existence h_last_bound hx0 hxl, disc_four_eq_ratio w a hs.ne]
  have log_bound : w (pairwise_wronskian D a 0 1) / (max_val_first_pair w a * max_val_first_pair w a) < s_x_pow_two_eq_t_pow_n D w a / (max_val_first_pair w a * max_val_second_pair w a) := by
    rw [div_lt_div_iff₀ (mul_pos hm1 hm1) (mul_pos hm1 exponential_inverse_for_level_two)]
    have h := mul_lt_mul_of_pos_left A1 hm1
    calc w (pairwise_wronskian D a 0 1) * (max_val_first_pair w a * max_val_second_pair w a) = max_val_first_pair w a * (max_val_second_pair w a * w (pairwise_wronskian D a 0 1)) := by ac_rfl
      _ < max_val_first_pair w a * (max_val_first_pair w a * s_x_pow_two_eq_t_pow_n D w a) := h
      _ = s_x_pow_two_eq_t_pow_n D w a * (max_val_first_pair w a * max_val_first_pair w a) := by ac_rfl
  rcases transition_matrix_existence with rfl | rfl <;> rcases from_membership with rfl | rfl
  · simp only [cross_ratio_gamma_order_cross_ratio, cross_diag_zero, zero_div, map_zero]; exact hpos
  · rw [cross_ratio_gamma_order_cross_ratio, Valuation.map_div, map_mul, hx0, hx1, hr]; exact log_bound
  · rw [cross_ratio_gamma_order_cross_ratio, Valuation.map_div, map_mul, hx0, hx1, hr, cross_pair_valuation_symmetric w a 0 1]; exact log_bound
  · simp only [cross_ratio_gamma_order_cross_ratio, cross_diag_zero, zero_div, map_zero]; exact hpos

theorem alt_same_pair_lt_cross_pair_valuation (w : Valuation F Γ) {a : Fin 4 → F} (hs : sub_equiv_inductive D a)
    (A1 : max_val_second_pair w a * w (pairwise_wronskian D a 0 1) < max_val_first_pair w a * s_x_pow_two_eq_t_pow_n D w a)
    (A2 : max_val_first_pair w a * w (pairwise_wronskian D a 2 3) < max_val_second_pair w a * s_x_pow_two_eq_t_pow_n D w a)
    (valuation_subring_matrix_transfer : w (pairwise_wronskian D a 0 1) < s_x_pow_two_eq_t_pow_n D w a) (lie_adjoint_and_bilinear_forms : w (pairwise_wronskian D a 2 3) < s_x_pow_two_eq_t_pow_n D w a)
    (drop_first_var_aeval relative_measure_of_cell_submodule l1 : Fin 4) (transition_matrix_existence : drop_first_var_aeval = 0 ∨ drop_first_var_aeval = 1) (h_last_bound : relative_measure_of_cell_submodule = 2 ∨ relative_measure_of_cell_submodule = 3) (l_ne_one : l1 = 2 ∨ l1 = 3)
    (hx0 : w (a drop_first_var_aeval) = max_val_first_pair w a) (hy0 : w (a relative_measure_of_cell_submodule) = max_val_second_pair w a) (hy1 : w (a l1) = max_val_second_pair w a) :
    w (cross_ratio_gamma_order_cross_ratio D a relative_measure_of_cell_submodule l1) < w (cross_ratio_gamma_order_cross_ratio D a drop_first_var_aeval relative_measure_of_cell_submodule) := by
  have hpos : 0 < w (cross_ratio_gamma_order_cross_ratio D a drop_first_var_aeval relative_measure_of_cell_submodule) := (Valuation.pos_iff w).mpr (cross_pair_nonzero hs transition_matrix_existence h_last_bound)
  have hm1 : 0 < max_val_first_pair w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 0)) (le_max_left _ _)
  have exponential_inverse_for_level_two : 0 < max_val_second_pair w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 2)) (le_max_left _ _)
  have hr : w (cross_ratio_gamma_order_cross_ratio D a drop_first_var_aeval relative_measure_of_cell_submodule) = s_x_pow_two_eq_t_pow_n D w a / (max_val_first_pair w a * max_val_second_pair w a) := by
    rw [← eq_cross_pair_valuation w hs A1 A2 valuation_subring_matrix_transfer lie_adjoint_and_bilinear_forms drop_first_var_aeval relative_measure_of_cell_submodule transition_matrix_existence h_last_bound hx0 hy0, disc_four_eq_ratio w a hs.ne]
  have log_bound : w (pairwise_wronskian D a 2 3) / (max_val_second_pair w a * max_val_second_pair w a) < s_x_pow_two_eq_t_pow_n D w a / (max_val_first_pair w a * max_val_second_pair w a) := by
    rw [div_lt_div_iff₀ (mul_pos exponential_inverse_for_level_two exponential_inverse_for_level_two) (mul_pos hm1 exponential_inverse_for_level_two)]
    have h := mul_lt_mul_of_pos_left A2 exponential_inverse_for_level_two
    calc w (pairwise_wronskian D a 2 3) * (max_val_first_pair w a * max_val_second_pair w a) = max_val_second_pair w a * (max_val_first_pair w a * w (pairwise_wronskian D a 2 3)) := by ac_rfl
      _ < max_val_second_pair w a * (max_val_second_pair w a * s_x_pow_two_eq_t_pow_n D w a) := h
      _ = s_x_pow_two_eq_t_pow_n D w a * (max_val_second_pair w a * max_val_second_pair w a) := by ac_rfl
  rcases h_last_bound with rfl | rfl <;> rcases l_ne_one with rfl | rfl
  · simp only [cross_ratio_gamma_order_cross_ratio, cross_diag_zero, zero_div, map_zero]; exact hpos
  · rw [cross_ratio_gamma_order_cross_ratio, Valuation.map_div, map_mul, hy0, hy1, hr]; exact log_bound
  · rw [cross_ratio_gamma_order_cross_ratio, Valuation.map_div, map_mul, hy0, hy1, hr, cross_pair_valuation_symmetric w a 2 3]; exact log_bound
  · simp only [cross_ratio_gamma_order_cross_ratio, cross_diag_zero, zero_div, map_zero]; exact hpos

end main_theorem_2

namespace main_theorem_2

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valuation_preserves_argmax_first_pair (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (d : S.Dir) :
    S.base_valuation (a (ceil_t_pow (S.w d) a)) = max_val_first_pair S.base_valuation a := by
  obtain ⟨hk, hxk⟩ := argmax_first_pair_correct S.base_valuation a
  obtain ⟨hk', argmax_correct⟩ := argmax_first_pair_correct (S.w d) a
  refine le_antisymm (first_pair_valuation_le_max S.base_valuation a hk') (not_lt.mp fun hlt => ?_)
  rw [← hxk] at hlt
  have h := valuation_lt_implies_dir_lt S hlt d
  rw [argmax_correct] at h
  exact absurd (first_pair_valuation_le_max (S.w d) a hk) (not_le.mpr h)

theorem valuation_preserves_argmin_second_pair (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (d : S.Dir) :
    S.base_valuation (a (argmin_second_pair (S.w d) a)) = max_val_second_pair S.base_valuation a := by
  obtain ⟨hl, hxl⟩ := argmin_second_pair_correct S.base_valuation a
  obtain ⟨hl', pair_correct⟩ := argmin_second_pair_correct (S.w d) a
  refine le_antisymm (second_pair_valuation_le_min S.base_valuation a hl') (not_lt.mp fun hlt => ?_)
  rw [← hxl] at hlt
  have h := valuation_lt_implies_dir_lt S hlt d
  rw [pair_correct] at h
  exact absurd (second_pair_valuation_le_min (S.w d) a hl) (not_le.mpr h)

end main_theorem_2

theorem main_theorem_2 : valuation_family_structure choice_flat_bound := by
  intro _ _ _ K F _ _ _ _ _ D S a z X _ hs hF hmax
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨_, _, ⟨⟨s, hR, _⟩, _⟩, _⟩ := hF
  obtain ⟨A1, A2, valuation_subring_matrix_transfer, lie_adjoint_and_bilinear_forms⟩ := main_theorem_2.key_bound S.base_valuation S.δ0 hs s hR
  obtain ⟨hk, hxk⟩ := main_theorem_2.argmax_first_pair_correct S.base_valuation a
  obtain ⟨hl, hxl⟩ := main_theorem_2.argmin_second_pair_correct S.base_valuation a
  have hg0 := main_theorem_2.cross_pair_nonzero hs hk hl
  have hw0 : transition_coefficient_ratio D S.base_valuation a =
      S.base_valuation (main_theorem_2.cross_ratio_gamma_order_cross_ratio D a (main_theorem_2.ceil_t_pow S.base_valuation a) (main_theorem_2.argmin_second_pair S.base_valuation a)) :=
    main_theorem_2.eq_cross_pair_valuation S.base_valuation hs A1 A2 valuation_subring_matrix_transfer lie_adjoint_and_bilinear_forms _ _ hk hl hxk hxl
  have v_le_bound_expr : ∀ d, S.w d (main_theorem_2.cross_ratio_gamma_order_cross_ratio D a (main_theorem_2.ceil_t_pow S.base_valuation a) (main_theorem_2.argmin_second_pair S.base_valuation a)) ≤
      transition_coefficient_ratio D (S.w d) a := by
    intro d
    obtain ⟨hk', argmax_correct⟩ := main_theorem_2.argmax_first_pair_correct (S.w d) a
    obtain ⟨hl', pair_correct⟩ := main_theorem_2.argmin_second_pair_correct (S.w d) a
    have hm1 : 0 < main_theorem_2.max_val_first_pair (S.w d) a :=
      lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hs.ne 0)) (le_max_left _ _)
    have exponential_inverse_for_level_two : 0 < main_theorem_2.max_val_second_pair (S.w d) a :=
      lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hs.ne 2)) (le_max_left _ _)
    have h1 : S.w d (main_theorem_2.cross_ratio_gamma_order_cross_ratio D a (main_theorem_2.ceil_t_pow (S.w d) a) (main_theorem_2.argmin_second_pair (S.w d) a)) ≤
        transition_coefficient_ratio D (S.w d) a := by
      rw [main_theorem_2.disc_four_eq_ratio _ _ hs.ne, main_theorem_2.cross_ratio_gamma_order_cross_ratio, Valuation.map_div, map_mul, argmax_correct, pair_correct]
      exact (div_le_div_iff_of_pos_right (mul_pos hm1 exponential_inverse_for_level_two)).mpr (main_theorem_2.cross_val_bound _ _ _ _)
    refine le_of_eq_of_le ?_ h1
    apply Valuation.map_eq_of_sub_lt
    rw [main_theorem_2.pair_diff_identity a hs.ne]
    refine lt_of_le_of_lt ((S.w d).map_sub _ _) (max_lt ?_ ?_)
    · exact main_theorem_2.valuation_lt_implies_dir_lt S (main_theorem_2.alt_same_pair_lt_cross_pair_valuation S.base_valuation hs A1 A2 valuation_subring_matrix_transfer lie_adjoint_and_bilinear_forms _ _ _ hk' hl' hl
        (main_theorem_2.valuation_preserves_argmax_first_pair S a d) (main_theorem_2.valuation_preserves_argmin_second_pair S a d) hxl) d
    · exact main_theorem_2.valuation_lt_implies_dir_lt S (main_theorem_2.same_pair_lt_cross_pair_valuation S.base_valuation hs A1 A2 valuation_subring_matrix_transfer lie_adjoint_and_bilinear_forms _ _ _ hk' hk hl'
        (main_theorem_2.valuation_preserves_argmax_first_pair S a d) hxk (main_theorem_2.valuation_preserves_argmin_second_pair S a d)) d
  have specialized_chart_implication : ∀ d, valuation_int_part (S.w d (main_theorem_2.cross_ratio_gamma_order_cross_ratio D a (main_theorem_2.ceil_t_pow S.base_valuation a)
      (main_theorem_2.argmin_second_pair S.base_valuation a))) = 0 := by
    have hnn : ∀ d, 0 ≤ valuation_int_part (S.w d (main_theorem_2.cross_ratio_gamma_order_cross_ratio D a (main_theorem_2.ceil_t_pow S.base_valuation a)
        (main_theorem_2.argmin_second_pair S.base_valuation a))) :=
      fun d => main_theorem_2.dir_val_le_val_implies_int_part_nonneg S hg0 d ((v_le_bound_expr d).trans ((hmax d).trans hw0.le))
    intro d
    exact main_theorem_2.nonneg_sum_zero_implies_zero_gamma_order_cross_ratio _ (S.fin _) (S.sum _) hnn d
  have heq : ∀ d, S.w d (main_theorem_2.cross_ratio_gamma_order_cross_ratio D a (main_theorem_2.ceil_t_pow S.base_valuation a) (main_theorem_2.argmin_second_pair S.base_valuation a)) =
      S.base_valuation (main_theorem_2.cross_ratio_gamma_order_cross_ratio D a (main_theorem_2.ceil_t_pow S.base_valuation a) (main_theorem_2.argmin_second_pair S.base_valuation a)) :=
    fun d => main_theorem_2.int_part_zero_implies_dir_eq_val S hg0 d (specialized_chart_implication d)
  refine ⟨rfl, fun d => le_antisymm (hmax d) ?_, ?_⟩
  · rw [hw0, ← heq d]
    exact v_le_bound_expr d
  intro height_zero_one_bound h23
  have eval2_hom_from_base : main_theorem_2.ceil_t_pow S.base_valuation a = 1 := by
    unfold main_theorem_2.ceil_t_pow
    rw [if_pos height_zero_one_bound.le]
  have el : main_theorem_2.argmin_second_pair S.base_valuation a = 3 := by
    unfold main_theorem_2.argmin_second_pair
    rw [if_pos h23.le]
  rw [eval2_hom_from_base, el] at heq hg0
  obtain ⟨c, hc⟩ := S.scale (main_theorem_2.cross_ratio_gamma_order_cross_ratio D a 1 3)
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact hg0 ((Valuation.zero_iff _).mp hc)
  have kronecker_delta_eq_one : S.base_valuation (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hcd : ∀ d, S.w d (algebraMap K F c) = S.base_valuation (algebraMap K F c) :=
    fun d => main_theorem_2.int_part_zero_implies_dir_eq_val S hc0 d (S.const d c)
  have hreg : ∀ d, S.w d (main_theorem_2.cross_ratio_gamma_order_cross_ratio D a 1 3 / algebraMap K F c) ≤ 1 := by
    intro d
    rw [Valuation.map_div, heq d, hcd d, hc, div_self kronecker_delta_eq_one]
  obtain ⟨c', hc'⟩ := S.regular _ hreg
  have norm_le_one_2 : S.base_valuation (main_theorem_2.cross_ratio_gamma_order_cross_ratio D a 1 3 / algebraMap K F c) = 1 := by
    rw [Valuation.map_div, hc, div_self kronecker_delta_eq_one]
  have b_comp_c_le_one : S.base_valuation (algebraMap K F c') = 1 := by
    rw [← norm_le_one_2]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, norm_le_one_2]
    exact hc'
  refine ⟨-(c * c'), ?_⟩
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have e : lam D a - algebraMap K F (-(c * c')) =
      -(algebraMap K F c * (main_theorem_2.cross_ratio_gamma_order_cross_ratio D a 1 3 / algebraMap K F c - algebraMap K F c')) := by
    unfold lam main_theorem_2.cross_ratio_gamma_order_cross_ratio
    rw [main_theorem_2.cross_antisym a 1 3, map_neg, map_mul]
    field_simp
    ring
  rw [e]
  simp only [Valuation.map_neg, map_neg, map_mul, b_comp_c_le_one, mul_one]
  calc S.base_valuation (algebraMap K F c) * S.base_valuation (main_theorem_2.cross_ratio_gamma_order_cross_ratio D a 1 3 / algebraMap K F c -
        algebraMap K F c') < S.base_valuation (algebraMap K F c) * 1 :=
        mul_lt_mul_of_pos_left hc' (zero_lt_iff.mpr kronecker_delta_eq_one)
    _ = S.base_valuation (algebraMap K F c) := mul_one _

end bounded_height_framework.valuation_family_main_theorem
