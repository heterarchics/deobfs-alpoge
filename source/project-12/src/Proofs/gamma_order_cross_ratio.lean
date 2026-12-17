import Proofs.diophantine_valuation_bounds

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField

namespace gamma_mk_representation

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem eq_mk_of_ne_zero {x : Γ} (hx : x ≠ 0) : x = mk (log_cubed_bound x) (-valuation_int_part x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, log_cubed_bound, valuation_int_part, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem gamma_surj_mk {x : Γ} (hx : x ≠ 0) : ∃ r n, x = mk r n := ⟨_, _, eq_mk_of_ne_zero hx⟩

theorem real_part_mk (r : ℝ) (n : ℤ) : log_cubed_bound (mk r n) = r := by
  simp [log_cubed_bound, mk]

theorem int_part_mk (r : ℝ) (n : ℤ) : valuation_int_part (mk r n) = -n := by
  simp [valuation_int_part, mk]

theorem mk_lt_mk_iff_gamma_order_cross_ratio {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem gamma_one_eq_mk_zero_zero : (1 : Γ) = mk 0 0 := rfl

theorem gamma_lt_via_norm {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ log_cubed_bound x < log_cubed_bound y) : x < y := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.mpr hy
  · by_cases hx : x = 0
    · rw [hx]; exact zero_lt_iff.mpr hy
    obtain ⟨r, n, rfl⟩ := gamma_surj_mk hx
    obtain ⟨r', n', rfl⟩ := gamma_surj_mk hy
    simp only [real_part_mk] at h
    exact mk_lt_mk_iff_gamma_order_cross_ratio.mpr (Or.inl h)

theorem neg_valuation_below_one {x : Γ} (hx : x ≠ 0) (h0 : valuation_int_part x = 0) (h : x < 1) : log_cubed_bound x < 0 := by
  obtain ⟨r, n, rfl⟩ := gamma_surj_mk hx
  simp only [int_part_mk] at h0
  have : n = 0 := by omega
  subst this
  rw [gamma_one_eq_mk_zero_zero, mk_lt_mk_iff_gamma_order_cross_ratio] at h
  simp only [real_part_mk]
  rcases h with h | ⟨_, h⟩
  · exact h
  · exact absurd h (lt_irrefl _)

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valuation_bound_under_dir (S : complex_structure_derivation_valuation_complex 2 K F D) {g : F} (hg : S.base_valuation g < 1) (d : S.Dir) : S.w d g < 1 := by
  by_cases h0 : g = 0
  · simp [h0]
  have kernel_nonzero_3 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have hl := neg_valuation_below_one kernel_nonzero_3 (S.valuation_int_zero g) hg
  refine gamma_lt_via_norm one_ne_zero (Or.inr ?_)
  rw [S.size d g, gamma_one_eq_mk_zero_zero, real_part_mk]
  exact hl

omit [Field F] in
theorem swap_involution_valuation_group_fundamental (a : Fin 4 → F) : swap_last_two (swap_last_two a) = a := by
  funext i; fin_cases i <;> rfl

omit [Field F] in
theorem negation_swap (s : Bool) (a : Fin 4 → F) : conditional_swap s (swap_last_two a) = conditional_swap (!s) a := by
  cases s <;> simp [conditional_swap, swap_involution_valuation_group_fundamental]

theorem norm_shift_invariant (w : Valuation F Γ) (a : Fin 4 → F) : norm_sup w (swap_last_two a) = norm_sup w a := by
  unfold norm_sup
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 1)
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (swap_last_two a i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (swap_last_two a i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (swap_last_two a i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (swap_last_two a i)) (Finset.mem_univ 1)

def swap_flag (i : Fin 4) : Fin 4 := ![2, 3, 0, 1] i

theorem under_valuation_monotone_map_and_property_z (a : Fin 4 → F) (i j : Fin 4) : pairwise_wronskian D (swap_last_two a) i j = pairwise_wronskian D a (swap_flag i) (swap_flag j) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem f_invariant_under_cyclic_shift (w : Valuation F Γ) (a : Fin 4 → F) : pair_sup D w (swap_last_two a) = pair_sup D w a := by
  unfold pair_sup
  rw [norm_shift_invariant]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [under_valuation_monotone_map_and_property_z]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (swap_flag q.1, swap_flag q.2))
  · refine Finset.sup_le fun q _ => ?_
    have : pairwise_wronskian D a q.1 q.2 = pairwise_wronskian D (swap_last_two a) (swap_flag q.1) (swap_flag q.2) := by
      rw [under_valuation_monotone_map_and_property_z]; obtain ⟨i, j⟩ := q; fin_cases i <;> fin_cases j <;> rfl
    rw [this]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D (swap_last_two a) q.1 q.2))
      (Finset.mem_univ (swap_flag q.1, swap_flag q.2))

theorem v_invariant_under_cyclic_shift (w : Valuation F Γ) (a : Fin 4 → F) : min_pair_ratio w (swap_last_two a) = min_pair_ratio w a := by
  show min (max (w (a 2)) (w (a 3))) (max (w (a 0)) (w (a 1))) / norm_sup w (swap_last_two a) = _
  rw [norm_shift_invariant, min_comm]; rfl

theorem o_invariant_under_cyclic_shift (w : Valuation F Γ) (a : Fin 4 → F) : cross_pair_norm D w (swap_last_two a) = cross_pair_norm D w a := by
  show max (w (pairwise_wronskian D a 2 3)) (w (pairwise_wronskian D a 0 1)) / norm_sup w (swap_last_two a) ^ 2 = _
  rw [norm_shift_invariant, max_comm]; rfl

theorem invariant_under_max_valuation_case_analysis {a : Fin 4 → F} (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    diff_eighth_powers (swap_last_two a) = diff_eighth_powers a := by
  show a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8
  linear_combination -h

theorem invariant_under_permutation (w : Valuation F Γ) {a : Fin 4 → F} (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    term_ajacic w (swap_last_two a) = term_ajacic w a := by
  unfold term_ajacic; rw [invariant_under_max_valuation_case_analysis h, norm_shift_invariant]

theorem lam_negated_under_cyclic_shift (a : Fin 4 → F) : lam D (swap_last_two a) = -lam D a := by
  show (a 1 * D (a 3) - a 3 * D (a 1)) / (a 3 * a 1) =
    -((a 3 * D (a 1) - a 1 * D (a 3)) / (a 1 * a 3))
  rw [mul_comm (a 3) (a 1)]; ring

theorem preserved_under_cyclic_shift_gamma_mk_representation_2 {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (h : exists_transformed_bound D w δ a X) : exists_transformed_bound D w δ (swap_last_two a) X := by
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨!s, ?_, ?_, ?_⟩ <;> rwa [negation_swap, Bool.not_not]

theorem preserved_under_cyclic_shift_gamma_mk_representation_3 {S : complex_structure_derivation_valuation_complex 2 K F D} {a : Fin 4 → F} {L : Γ} (h : valuation_level_and_approximation S a L) :
    valuation_level_and_approximation S (swap_last_two a) L := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun d => ?_, fun e1 e2 => ?_⟩
  · rw [← h1]; simp only [transition_coefficient_ratio, f_invariant_under_cyclic_shift, v_invariant_under_cyclic_shift]
  · rw [← h2 d]; simp only [transition_coefficient_ratio, f_invariant_under_cyclic_shift, v_invariant_under_cyclic_shift]
  · obtain ⟨κ, hκ⟩ := h3 e2 e1
    refine ⟨-κ, ?_⟩
    have : lam D (swap_last_two a) - algebraMap K F (-κ) = -(lam D a - algebraMap K F κ) := by
      rw [lam_negated_under_cyclic_shift, map_neg]; ring
    rw [this, Valuation.map_neg, map_neg, Valuation.map_neg]
    exact hκ

theorem valuation_equality_from_8th_power_sum {w : Valuation F Γ} {a : Fin 4 → F}
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hb : term_ajacic w a ≠ min_pair_ratio w a ^ 8) :
    w (a 0) = w (a 1) := by
  by_contra kernel_nonzero_3
  have z_sub_x_ne_zero : w (a 0 ^ 8) ≠ w (-(a 1 ^ 8)) := by
    rw [Valuation.map_neg, map_pow, map_pow]
    rcases lt_or_gt_of_ne kernel_nonzero_3 with h | h
    · exact (pow_lt_pow_left₀ h zero_le (by norm_num)).ne
    · exact (pow_lt_pow_left₀ h zero_le (by norm_num)).ne'
  have hmax : ∀ x y : Γ, max x y ^ 8 = max (x ^ 8) (y ^ 8) := by
    intro x y
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ zero_le h 8)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ zero_le h 8)]
  have hbe : w (diff_eighth_powers a) = max (w (a 0)) (w (a 1)) ^ 8 := by
    show w (a 0 ^ 8 - a 1 ^ 8) = _
    rw [sub_eq_add_neg, Valuation.map_add_of_distinct_val _ z_sub_x_ne_zero, Valuation.map_neg, map_pow,
      map_pow, hmax]
  have h_b_e_scaling : w (diff_eighth_powers a) ≤ max (w (a 2)) (w (a 3)) ^ 8 := by
    have : diff_eighth_powers a = a 2 ^ 8 - a 3 ^ 8 := by unfold diff_eighth_powers; linear_combination heq
    rw [this, hmax]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_pow, map_pow]
  have hle : max (w (a 0)) (w (a 1)) ≤ max (w (a 2)) (w (a 3)) := by
    by_contra h
    push Not at h
    exact absurd (hbe ▸ h_b_e_scaling) (not_le.mpr (pow_lt_pow_left₀ h zero_le (by norm_num)))
  apply hb
  unfold term_ajacic min_pair_ratio
  rw [hbe, min_eq_left hle, div_pow]

theorem derivative_bound_on_unit {w : Valuation F Γ} {δ : F → F} (hap : approximation_sequence 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simpa using h

theorem derivative_multiplicative_error_bound {w : Valuation F Γ} {δ : F → F} (hap : approximation_sequence 2 w δ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have h := hap.mul x y
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) := by
    field_simp; ring
  have hxy : w (x * y) ≠ 0 := by simp [hx, hy]
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hxy), map_mul]
  simpa using h

theorem derivative_inverse_error_bound {w : Valuation F Γ} {δ : F → F} (hap : approximation_sequence 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
  have h1 := derivative_multiplicative_error_bound hap (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx, div_one] at h1
  have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - δ x⁻¹ / x⁻¹ - δ x / x) := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le (derivative_bound_on_unit hap) h1)

theorem derivative_square_error_bound {w : Valuation F Γ} {δ : F → F} (hap : approximation_sequence 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ (x ^ 2) / x ^ 2 - 2 * (δ x / x)) ≤ w 2 := by
  have h := derivative_multiplicative_error_bound hap hx hx
  rw [← sq] at h
  have e : δ (x ^ 2) / x ^ 2 - 2 * (δ x / x) = δ (x ^ 2) / x ^ 2 - δ x / x - δ x / x := by ring
  rwa [e]

theorem valuation_of_powers_of_two {w : Valuation F Γ} (hw : w 2 < 1) : w 4 ≤ w 2 ∧ w 8 ≤ w 2 := by
  have h4 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le
  refine ⟨h4, ?_⟩
  rw [show (8 : F) = 2 * 4 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le |>.trans h4

theorem derivative_8th_power_error_bound {w : Valuation F Γ} {δ : F → F} (hap : approximation_sequence 2 w δ) (hw : w 2 < 1) {x : F}
    (hx : x ≠ 0) : w (δ (x ^ 8) / x ^ 8 - 8 * (δ x / x)) ≤ w 2 := by
  have A := derivative_square_error_bound hap (pow_ne_zero 4 hx)
  have B := derivative_square_error_bound hap (pow_ne_zero 2 hx)
  have C := derivative_square_error_bound hap hx
  rw [show (x ^ 4) ^ 2 = x ^ 8 by ring] at A
  rw [show (x ^ 2) ^ 2 = x ^ 4 by ring] at B
  have e : δ (x ^ 8) / x ^ 8 - 8 * (δ x / x) = (δ (x ^ 8) / x ^ 8 - 2 * (δ (x ^ 4) / x ^ 4)) +
      2 * (δ (x ^ 4) / x ^ 4 - 2 * (δ (x ^ 2) / x ^ 2)) +
      4 * (δ (x ^ 2) / x ^ 2 - 2 * (δ x / x)) := by ring
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ A ?_) ?_
  · rw [map_mul]; exact (mul_le_of_le_one_left' hw.le).trans B
  · rw [map_mul]; exact (mul_le_of_le_one_left' ((valuation_of_powers_of_two hw).1.trans hw.le)).trans C

theorem derivative_ratio_error_bound {w : Valuation F Γ} {δ : F → F} (hap : approximation_sequence 2 w δ) (hw : w 2 < 1) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
  have hu : h⁻¹ ≠ 0 := inv_ne_zero hh
  have A := derivative_multiplicative_error_bound hap hg (pow_ne_zero 8 hu)
  have B := derivative_8th_power_error_bound hap hw hu
  have C := derivative_inverse_error_bound hap hh
  have e : δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h) =
      (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
      (δ (h⁻¹ ^ 8) / h⁻¹ ^ 8 - 8 * (δ h⁻¹ / h⁻¹)) + 8 * (δ h⁻¹ / h⁻¹ + δ h / h) := by ring
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ A B) ?_
  rw [map_mul]; exact (mul_le_of_le_one_left' ((valuation_of_powers_of_two hw).2.trans hw.le)).trans C

theorem difference_under [CharZero F] (δ : F → F) {a : Fin 4 → F}
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (kernel_nonzero_3 : ∀ i, a i ≠ 0) (hb : diff_eighth_powers a ≠ 0) :
    def_valuation_family_main_theorem_3 D δ (swap_last_two a) - def_valuation_family_main_theorem_3 D δ a =
      diff_eighth_powers a * lam D a ^ 2 * (δ (diff_eighth_powers a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) /
        (diff_eighth_powers a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) - δ (diff_eighth_powers a / a 3 ^ 8) / (diff_eighth_powers a / a 3 ^ 8) +
        8 * (δ (a 1 / a 3) / (a 1 / a 3))) / (2 * a 1 ^ 4 * a 3 ^ 4) +
      -4 * (δ (a 1 / a 3)⁻¹ / (a 1 / a 3)⁻¹ + δ (a 1 / a 3) / (a 1 / a 3)) * a 0 ^ 7 *
        pairwise_wronskian D a 0 1 * pairwise_wronskian D a 3 1 / (a 1 ^ 6 * a 3 ^ 5) := by
  have h0 := kernel_nonzero_3 0; have h1 := kernel_nonzero_3 1; have h3 := kernel_nonzero_3 3
  have e1 : a 3 / a 1 = (a 1 / a 3)⁻¹ := (inv_div _ _).symm
  have e2 : diff_eighth_powers a / a 1 ^ 8 = diff_eighth_powers a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8 := by
    field_simp
  have hx : def_valuation_family_main_theorem_3 D δ (swap_last_two a) = diff_eighth_powers a * -lam D a *
      symbol D δ (diff_eighth_powers a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) ((a 1 / a 3)⁻¹) /
        (2 * a 3 ^ 4 * a 1 ^ 4) := by
    rw [← lam_negated_under_cyclic_shift, ← e2, ← e1, ← invariant_under_max_valuation_case_analysis heq]; rfl
  rw [hx]
  unfold def_valuation_family_main_theorem_3 symbol
  generalize δ (diff_eighth_powers a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) = u1
  generalize δ ((a 1 / a 3)⁻¹) = primrec_snd_unpair
  generalize δ (diff_eighth_powers a / a 3 ^ 8) = witt_vector_generator_root_height_bounds_3_2
  generalize δ (a 1 / a 3) = u4
  have ratio_bilinear_derivation_difference : diff_eighth_powers a / a 3 ^ 8 * (a 3 / a 1) ^ 8 = diff_eighth_powers a / a 1 ^ 8 := by field_simp
  rw [← e1, ratio_bilinear_derivation_difference]
  have hb' : a 0 ^ 8 - a 1 ^ 8 ≠ 0 := hb
  unfold lam pairwise_wronskian diff_eighth_powers at *
  simp only [Derivation.leibniz_div, Derivation.leibniz_pow, map_sub, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem valuation_bound_with_symmetry [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (kernel_nonzero_3 : ∀ i, a i ≠ 0) (hbe : diff_eighth_powers a ≠ 0) (hp : pairwise_wronskian D a 0 1 ≠ 0) (morphism_evaluation_at_points : exists_transformed_bound D w δ a X)
    (height_zero_one_bound : w (a 0) = w (a 1)) (h23 : w (a 2) = w (a 3)) (hle : w (a 0) ≤ w (a 2))
    (hb : term_ajacic w a ≠ min_pair_ratio w a ^ 8) : w (def_valuation_family_main_theorem_3 D δ (swap_last_two a) - def_valuation_family_main_theorem_3 D δ a) < X := by
  have hwa : ∀ i, w (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 i)
  have exists_lift_with_decomposition : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hN : norm_sup w a = w (a 2) := by
    unfold norm_sup
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact hle
      · show w (a 1) ≤ w (a 2); rw [← height_zero_one_bound]; exact hle
      · exact le_rfl
      · show w (a 3) ≤ w (a 2); rw [← h23]
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 2)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w a = w (a 0 / a 2) := by
    unfold min_pair_ratio; rw [← height_zero_one_bound, ← h23, max_self, max_self, min_eq_left hle, hN, map_div₀]
  have hem : term_qmmesj w a = w (a 0 / a 2) := by unfold term_qmmesj; rw [← height_zero_one_bound, max_self, hN, map_div₀]
  have kronecker_eq_one : term_qmmesj w (swap_last_two a) = 1 := by
    show max (w (a 2)) (w (a 3)) / norm_sup w (swap_last_two a) = 1
    rw [norm_shift_invariant, hN, ← h23, max_self, div_self (hwa 2)]
  have hnb : term_ajacic w a = w (diff_eighth_powers a / a 2 ^ 8) := by unfold term_ajacic; rw [hN, map_div₀, map_pow]
  have hc0 : w (a 0 / a 2) ≠ 0 := by rw [map_div₀]; exact div_ne_zero (hwa 0) (hwa 2)
  have g_le_iterate_g : w (diff_eighth_powers a / a 2 ^ 8) ≤ w (a 0 / a 2) ^ 8 := by
    simp only [map_div₀, map_pow, div_pow]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    show w (a 0 ^ 8 - a 1 ^ 8) ≤ _
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_pow, map_pow, ← height_zero_one_bound, max_self]
  have hlt : w (diff_eighth_powers a / a 2 ^ 8) < w (a 0 / a 2) ^ 8 :=
    lt_of_le_of_ne g_le_iterate_g (by rw [← hnb, ← eval2_homogeneous_scaling_compatible_embedding_lifting]; exact hb)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => w (pairwise_wronskian D a q.1 q.2))
  have hmax : ∀ i j, w (pairwise_wronskian D a i j) ≤ w (pairwise_wronskian D a q.1 q.2) := fun i j =>
    hq ▸ Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (i, j))
  have h_submodule_pow_le : w (pairwise_wronskian D a 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp
  have hqw : w (pairwise_wronskian D a q.1 q.2) ≠ 0 := fun h0 => h_submodule_pow_le (le_antisymm ((hmax 0 1).trans h0.le) zero_le)
  have zero_character_bounded_denominator : pairwise_wronskian D a q.1 q.2 ≠ 0 := (Valuation.ne_zero_iff _).mp hqw
  have hep : pair_sup D w a = w (pairwise_wronskian D a q.1 q.2 / a 2 ^ 2) := by
    unfold pair_sup; rw [hq, hN, map_div₀, map_pow]
  obtain ⟨s, hR, hz, -⟩ := morphism_evaluation_at_points
  have depth_bound_hypothesis : pair_sup D w (conditional_swap s a) = pair_sup D w a ∧ term_ajacic w (conditional_swap s a) = term_ajacic w a ∧
      cross_pair_norm D w (conditional_swap s a) = cross_pair_norm D w a ∧ term_qmmesj w (conditional_swap s a) = w (a 0 / a 2) := by
    cases s
    · exact ⟨rfl, rfl, rfl, hem⟩
    · refine ⟨f_invariant_under_cyclic_shift _ _, invariant_under_permutation _ heq, o_invariant_under_cyclic_shift _ _, ?_⟩
      have hR' : def_valuation_family_main_theorem_9 D w δ (swap_last_two a) := hR
      unfold def_valuation_family_main_theorem_9 at hR'
      rw [if_neg (by rw [kronecker_eq_one]; exact lt_irrefl _), swap_involution_valuation_group_fundamental] at hR'
      show term_qmmesj w (swap_last_two a) = _
      rw [kronecker_eq_one, ← hem, hR'.1]
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation, h_matroid_closure⟩ := depth_bound_hypothesis
  unfold def_valuation_family_main_theorem_10 at hz
  have hpos : term_hjnnub D w (conditional_swap s a) ≤ X ^ 2 := hz ▸ le_max_of_le_left (le_max_right _ _)
  have h_sq_bound_2 : (cross_pair_norm D w a * pair_sup D w a) ^ 2 ≤ X ^ 2 := by
    rw [← hs1, ← h_unit_valuation]; exact hz ▸ le_max_of_le_left (le_max_left _ _)
  have h4 : w 4 < 1 := (valuation_of_powers_of_two hw).1.trans_lt hw
  obtain ⟨m, hm0, hmw, h_m_lt_card⟩ : ∃ m : F, m ≠ 0 ∧
      w m = max (w (diff_eighth_powers a / a 2 ^ 8)) (w 4 * w (a 0 / a 2) ^ 8) ∧ w m < w (a 0 / a 2) ^ 8 := by
    rcases le_total (w (diff_eighth_powers a / a 2 ^ 8)) (w 4 * w (a 0 / a 2) ^ 8) with h | h
    · refine ⟨4 * (a 0 / a 2) ^ 8, ?_, ?_, ?_⟩
      · exact mul_ne_zero (by norm_num) (pow_ne_zero _ (div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 2)))
      · rw [max_eq_right h, map_mul, map_pow]
      · rw [map_mul, map_pow]
        exact mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr hc0) 8) h4
    · exact ⟨diff_eighth_powers a / a 2 ^ 8, div_ne_zero hbe (pow_ne_zero _ (kernel_nonzero_3 2)), (max_eq_left h).symm, hlt⟩
  have h_pow_pos : term_hjnnub D w (conditional_swap s a) = w ((pairwise_wronskian D a q.1 q.2 / a 2 ^ 2) ^ 4 * (diff_eighth_powers a / a 2 ^ 8) ^ 2 /
      ((a 0 / a 2) ^ 4 * m)) := by
    unfold term_hjnnub; rw [hs1, pfaffian_as_determinant_of_submatrix, h_matroid_closure, hep, hnb, ← hmw]; simp only [map_mul, map_div₀, map_pow]
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have hg : diff_eighth_powers a / a 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (kernel_nonzero_3 3))
  have implies_euclidean_plane := derivative_ratio_error_bound hap hw hg hh
  have fourier_parity := derivative_inverse_error_bound hap hh
  rw [difference_under δ heq kernel_nonzero_3 hbe]
  set E2 := δ (diff_eighth_powers a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) / (diff_eighth_powers a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) -
    δ (diff_eighth_powers a / a 3 ^ 8) / (diff_eighth_powers a / a 3 ^ 8) + 8 * (δ (a 1 / a 3) / (a 1 / a 3)) with norm_sq_sum
  set weighted_finsupp_sum_def := δ (a 1 / a 3)⁻¹ / (a 1 / a 3)⁻¹ + δ (a 1 / a 3) / (a 1 / a 3) with h_modular_form_filter
  have f1 : w (pairwise_wronskian D a 3 1 / pairwise_wronskian D a q.1 q.2) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hqw)).mpr (hmax 3 1)
  have parametric_hypotheses_imply_cardinality_bound : w (a 2 / a 3) = 1 := by rw [map_div₀, h23, div_self (hwa 3)]
  have pair_four_eq_and : w (a 0 / a 1) = 1 := by rw [map_div₀, height_zero_one_bound, div_self (hwa 1)]
  have G_property_6 : w (a 0 / a 2) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr (hwa 2))).mpr hle
  have hne' := kernel_nonzero_3
  have h0 := kernel_nonzero_3 0; have h1 := kernel_nonzero_3 1; have h2 := kernel_nonzero_3 2; have h3 := kernel_nonzero_3 3
  refine Valuation.map_add_lt _ ?_ ?_
  ·
    have key : (diff_eighth_powers a * lam D a ^ 2 * E2 / (2 * a 1 ^ 4 * a 3 ^ 4)) ^ 2 =
        (pairwise_wronskian D a q.1 q.2 / a 2 ^ 2) ^ 4 * (diff_eighth_powers a / a 2 ^ 8) ^ 2 / ((a 0 / a 2) ^ 4 * m) *
        ((pairwise_wronskian D a 3 1 / pairwise_wronskian D a q.1 q.2) ^ 4 * (E2 / 2) ^ 2 * (a 2 / a 3) ^ 12 * (a 0 / a 1) ^ 12 *
          (m / (a 0 / a 2) ^ 8)) := by
      unfold lam
      field_simp
    have f2 : w (E2 / 2) ≤ 1 := by
      rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr exists_lift_with_decomposition)).mpr implies_euclidean_plane
    have pair_five_eq_ex : w (m / (a 0 / a 2) ^ 8) < 1 := by
      rw [map_div₀, map_pow]; exact (div_lt_one₀ (pow_pos (zero_lt_iff.mpr hc0) 8)).mpr h_m_lt_card
    have hr : w ((pairwise_wronskian D a 3 1 / pairwise_wronskian D a q.1 q.2) ^ 4 * (E2 / 2) ^ 2 * (a 2 / a 3) ^ 12 *
        (a 0 / a 1) ^ 12 * (m / (a 0 / a 2) ^ 8)) < 1 := by
      simp only [map_mul, map_pow, parametric_hypotheses_imply_cardinality_bound, pair_four_eq_and, one_pow, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one₀ (pow_le_one₀ zero_le f1) zero_le
        (pow_le_one₀ zero_le f2))) pair_five_eq_ex
    have hP : 0 < w ((pairwise_wronskian D a q.1 q.2 / a 2 ^ 2) ^ 4 * (diff_eighth_powers a / a 2 ^ 8) ^ 2 /
        ((a 0 / a 2) ^ 4 * m)) := by
      refine zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ?_)
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero zero_character_bounded_denominator (pow_ne_zero _ h2)))
        (pow_ne_zero _ (div_ne_zero hbe (pow_ne_zero _ h2))))
        (mul_ne_zero (pow_ne_zero _ (div_ne_zero h0 h2)) hm0)
    have hsq : w (diff_eighth_powers a * lam D a ^ 2 * E2 / (2 * a 1 ^ 4 * a 3 ^ 4)) ^ 2 < X ^ 2 := by
      rw [← map_pow, key, map_mul]
      exact (mul_lt_of_lt_one_right hP hr).trans_le (h_pow_pos ▸ hpos)
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
  ·
    have key : -4 * weighted_finsupp_sum_def * a 0 ^ 7 * pairwise_wronskian D a 0 1 * pairwise_wronskian D a 3 1 / (a 1 ^ 6 * a 3 ^ 5) =
        pairwise_wronskian D a 0 1 / a 2 ^ 2 * (pairwise_wronskian D a q.1 q.2 / a 2 ^ 2) *
        ((pairwise_wronskian D a 3 1 / pairwise_wronskian D a q.1 q.2) * (a 0 / a 1) ^ 6 * (a 2 / a 3) ^ 5 * (a 0 / a 2) *
          (-4 * weighted_finsupp_sum_def)) := by
      field_simp
    have g1 : w (-4 * weighted_finsupp_sum_def) < 1 := by
      rw [map_mul, Valuation.map_neg]
      exact (mul_le_of_le_one_left' (h4.le)).trans_lt (fourier_parity.trans_lt hw)
    have hr : w ((pairwise_wronskian D a 3 1 / pairwise_wronskian D a q.1 q.2) * (a 0 / a 1) ^ 6 * (a 2 / a 3) ^ 5 * (a 0 / a 2) *
        (-4 * weighted_finsupp_sum_def)) < 1 := by
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, parametric_hypotheses_imply_cardinality_bound, pair_four_eq_and, one_pow, one_pow, mul_one,
        mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one₀ f1 zero_le G_property_6)) g1
    have hp0 : 0 < w (pairwise_wronskian D a 0 1 / a 2 ^ 2) * w (pairwise_wronskian D a q.1 q.2 / a 2 ^ 2) := by
      refine zero_lt_iff.mpr (mul_ne_zero ?_ ?_) <;> rw [map_div₀, map_pow] <;>
        exact div_ne_zero (by assumption) (pow_ne_zero _ (hwa 2))
    have hnn : w (pairwise_wronskian D a 0 1 / a 2 ^ 2) ≤ cross_pair_norm D w a := by
      unfold cross_pair_norm
      rw [hN, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have h_bound_50 : cross_pair_norm D w a * pair_sup D w a ≤ X :=
      (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h_sq_bound_2
    rw [key, map_mul, map_mul]
    calc w (pairwise_wronskian D a 0 1 / a 2 ^ 2) * w (pairwise_wronskian D a q.1 q.2 / a 2 ^ 2) * _
        < w (pairwise_wronskian D a 0 1 / a 2 ^ 2) * w (pairwise_wronskian D a q.1 q.2 / a 2 ^ 2) :=
          mul_lt_of_lt_one_right hp0 hr
      _ ≤ cross_pair_norm D w a * pair_sup D w a := by rw [hep]; exact mul_le_mul' hnn le_rfl
      _ ≤ X := h_bound_50

theorem valuation_bound_general [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (h_solution_exists : sub_equiv_inductive D a) (morphism_evaluation_at_points : exists_transformed_bound D w δ a X)
    (hb : term_ajacic w a ≠ min_pair_ratio w a ^ 8) : w (def_valuation_family_main_theorem_3 D δ (swap_last_two a) - def_valuation_family_main_theorem_3 D δ a) < X := by
  have height_zero_one_bound := valuation_equality_from_8th_power_sum (w := w) h_solution_exists.eq hb
  have h_eighth_power_identity : (swap_last_two a) 0 ^ 8 + (swap_last_two a) 3 ^ 8 = (swap_last_two a) 1 ^ 8 + (swap_last_two a) 2 ^ 8 := by
    show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
    linear_combination -h_solution_exists.eq
  have h23 : w (a 2) = w (a 3) :=
    valuation_equality_from_8th_power_sum (w := w) (a := swap_last_two a) h_eighth_power_identity (by rw [invariant_under_permutation w h_solution_exists.eq, v_invariant_under_cyclic_shift]; exact hb)
  have hbe : diff_eighth_powers a ≠ 0 := sub_ne_zero.mpr h_solution_exists.off.1
  rcases le_total (w (a 0)) (w (a 2)) with hle | hle
  · exact valuation_bound_with_symmetry hw hap h_solution_exists.eq h_solution_exists.ne hbe (h_solution_exists.coprime_quadruple_derivative_nonzero 0 1 (by decide)) morphism_evaluation_at_points height_zero_one_bound h23 hle hb
  · have := valuation_bound_with_symmetry (a := swap_last_two a) hw hap h_eighth_power_identity (fun i => by fin_cases i <;> exact h_solution_exists.ne _)
      (by rw [invariant_under_max_valuation_case_analysis h_solution_exists.eq]; exact hbe) (h_solution_exists.coprime_quadruple_derivative_nonzero 2 3 (by decide)) (preserved_under_cyclic_shift_gamma_mk_representation_2 morphism_evaluation_at_points) h23 height_zero_one_bound
      hle (by rw [invariant_under_permutation w h_solution_exists.eq, v_invariant_under_cyclic_shift]; exact hb)
    rwa [swap_involution_valuation_group_fundamental, Valuation.map_sub_swap] at this

theorem valuation_bound_preserved_under_eighth_power_permutation [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (h_solution_exists : sub_equiv_inductive D a)
    (h : normalization_structure D w δ a X) : normalization_structure D w δ (swap_last_two a) X := by
  obtain ⟨morphism_evaluation_at_points, neg_low_s⟩ := h
  refine ⟨preserved_under_cyclic_shift_gamma_mk_representation_2 morphism_evaluation_at_points, ?_⟩
  rw [invariant_under_permutation w h_solution_exists.eq, v_invariant_under_cyclic_shift]
  by_cases hb : term_ajacic w a = min_pair_ratio w a ^ 8
  · exact Or.inl hb
  right
  rcases neg_low_s with h | h
  · exact absurd h hb
  rw [← h]
  refine Valuation.map_eq_of_sub_lt _ ?_
  rw [h]
  exact valuation_bound_general hw hap h_solution_exists morphism_evaluation_at_points hb

end gamma_mk_representation

theorem gamma_mk_representation : complex_witness_predicate := by
  intro K F _ _ _ _ _ D S a z X _ h_solution_exists L hF hS
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  obtain ⟨hX, specialized_chart_implication, h0, hd⟩ := hF
  exact ⟨⟨hX, specialized_chart_implication, gamma_mk_representation.valuation_bound_preserved_under_eighth_power_permutation h2 S.alpha_idempotent_on_projection h_solution_exists h0,
    fun d => gamma_mk_representation.valuation_bound_preserved_under_eighth_power_permutation (gamma_mk_representation.valuation_bound_under_dir S h2 d) (S.ap d) h_solution_exists (hd d)⟩,
    gamma_mk_representation.preserved_under_cyclic_shift_gamma_mk_representation_3 hS⟩

end bounded_height_framework.valuation_family_main_theorem
