import Proofs.valuation_dichotomy_lift

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework
open Classical

namespace prime_two_valuation_decomposition_main

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

lemma eq_mk_of_ne_zero (x : Γ) (hx : x ≠ 0) : x = mk (log_cubed_bound x) (-valuation_int_part x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp [mk, log_cubed_bound, valuation_int_part]

lemma gamma_mk_le_iff_gamma_ordered_group_construction (r r' : ℝ) (n n' : ℤ) : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

lemma gamma_mk_mul_gamma_ordered_group_construction (r r' : ℝ) (n n' : ℤ) : mk r n * mk r' n' = mk (r + r') (n + n') := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

lemma mk_zero_zero_eq_one_value_group_mk_and_polynomial_valuation : mk 0 0 = 1 := rfl

lemma em_equals_one_below_neg_R (x : Γ) (hx : x ≠ 0) (h1 : log_cubed_bound x = 0) (h2 : valuation_int_part x = 0) : x = 1 := by
  rw [eq_mk_of_ne_zero x hx, h1, h2]; rfl

lemma valuation_sum_of_squares_bound {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (m : Γ) (ha : w (a ^ 2) ≤ m)
    (hb : w (b ^ 2) ≤ m) : w ((a + b) ^ 2) ≤ m := by
  rw [map_pow] at *
  rcases le_total (w a) (w b) with h | h
  · exact le_trans (pow_le_pow_left' (le_trans (w.map_add a b) (max_le h le_rfl)) 2) hb
  · exact le_trans (pow_le_pow_left' (le_trans (w.map_add a b) (max_le le_rfl h)) 2) ha

lemma sq_le_sq_imp_le_value_group_triple_and_valuation_bounds {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h

structure triple_over_field (F : Type) where
  A : F
  B : F
  C : F

section
variable {F : Type} [Field F] (t : F)

def val (x : triple_over_field F) : F := x.A ^ 2 + t * x.B ^ 2 + 2 * x.C
def triple_mul (x y : triple_over_field F) : triple_over_field F := ⟨x.A * y.A + t * x.B * y.B, x.A * y.B + y.A * x.B,
  -(2 * (t * x.A * y.A * x.B * y.B)) + x.C * (y.A ^ 2 + t * y.B ^ 2) + y.C * (x.A ^ 2 + t * x.B ^ 2)
    + 2 * (x.C * y.C)⟩
def triple_add (x y : triple_over_field F) : triple_over_field F := ⟨x.A + y.A, x.B + y.B, x.C + y.C - x.A * y.A - t * x.B * y.B⟩
def Le (w : Valuation F Γ) (x : triple_over_field F) (m : Γ) : Prop :=
  w (x.A ^ 2) ≤ m ∧ w (t * x.B ^ 2) ≤ m ∧ w x.C ≤ m

lemma val_mul_on_sub (x y : triple_over_field F) : val t (triple_mul t x y) = val t x * val t y := by
  unfold val triple_mul; ring
lemma triple_val_add (x y : triple_over_field F) : val t (triple_add t x y) = val t x + val t y := by
  unfold val triple_add; ring

variable {t}

lemma valuation_sq_mul (w : Valuation F Γ) (a b : F) : w ((a * b) ^ 2) = w (a ^ 2) * w (b ^ 2) := by
  rw [mul_pow, map_mul]

lemma valuation_t_sum_sq_bound (w : Valuation F Γ) (a b : F) (m : Γ) (ha : w (t * a ^ 2) ≤ m)
    (hb : w (t * b ^ 2) ≤ m) : w (t * (a + b) ^ 2) ≤ m := by
  rw [map_mul, map_pow] at *
  rcases le_total (w a) (w b) with h | h
  · exact le_trans (mul_le_mul_right
      (pow_le_pow_left' (le_trans (w.map_add a b) (max_le h le_rfl)) 2) _) hb
  · exact le_trans (mul_le_mul_right
      (pow_le_pow_left' (le_trans (w.map_add a b) (max_le le_rfl h)) 2) _) ha

lemma le_triple_mul_bound (w : Valuation F Γ) (h2 : w 2 ≤ 1) (x y : triple_over_field F) (m n : Γ) (hx : Le t w x m)
    (hy : Le t w y n) : Le t w (triple_mul t x y) (m * n) := by
  obtain ⟨xa, weighted_assignment_eval, witt_index_inr_inr_inr_inl⟩ := hx
  obtain ⟨def_delta_applied_term, yb, linear_expression⟩ := hy
  have e1 : w ((x.A * y.A) ^ 2) ≤ m * n := by rw [valuation_sq_mul]; exact mul_le_mul' xa def_delta_applied_term
  have e2 : w ((t * x.B * y.B) ^ 2) ≤ m * n := by
    have : (t * x.B * y.B) ^ 2 = (t * x.B ^ 2) * (t * y.B ^ 2) := by ring
    rw [this, map_mul]; exact mul_le_mul' weighted_assignment_eval yb
  have ratio_bilinear_derivation_difference : w (t * (x.A * y.B) ^ 2) ≤ m * n := by
    have : t * (x.A * y.B) ^ 2 = x.A ^ 2 * (t * y.B ^ 2) := by ring
    rw [this, map_mul]; exact mul_le_mul' xa yb
  have bounded_rational_projection_from_linear_map : w (t * (y.A * x.B) ^ 2) ≤ m * n := by
    have : t * (y.A * x.B) ^ 2 = (t * x.B ^ 2) * y.A ^ 2 := by ring
    rw [this, map_mul]; exact mul_le_mul' weighted_assignment_eval def_delta_applied_term
  have bounded_height_and_index_main_implication : w (t * x.A * y.A * x.B * y.B) ≤ m * n := by
    have h : w (t * x.A * y.A * x.B * y.B) ^ 2 ≤ (m * n) ^ 2 := by
      have : (t * x.A * y.A * x.B * y.B) ^ 2 =
          x.A ^ 2 * (t * x.B ^ 2) * (y.A ^ 2 * (t * y.B ^ 2)) := by
        ring
      rw [← map_pow, this, Valuation.map_mul w (x.A ^ 2 * (t * x.B ^ 2)),
        Valuation.map_mul w (x.A ^ 2),
        Valuation.map_mul w (y.A ^ 2), mul_pow, sq m, sq n]
      exact mul_le_mul' (mul_le_mul' xa weighted_assignment_eval) (mul_le_mul' def_delta_applied_term yb)
    exact sq_le_sq_imp_le_value_group_triple_and_valuation_bounds h
  have two : ∀ e : F, w (2 * e) ≤ w e := fun e => by
    rw [map_mul]; exact mul_le_of_le_one_left' h2
  refine ⟨valuation_sum_of_squares_bound w _ _ _ e1 e2, valuation_t_sum_sq_bound w _ _ _ ratio_bilinear_derivation_difference bounded_rational_projection_from_linear_map, ?_⟩
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [Valuation.map_neg]; exact le_trans (two _) bounded_height_and_index_main_implication
  · rw [map_mul]; exact mul_le_mul' witt_index_inr_inr_inr_inl (w.map_add_le def_delta_applied_term yb)
  · rw [map_mul, mul_comm m n]; exact mul_le_mul' linear_expression (w.map_add_le xa weighted_assignment_eval)
  · exact le_trans (two _) (by rw [map_mul]; exact mul_le_mul' witt_index_inr_inr_inr_inl linear_expression)

lemma le_triple_add_bound (w : Valuation F Γ) (_h2 : w 2 ≤ 1) (x y : triple_over_field F) (m : Γ) (hx : Le t w x m)
    (hy : Le t w y m) : Le t w (triple_add t x y) m := by
  obtain ⟨xa, weighted_assignment_eval, witt_index_inr_inr_inr_inl⟩ := hx
  obtain ⟨def_delta_applied_term, yb, linear_expression⟩ := hy
  refine ⟨valuation_sum_of_squares_bound w _ _ _ xa def_delta_applied_term, valuation_t_sum_sq_bound w _ _ _ weighted_assignment_eval yb, ?_⟩
  have hA : w (x.A * y.A) ≤ m := by
    have h : w (x.A * y.A) ^ 2 ≤ m ^ 2 := by
      rw [← map_pow, mul_pow, Valuation.map_mul w (x.A ^ 2), sq m]; exact mul_le_mul' xa def_delta_applied_term
    exact sq_le_sq_imp_le_value_group_triple_and_valuation_bounds h
  have hB : w (t * x.B * y.B) ≤ m := by
    have h : w (t * x.B * y.B) ^ 2 ≤ m ^ 2 := by
      have : (t * x.B * y.B) ^ 2 = (t * x.B ^ 2) * (t * y.B ^ 2) := by ring
      rw [← map_pow, this, Valuation.map_mul w (t * x.B ^ 2), sq m]; exact mul_le_mul' weighted_assignment_eval yb
    exact sq_le_sq_imp_le_value_group_triple_and_valuation_bounds h
  show w (x.C + y.C - x.A * y.A - t * x.B * y.B) ≤ m
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine w.map_add_le (w.map_add_le (w.map_add_le witt_index_inr_inr_inr_inl linear_expression) ?_) ?_
  · rw [Valuation.map_neg]; exact hA
  · rw [Valuation.map_neg]; exact hB

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

lemma height_val_of (a ρ s : K) (hs : s ≠ 0) : H.v a ρ (ι s) = mk (Real.log ‖s‖) 0 := by
  have h0 : H.v a ρ (ι s) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).mpr hs
  rw [eq_mk_of_ne_zero _ h0, H.norm, H.real, neg_zero]

lemma height_val_monotone_on (a ρ s s' : K) (h : ‖s‖ ≤ ‖s'‖) : H.v a ρ (ι s) ≤ H.v a ρ (ι s') := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]; exact zero_le
  have hs' : s' ≠ 0 := by
    intro h'; rw [h', norm_zero] at h; exact hs (norm_le_zero_iff.mp h)
  rw [height_val_of H a ρ s hs, height_val_of H a ρ s' hs', gamma_mk_le_iff_gamma_ordered_group_construction]
  rcases (Real.log_le_log (norm_pos_iff.mpr hs) h).lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, le_rfl⟩

lemma v_strictly_increasing_in_norm (a ρ s s' : K) (h : ‖s‖ < ‖s'‖) : H.v a ρ (ι s) < H.v a ρ (ι s') := by
  have hs' : s' ≠ 0 := by
    rintro rfl; rw [norm_zero] at h; exact absurd h (not_lt.mpr (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    have kernel_nonzero_3 : H.v a ρ (ι s') ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K F)).mpr hs')
    exact zero_lt_iff.mpr kernel_nonzero_3
  rw [height_val_of H a ρ s hs, height_val_of H a ρ s' hs']
  apply lt_of_not_ge
  rw [gamma_mk_le_iff_gamma_ordered_group_construction]
  have := Real.log_lt_log (norm_pos_iff.mpr hs) h
  rintro (h1 | ⟨h1, -⟩) <;> linarith

lemma v_le_one_of_norm_le_one (a ρ s : K) (h : ‖s‖ ≤ 1) : H.v a ρ (ι s) ≤ 1 := by
  simpa using height_val_monotone_on H a ρ s 1 (by simpa using h)

lemma v_lt_one_of_norm_lt_one (a ρ s : K) (h : ‖s‖ < 1) : H.v a ρ (ι s) < 1 := by
  simpa using v_strictly_increasing_in_norm H a ρ s 1 (by simpa using h)

lemma v_eq_one_of_norm_eq_one (a ρ s : K) (h : ‖s‖ = 1) : H.v a ρ (ι s) = 1 := by
  have hs : s ≠ 0 := by rintro rfl; simp at h
  rw [height_val_of H a ρ s hs, h, Real.log_one, mk_zero_zero_eq_one_value_group_mk_and_polynomial_valuation]

lemma v_of_normalized_shift_eq_one (a ρ : K) (hA : good_sequence_properties c a ρ) : H.v a ρ ((z - ι a) / ι ρ) = 1 := by
  have := H.iterated_derivation_evaluation a ρ hA Polynomial.X
  rwa [Polynomial.aeval_X, Polynomial.support_X (R := PadicAlgCl p), Finset.sup_singleton,
    Polynomial.coeff_X_one,
    map_one, map_one] at this

lemma v_shift_eq_v_rho (a ρ : K) (hA : good_sequence_properties c a ρ) : H.v a ρ (z - ι a) = H.v a ρ (ι ρ) := by
  have hρ : (ι ρ) ≠ 0 := (map_ne_zero _).mpr hA.2.1
  rw [← mul_div_cancel₀ (z - ι a) hρ, map_mul, v_of_normalized_shift_eq_one H a ρ hA, mul_one]

lemma v_shift_lower_bounds (a ρ r : K) (hA : good_sequence_properties c a ρ) :
    H.v a ρ (ι (a - r)) ≤ H.v a ρ (z - ι r) ∧ H.v a ρ (ι ρ) ≤ H.v a ρ (z - ι r) := by
  have hρ : (ι ρ) ≠ 0 := (map_ne_zero _).mpr hA.2.1
  set P : Polynomial K := Polynomial.C ρ * Polynomial.X + Polynomial.C (a - r) with h_p_def
  have hP : Polynomial.aeval ((z - ι a) / ι ρ) P = z - ι r := by
    simp only [h_p_def, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_sub]
    rw [mul_div_cancel₀ _ hρ]; ring
  have hg := H.iterated_derivation_evaluation a ρ hA P
  rw [hP] at hg
  have c0 : P.coeff 0 = a - r := by simp [h_p_def]
  have c1 : P.coeff 1 = ρ := by simp [h_p_def]
  constructor
  · by_cases h0 : a - r = 0
    · rw [h0, map_zero, map_zero]; exact zero_le
    have := Finset.le_sup (f := fun n => H.v a ρ (ι (P.coeff n)))
      ((Polynomial.mem_support_iff (p := P)).mpr (by rw [c0]; exact h0))
    rw [hg]; simp only [c0] at this; exact this
  · have := Finset.le_sup (f := fun n => H.v a ρ (ι (P.coeff n)))
      ((Polynomial.mem_support_iff (p := P)).mpr (by rw [c1]; exact hA.2.1))
    rw [hg]; simp only [c1] at this; exact this

lemma u_of_nonzero_embedded_eq_one (b : K) (hb : stabilized_up_to_n c b) (s : K) (hs : s ≠ 0) : H.u b (ι s) = 1 :=
  em_equals_one_below_neg_R _ (by rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).mpr hs)
    ((H.place b hb).1.1 _) ((H.place b hb).1.2 s)

lemma u_le_one_x (b : K) (hb : stabilized_up_to_n c b) (s : K) : H.u b (ι s) ≤ 1 := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]; exact zero_le
  · exact (u_of_nonzero_embedded_eq_one H b hb s hs).le

lemma zero_valuation_int_part_algebraic_laws : valuation_int_part (0 : Γ) = 0 := by simp [valuation_int_part]

lemma u_shift_eq_mk_zero_neg_one (b : K) (hb : stabilized_up_to_n c b) : H.u b (z - ι b) = mk 0 (-1) := by
  have h1 := (H.place b hb).2
  have h0 : H.u b (z - ι b) ≠ 0 := by
    intro h; rw [h, zero_valuation_int_part_algebraic_laws] at h1; exact absurd h1 (by norm_num)
  rw [eq_mk_of_ne_zero _ h0, (H.place b hb).1.1, h1]

lemma u_shift_lt_one (b : K) (hb : stabilized_up_to_n c b) : H.u b (z - ι b) < 1 := by
  rw [u_shift_eq_mk_zero_neg_one H b hb, ← mk_zero_zero_eq_one_value_group_mk_and_polynomial_valuation]
  apply lt_of_not_ge
  rw [gamma_mk_le_iff_gamma_ordered_group_construction]
  rintro (h | ⟨-, h⟩) <;> norm_num at h

lemma u_z_le_one (b : K) (hb : stabilized_up_to_n c b) : H.u b z ≤ 1 := by
  have := (H.u b).map_add_le (u_shift_lt_one H b hb).le (u_le_one_x H b hb b)
  rwa [sub_add_cancel] at this

lemma u_shift_distinct_eq_one (b : K) (hb : stabilized_up_to_n c b) (r : K) (hr : r ≠ b) : H.u b (z - ι r) = 1 := by
  have : z - ι r = (z - ι b) + ι (b - r) := by rw [map_sub]; ring
  rw [this, (H.u b).map_add_eq_of_lt_right, u_of_nonzero_embedded_eq_one H b hb _ (sub_ne_zero.mpr hr.symm)]
  rw [u_of_nonzero_embedded_eq_one H b hb _ (sub_ne_zero.mpr hr.symm)]
  exact u_shift_lt_one H b hb

lemma u_le_one_of_mul_sq_le_one (b : K) (hb : stabilized_up_to_n c b) (B : F) (h : H.u b ((z - ι b) * B ^ 2) ≤ 1) : H.u b B ≤ 1 := by
  by_cases hB : B = 0
  · rw [hB, map_zero]; exact zero_le
  have h0 : H.u b B ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hB
  rw [map_mul, map_pow, u_shift_eq_mk_zero_neg_one H b hb, eq_mk_of_ne_zero _ h0, (H.place b hb).1.1, sq, gamma_mk_mul_gamma_ordered_group_construction, gamma_mk_mul_gamma_ordered_group_construction,
    ← mk_zero_zero_eq_one_value_group_mk_and_polynomial_valuation, gamma_mk_le_iff_gamma_ordered_group_construction] at h
  rw [eq_mk_of_ne_zero _ h0, (H.place b hb).1.1, ← mk_zero_zero_eq_one_value_group_mk_and_polynomial_valuation, gamma_mk_le_iff_gamma_ordered_group_construction]
  rcases h with h | ⟨-, h⟩
  · norm_num at h
  · right; constructor
    · rfl
    · omega


lemma norm_two_le_one : ‖(2 : K)‖ ≤ 1 := by
  have := IsUltrametricDist.norm_natCast_le_one K 2
  simpa using this

lemma valuation_v_le_one (a ρ : K) : H.v a ρ 2 ≤ 1 := by
  have := v_le_one_of_norm_le_one H a ρ 2 norm_two_le_one
  rwa [map_ofNat] at this

lemma valuation_u_le_one (b : K) (hb : stabilized_up_to_n c b) : H.u b 2 ≤ 1 := by
  have := u_le_one_x H b hb 2
  rwa [map_ofNat] at this

def embed_square (h : F) : triple_over_field F := ⟨h, 0, 0⟩

lemma val_embed_square_eq_sq (t h : F) : val t (embed_square h) = h ^ 2 := by simp [val, embed_square]

lemma le_embed_square (t : F) (w : Valuation F Γ) (h : F) : Le t w (embed_square h) (w (h ^ 2)) := by
  refine ⟨le_rfl, ?_, ?_⟩ <;> simp [embed_square]

def valuation_structure_valuation_core_properties (a : K) (option_condition : Set K) (y : F) : Prop := ∃ x : triple_over_field F, val (z - ι a) x = y ∧
  (∀ ρ, good_sequence_properties c a ρ → Le (z - ι a) (H.v a ρ) x (H.v a ρ y)) ∧
  (stabilized_up_to_n c a → Le (z - ι a) (H.u a) x (H.u a y)) ∧
  ∀ b, stabilized_up_to_n c b → b ∉ option_condition → Le (z - ι a) (H.u b) x 1

lemma bounded_pred_subset_mono (a : K) (option_condition h_option_set : Set K) (hb : option_condition ⊆ h_option_set) (y : F) (h : valuation_structure_valuation_core_properties H a option_condition y) :
    valuation_structure_valuation_core_properties H a h_option_set y := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  exact ⟨x, h1, h2, h3, fun b hb1 hb2 => h4 b hb1 (fun h' => hb2 (hb h'))⟩

lemma bounded_pred_mul (a : K) (option_condition : Set K) (y y' : F) (h : valuation_structure_valuation_core_properties H a option_condition y) (h' : valuation_structure_valuation_core_properties H a option_condition y') :
    valuation_structure_valuation_core_properties H a option_condition (y * y') := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  obtain ⟨x', h_coeff_eq_9, h2', h_g3_fixed, h_a4_ne_zero⟩ := h'
  refine ⟨triple_mul (z - ι a) x x', by rw [val_mul_on_sub, h1, h_coeff_eq_9], fun ρ hρ => ?_, fun ha => ?_,
    fun b hb hb' => ?_⟩
  · rw [map_mul]; exact le_triple_mul_bound _ (valuation_v_le_one H a ρ) _ _ _ _ (h2 ρ hρ) (h2' ρ hρ)
  · rw [map_mul]; exact le_triple_mul_bound _ (valuation_u_le_one H a ha) _ _ _ _ (h3 ha) (h_g3_fixed ha)
  · rw [← one_mul (1 : Γ)]; exact le_triple_mul_bound _ (valuation_u_le_one H b hb) _ _ _ _ (h4 b hb hb') (h_a4_ne_zero b hb hb')

lemma bounded_pred_of_square (a : K) (option_condition : Set K) (h : F) (hh : ∀ b, stabilized_up_to_n c b → b ∉ option_condition → H.u b h ≤ 1) :
    valuation_structure_valuation_core_properties H a option_condition (h ^ 2) := by
  refine ⟨embed_square h, val_embed_square_eq_sq _ _, fun ρ _ => le_embed_square _ _ _, fun _ => le_embed_square _ _ _,
    fun b hb hb' => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [embed_square]; rw [map_pow]; exact pow_le_one' (hh b hb hb') 2
  · simp [embed_square]
  · simp [embed_square]

lemma bounded_pred_empty_embed (a s : K) : valuation_structure_valuation_core_properties H a ∅ (ι s) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq s two_pos
  have : ι s = (ι r) ^ 2 := by rw [← map_pow, hr]
  rw [this]; exact bounded_pred_of_square H a ∅ (ι r) (fun b hb _ => u_le_one_x H b hb r)

lemma bounded_pred_one (a : K) (option_condition : Set K) : valuation_structure_valuation_core_properties H a option_condition 1 := by
  have := bounded_pred_of_square H a option_condition 1 (fun b _ _ => by rw [map_one])
  rwa [one_pow] at this

lemma bounded_pred_linear_factor (a r : K) : valuation_structure_valuation_core_properties H a ∅ (z - ι r) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a - r) two_pos
  refine ⟨⟨ι s, 1, 0⟩, ?_, ?_, ?_, ?_⟩
  · simp only [val]; rw [← map_pow, hs, map_sub]; ring
  · intro ρ hρ
    obtain ⟨h1, h2⟩ := v_shift_lower_bounds H a ρ r hρ
    refine ⟨?_, ?_, ?_⟩
    · show H.v a ρ ((ι s) ^ 2) ≤ _
      rw [← map_pow, hs]; exact h1
    · show H.v a ρ ((z - ι a) * 1 ^ 2) ≤ _
      rw [one_pow, mul_one, v_shift_eq_v_rho H a ρ hρ]; exact h2
    · show H.v a ρ 0 ≤ _
      rw [map_zero]; exact zero_le
  · intro ha
    by_cases hra : r = a
    · subst hra
      refine ⟨?_, ?_, ?_⟩
      · show H.u r ((ι s) ^ 2) ≤ _
        rw [← map_pow, hs, sub_self, map_zero, map_zero]; exact zero_le
      · show H.u r ((z - ι r) * 1 ^ 2) ≤ _
        rw [one_pow, mul_one]
      · show H.u r 0 ≤ _
        rw [map_zero]; exact zero_le
    · rw [u_shift_distinct_eq_one H a ha r hra]
      refine ⟨?_, ?_, ?_⟩
      · show H.u a ((ι s) ^ 2) ≤ _
        rw [← map_pow]; exact u_le_one_x H a ha _
      · show H.u a ((z - ι a) * 1 ^ 2) ≤ _
        rw [one_pow, mul_one]; exact (u_shift_lt_one H a ha).le
      · show H.u a 0 ≤ _
        rw [map_zero]; exact zero_le
  · intro b hb _
    refine ⟨?_, ?_, ?_⟩
    · show H.u b ((ι s) ^ 2) ≤ _
      rw [← map_pow]; exact u_le_one_x H b hb _
    · show H.u b ((z - ι a) * 1 ^ 2) ≤ _
      rw [one_pow, mul_one]; exact (H.u b).map_sub_le (u_z_le_one H b hb) (u_le_one_x H b hb a)
    · show H.u b 0 ≤ _
      rw [map_zero]; exact zero_le

lemma bounded_pred_inverse_linear (a r : K) (hz : z - ι r ≠ 0) : valuation_structure_valuation_core_properties H a {r} (z - ι r)⁻¹ := by
  have := bounded_pred_mul H a {r} _ _ (bounded_pred_subset_mono H a ∅ {r} (Set.empty_subset _) _ (bounded_pred_linear_factor H a r))
    (bounded_pred_of_square H a {r} (z - ι r)⁻¹ (fun b hb commutator_in_r => by
      rw [map_inv₀, u_shift_distinct_eq_one H b hb r (fun h => commutator_in_r (by rw [h]; rfl)), inv_one]))
  rwa [sq, ← mul_assoc, mul_inv_cancel₀ hz, one_mul] at this

lemma bounded_pred_multiset_prod (a : K) (option_condition : Set K) (m : Multiset F) (hm : ∀ y ∈ m, valuation_structure_valuation_core_properties H a option_condition y) :
    valuation_structure_valuation_core_properties H a option_condition m.prod :=
  Multiset.prod_induction _ m (fun y y' h h' => bounded_pred_mul H a option_condition y y' h h') (bounded_pred_one H a option_condition) hm

lemma aeval_factorization_value_group_triple_and_valuation_bounds (P : Polynomial K) : Polynomial.aeval z P =
    ι P.leadingCoeff * (P.roots.map (fun r => z - ι r)).prod := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun r _ => ?_
  simp

lemma bounded_pred_aeval (a : K) (P : Polynomial K) : valuation_structure_valuation_core_properties H a ∅ (Polynomial.aeval z P) := by
  rw [aeval_factorization_value_group_triple_and_valuation_bounds]
  refine bounded_pred_mul H a ∅ _ _ (bounded_pred_empty_embed H a _) (bounded_pred_multiset_prod H a ∅ _ fun y hy => ?_)
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hy
  exact bounded_pred_linear_factor H a r

lemma aeval_inverse_valuation_bound (a : K) (Q : Polynomial K) (hz : ∀ r, z - ι r ≠ 0) :
    valuation_structure_valuation_core_properties H a {r | r ∈ Q.roots} (Polynomial.aeval z Q)⁻¹ := by
  rw [aeval_factorization_value_group_triple_and_valuation_bounds, mul_inv, ← map_inv₀, ← Multiset.prod_map_inv]
  refine bounded_pred_mul H a _ _ _ (bounded_pred_subset_mono H a ∅ _ (Set.empty_subset _) _ (bounded_pred_empty_embed H a _))
    (bounded_pred_multiset_prod H a _ _ fun y hy => ?_)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
  exact bounded_pred_subset_mono H a {r} _ (by simpa using hr) _ (bounded_pred_inverse_linear H a r (hz r))

section
variable {w : Valuation F Γ}

lemma valuation_mul_sub_lt_one {a b a' b' : F} (ha : w a ≤ 1) (hb' : w b' ≤ 1) (h1 : w (a - a') < 1)
    (h2 : w (b - b') < 1) : w (a * b - a' * b') < 1 := by
  have : a * b - a' * b' = a * (b - b') + b' * (a - a') := by ring
  rw [this]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_left ha _) (by rw [one_mul]; exact h2)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_left hb' _) (by rw [one_mul]; exact h1)

lemma valuation_pow_sub_lt_one {a b : F} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : w (a - b) < 1) (n : ℕ) :
    w (a ^ n - b ^ n) < 1 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self, map_zero]; exact zero_lt_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact valuation_mul_sub_lt_one (by rw [map_pow]; exact pow_le_one' ha n) hb ih h

lemma valuation_prod_pow_sub_lt_one (X Y : Fin 3 → F) (hX : ∀ i, w (X i) ≤ 1) (hY : ∀ i, w (Y i) ≤ 1)
    (h : ∀ i, w (X i - Y i) < 1) (e : Fin 3 → ℕ) :
    w (∏ i, X i ^ e i - ∏ i, Y i ^ e i) < 1 := by
  simp only [Fin.prod_univ_three]
  have p1 : ∀ i, w (X i ^ e i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hX i) _
  have p2 : ∀ i, w (Y i ^ e i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hY i) _
  have d : ∀ i, w (X i ^ e i - Y i ^ e i) < 1 := fun i => valuation_pow_sub_lt_one (hX i) (hY i) (h i) _
  refine valuation_mul_sub_lt_one (by rw [map_mul]; exact mul_le_one' (p1 0) (p1 1)) (p2 2) ?_ (d 2)
  exact valuation_mul_sub_lt_one (p1 0) (p2 1) (d 0) (d 1)

lemma valuation_sum_prod_sub_lt_one {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (X : Fin 3 → F) (y : Fin 3 → K) (hX : ∀ i, w (X i) ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : ∀ i, w (X i - ι (y i)) < 1) (hw : ∀ s : K, ‖s‖ ≤ 1 → w (ι s) ≤ 1) :
    w (∑ j ∈ s, ι (cf j) * ∏ i, X i ^ e j i - ι (∑ j ∈ s, cf j * ∏ i, y i ^ e j i)) < 1 := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply w.map_sum_lt' zero_lt_one
  intro j _
  rw [map_mul, map_prod, ← mul_sub, map_mul]
  simp only [map_pow]
  refine lt_of_le_of_lt (mul_le_mul_left (hw _ (hc j)) _) ?_
  rw [one_mul]
  exact valuation_prod_pow_sub_lt_one X (fun i => ι (y i)) hX (fun i => hw _ (hy i)) h (e j)

lemma valuation_sum_prod_le_one {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (X : Fin 3 → F) (hX : ∀ i, w (X i) ≤ 1) (hw : ∀ s : K, ‖s‖ ≤ 1 → w (ι s) ≤ 1) :
    w (∑ j ∈ s, ι (cf j) * ∏ i, X i ^ e j i) ≤ 1 := by
  apply w.map_sum_le
  intro j _
  rw [map_mul, map_prod]
  exact mul_le_one' (hw _ (hc j)) (Finset.prod_le_one fun i _ => by
    rw [map_pow]; exact pow_le_one' (hX i) _)
end

lemma norm_sum_prod_lt_one {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (y : Fin 3 → K) (hy : ∀ i, ‖y i‖ < 1) (hs : ∀ j ∈ s, ‖cf j‖ < 1 ∨ e j ≠ 0) :
    ‖∑ j ∈ s, cf j * ∏ i, y i ^ e j i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with rfl | kernel_nonzero_3
  · simp
  obtain ⟨j, hj, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty kernel_nonzero_3
    (fun j => cf j * ∏ i, y i ^ e j i)
  refine lt_of_le_of_lt hle ?_
  rw [norm_mul, norm_prod]
  simp only [norm_pow]
  have padic_val_bound : ∀ t : Finset (Fin 3), ∏ i ∈ t, ‖y i‖ ^ e j i ≤ 1 := fun t =>
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (norm_nonneg _) _)
      (fun i _ => pow_le_one₀ (norm_nonneg _) (hy i).le)
  have hnn : ∀ t : Finset (Fin 3), 0 ≤ ∏ i ∈ t, ‖y i‖ ^ e j i := fun t =>
    Finset.prod_nonneg (fun i _ => pow_nonneg (norm_nonneg _) _)
  rcases hs j hj with h | h
  · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h (padic_val_bound _)
  · obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Function.ne_iff.mp h
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    refine mul_lt_one_of_nonneg_of_lt_one_right (hc j)
      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (hnn _)) ?_
    exact mul_lt_one_of_nonneg_of_lt_one_left (pow_nonneg (norm_nonneg _) _)
      (pow_lt_one₀ (norm_nonneg _) (hy i0) kernel_preservation_bounded_height_polynomials_and_eigenform_exi) (padic_val_bound _)

lemma mvpolynomial_aeval_expand (X : Fin 3 → F) (B : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval X B = ∑ d ∈ B.support, ι (B.coeff d) * ∏ i, X i ^ d i := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']

def compatible_valuation_value_group_triple_and_valuation_bounds (a : K) (w : Valuation F Γ) : Prop :=
  (∃ ρ, good_sequence_properties c a ρ ∧ w = H.v a ρ) ∨ (∃ b, stabilized_up_to_n c b ∧ w = H.u b)

lemma compatible_valuation_embedding_le_one (a : K) {w : Valuation F Γ} (hw : compatible_valuation_value_group_triple_and_valuation_bounds H a w) (s : K) (hs : ‖s‖ ≤ 1) :
    w (ι s) ≤ 1 := by
  rcases hw with ⟨ρ, -, rfl⟩ | ⟨b, hb, rfl⟩
  · exact v_le_one_of_norm_le_one H a ρ s hs
  · exact u_le_one_x H b hb s

lemma compatible_valuation_embedding_eq_one (a : K) {w : Valuation F Γ} (hw : compatible_valuation_value_group_triple_and_valuation_bounds H a w) (s : K) (hs : ‖s‖ = 1) :
    w (ι s) = 1 := by
  rcases hw with ⟨ρ, -, rfl⟩ | ⟨b, hb, rfl⟩
  · exact v_eq_one_of_norm_eq_one H a ρ s hs
  · exact u_of_nonzero_embedded_eq_one H b hb s (by rintro rfl; simp at hs)

lemma compatible_valuation_two_le_one (a : K) {w : Valuation F Γ} (hw : compatible_valuation_value_group_triple_and_valuation_bounds H a w) : w 2 ≤ 1 := by
  have := compatible_valuation_embedding_le_one H a hw 2 norm_two_le_one
  rwa [map_ofNat] at this

lemma v_type_condition_norm_lt_one {a ρ : K} (hA : good_sequence_properties c a ρ) : ‖a‖ < 1 := by
  rcases hA.1 with h | rfl
  · exact h.1
  · simp

lemma v_type_valuation_z_lt_one (a ρ : K) (hA : good_sequence_properties c a ρ) : H.v a ρ z < 1 := by
  have := (H.v a ρ).map_add_lt (show H.v a ρ (z - ι a) < 1 by
      rw [v_shift_eq_v_rho H a ρ hA]; exact v_lt_one_of_norm_lt_one H a ρ ρ hA.2.2.1)
    (v_lt_one_of_norm_lt_one H a ρ a (v_type_condition_norm_lt_one hA))
  rwa [sub_add_cancel] at this

lemma v_type_valuation_c_over_z_lt_one (a ρ : K) (hA : good_sequence_properties c a ρ) : H.v a ρ (ι c / z) < 1 := by
  obtain ⟨l1, height_2_decomposition⟩ := v_shift_lower_bounds H a ρ 0 hA
  simp only [sub_zero, map_zero] at l1 height_2_decomposition
  have hc : H.v a ρ (ι c) < H.v a ρ z := by
    rcases le_total ‖a‖ ‖ρ‖ with h | h
    · have h3 := hA.2.2.2
      rw [max_eq_right h] at h3
      exact lt_of_lt_of_le (v_strictly_increasing_in_norm H a ρ c ρ h3) height_2_decomposition
    · have h3 := hA.2.2.2
      rw [max_eq_left h] at h3
      exact lt_of_lt_of_le (v_strictly_increasing_in_norm H a ρ c a h3) l1
  have hz : H.v a ρ z ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
  rw [map_div₀]
  apply lt_of_not_ge
  intro h1
  have := mul_le_mul_left h1 (H.v a ρ z)
  rw [one_mul, div_mul_cancel₀ _ hz] at this
  exact absurd hc (not_lt.mpr this)


lemma le_monotone_in_bound_value_group_triple_and_valuation_bounds (t : F) (w : Valuation F Γ) (x : triple_over_field F) (m m' : Γ) (h : Le t w x m) (hm : m ≤ m') :
    Le t w x m' := ⟨h.1.trans hm, h.2.1.trans hm, h.2.2.trans hm⟩

def alg_closed_sqrt (s : K) : K := (IsAlgClosed.exists_pow_nat_eq s two_pos).choose

lemma alg_closed_sqrt_sq (s : K) : alg_closed_sqrt s ^ 2 = s := (IsAlgClosed.exists_pow_nat_eq s two_pos).choose_spec

lemma alg_closed_sqrt_norm_le_one (s : K) (hs : ‖s‖ ≤ 1) : ‖alg_closed_sqrt s‖ ≤ 1 := by
  have : ‖alg_closed_sqrt s‖ ^ 2 ≤ 1 := by rw [← norm_pow, alg_closed_sqrt_sq]; exact hs
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

def integral_at_point (a : K) (y : F) : Prop :=
  ∃ x : triple_over_field F, val (z - ι a) x = y ∧ ∀ w, compatible_valuation_value_group_triple_and_valuation_bounds H a w → Le (z - ι a) w x 1

lemma integral_at_point_mul (a : K) {y y' : F} (h : integral_at_point H a y) (h' : integral_at_point H a y') : integral_at_point H a (y * y') := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨x', h_coeff_eq_9, h2'⟩ := h'
  refine ⟨triple_mul _ x x', by rw [val_mul_on_sub, h1, h_coeff_eq_9], fun w hw => ?_⟩
  rw [← one_mul (1 : Γ)]; exact le_triple_mul_bound _ (compatible_valuation_two_le_one H a hw) _ _ _ _ (h2 w hw) (h2' w hw)

lemma integral_at_point_add (a : K) {y y' : F} (h : integral_at_point H a y) (h' : integral_at_point H a y') : integral_at_point H a (y + y') := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨x', h_coeff_eq_9, h2'⟩ := h'
  exact ⟨triple_add _ x x', by rw [triple_val_add, h1, h_coeff_eq_9], fun w hw =>
    le_triple_add_bound _ (compatible_valuation_two_le_one H a hw) _ _ _ (h2 w hw) (h2' w hw)⟩

lemma integral_at_point_sq (a : K) (h : F) (hh : ∀ w, compatible_valuation_value_group_triple_and_valuation_bounds H a w → w h ≤ 1) : integral_at_point H a (h ^ 2) :=
  ⟨embed_square h, val_embed_square_eq_sq _ _, fun w hw => le_monotone_in_bound_value_group_triple_and_valuation_bounds _ _ _ _ _ (le_embed_square _ _ _)
    (by rw [map_pow]; exact pow_le_one' (hh w hw) 2)⟩

lemma integral_at_point_zero (a : K) : integral_at_point H a 0 := by
  have := integral_at_point_sq H a 0 (fun w _ => by rw [map_zero]; exact zero_le)
  rwa [sq, mul_zero] at this

lemma integral_at_point_one (a : K) : integral_at_point H a 1 := by
  have := integral_at_point_sq H a 1 (fun w _ => by rw [map_one])
  rwa [one_pow] at this

lemma integral_at_point_of_norm_le_one (a s : K) (hs : ‖s‖ ≤ 1) : integral_at_point H a (ι s) := by
  have := integral_at_point_sq H a (ι (alg_closed_sqrt s)) (fun w hw => compatible_valuation_embedding_le_one H a hw _ (alg_closed_sqrt_norm_le_one s hs))
  rwa [← map_pow, alg_closed_sqrt_sq] at this

lemma integral_at_point_finset_sum (a : K) {J : Type} (s : Finset J) (f : J → F) (h : ∀ j ∈ s, integral_at_point H a (f j)) :
    integral_at_point H a (∑ j ∈ s, f j) :=
  Finset.sum_induction f (integral_at_point H a) (fun _ _ => integral_at_point_add H a) (integral_at_point_zero H a) h

lemma integral_at_point_finset_prod (a : K) {J : Type} (s : Finset J) (f : J → F) (h : ∀ j ∈ s, integral_at_point H a (f j)) :
    integral_at_point H a (∏ j ∈ s, f j) :=
  Finset.prod_induction f (integral_at_point H a) (fun _ _ => integral_at_point_mul H a) (integral_at_point_one H a) h

lemma integral_at_point_pow (a : K) {y : F} (h : integral_at_point H a y) (n : ℕ) : integral_at_point H a (y ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact integral_at_point_one H a
  | succ n ih => rw [pow_succ]; exact integral_at_point_mul H a ih h

lemma integral_at_point_inv (a : K) {y : F} (h : integral_at_point H a y) (h1 : ∀ w, compatible_valuation_value_group_triple_and_valuation_bounds H a w → w y = 1) : integral_at_point H a y⁻¹ := by
  by_cases hy : y = 0
  · rw [hy, inv_zero]; exact integral_at_point_zero H a
  have := integral_at_point_mul H a h (integral_at_point_sq H a y⁻¹ (fun w hw => by rw [map_inv₀, h1 w hw, inv_one]))
  rwa [sq, ← mul_assoc, mul_inv_cancel₀ hy, one_mul] at this

def sqrt_val_element (a : K) : triple_over_field F := ⟨ι (alg_closed_sqrt a), 1, 0⟩

lemma sqrt_val_element_val (a : K) : val (z - ι a) (sqrt_val_element a) = z := by
  simp only [val, sqrt_val_element]; rw [← map_pow, alg_closed_sqrt_sq]; ring

lemma valuation_z_minus_embedding_bounded (a : K) {w : Valuation F Γ} (hw : compatible_valuation_value_group_triple_and_valuation_bounds H a w) : w (z - ι a) ≤ 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [v_shift_eq_v_rho H a ρ hρ]; exact v_le_one_of_norm_le_one H a ρ ρ hρ.2.2.1.le
  · exact (H.u b).map_sub_le (u_z_le_one H b hb) (u_le_one_x H b hb a)

lemma integral_element_for_unit_norm (a : K) (ha : ‖a‖ ≤ 1) : integral_at_point H a z :=
  ⟨sqrt_val_element a, sqrt_val_element_val a, fun w hw =>
    ⟨by rw [map_pow]; exact pow_le_one' (compatible_valuation_embedding_le_one H a hw _ (alg_closed_sqrt_norm_le_one a ha)) 2,
    by simp only [sqrt_val_element]; rw [one_pow, mul_one]; exact valuation_z_minus_embedding_bounded H a hw, by simp [sqrt_val_element]⟩⟩

lemma valuation_z_minus_embedding_le (a : K) (hc : c ≠ 0) {w : Valuation F Γ} (hw : compatible_valuation_value_group_triple_and_valuation_bounds H a w) :
    Le (z - ι a) w (sqrt_val_element a) (w z) := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · obtain ⟨l1, height_2_decomposition⟩ := v_shift_lower_bounds H a ρ 0 hρ
    simp only [sub_zero, map_zero] at l1 height_2_decomposition
    refine ⟨by simp only [sqrt_val_element]; rw [← map_pow, alg_closed_sqrt_sq]; exact l1, ?_, by simp [sqrt_val_element]⟩
    simp only [sqrt_val_element]; rw [one_pow, mul_one, v_shift_eq_v_rho H a ρ hρ]; exact height_2_decomposition
  · have corollary_Q : b ≠ 0 := by
      rintro rfl; rcases hb.2 with h | h
      · exact hc h
      · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
    have coordinate_satisfies_H : H.u b z = 1 := by simpa using u_shift_distinct_eq_one H b hb 0 corollary_Q.symm
    rw [coordinate_satisfies_H]
    refine ⟨by simp only [sqrt_val_element]; rw [map_pow]; exact pow_le_one' (u_le_one_x H b hb _) 2, ?_, by simp [sqrt_val_element]⟩
    simp only [sqrt_val_element]; rw [one_pow, mul_one]; exact (H.u b).map_sub_le (u_z_le_one H b hb) (u_le_one_x H b hb a)

lemma valuation_c_over_z_bounded (a : K) {w : Valuation F Γ} (hw : compatible_valuation_value_group_triple_and_valuation_bounds H a w) : w (ι c / z) ≤ 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · exact (v_type_valuation_c_over_z_lt_one H a ρ hρ).le
  · by_cases hc : c = 0
    · have e0 : ι c / z = 0 := by rw [hc, map_zero, zero_div]
      rw [e0, map_zero]; exact zero_le
    have corollary_Q : b ≠ 0 := by
      rintro rfl; rcases hb.2 with h | h
      · exact hc h
      · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
    have coordinate_satisfies_H : H.u b z = 1 := by simpa using u_shift_distinct_eq_one H b hb 0 corollary_Q.symm
    rw [map_div₀, coordinate_satisfies_H, div_one]; exact u_le_one_x H b hb c

lemma integral_element_for_c_over_z (a : K) (hz : z ≠ 0) : integral_at_point H a (ι c / z) := by
  by_cases hc : c = 0
  · have e0 : ι c / z = 0 := by rw [hc, map_zero, zero_div]
    rw [e0]; exact integral_at_point_zero H a
  have e : ι c / z = z * (ι (alg_closed_sqrt c) / z) ^ 2 := by
    rw [div_pow, ← map_pow, alg_closed_sqrt_sq]; field_simp
  refine ⟨triple_mul _ (sqrt_val_element a) (embed_square (ι (alg_closed_sqrt c) / z)), by rw [val_mul_on_sub, sqrt_val_element_val, val_embed_square_eq_sq, ← e], fun w hw => ?_⟩
  refine le_monotone_in_bound_value_group_triple_and_valuation_bounds _ _ _ _ _ (le_triple_mul_bound _ (compatible_valuation_two_le_one H a hw) _ _ _ _ (valuation_z_minus_embedding_le H a hc hw) (le_embed_square _ _ _)) ?_
  rw [← map_mul, ← e]; exact valuation_c_over_z_bounded H a hw

def e2 (m : Fin 3 →₀ ℕ) : Fin 3 → ℕ := ![m 0, m 1, 2 * (m 2 / 2)]

def odd_part_eval_in_F (Ψ : MvPolynomial (Fin 3) K) (X : Fin 3 → F) : F :=
  ∑ m ∈ Ψ.support.filter (fun m => m 2 % 2 = 1), ι (Ψ.coeff m) * ∏ i, X i ^ e2 m i

def odd_part_eval_in_K (Ψ : MvPolynomial (Fin 3) K) (y : Fin 3 → K) : K :=
  ∑ m ∈ Ψ.support.filter (fun m => m 2 % 2 = 1), Ψ.coeff m * ∏ i, y i ^ e2 m i


variable {η : F} (hf : H.tendsto_cubic_bound η)
include hf

lemma approximation_by_small_elements (a : K) {w : Valuation F Γ} (hw : compatible_valuation_value_group_triple_and_valuation_bounds H a w) : ∃ y : Fin 3 → K, (∀ i, ‖y i‖ < 1) ∧
    ∀ i, w (![z, ι c / z, η] i - ι (y i)) < 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · refine ⟨fun _ => 0, fun _ => by simp, fun i => ?_⟩
    fin_cases i
    · simpa using v_type_valuation_z_lt_one H a ρ hρ
    · simpa using v_type_valuation_c_over_z_lt_one H a ρ hρ
    · simpa using hf.small a ρ hρ
  · obtain ⟨s, hs, h_choice_4⟩ := hf.value b hb
    by_cases hc : c = 0
    · refine ⟨![b, 0, s], fun i => ?_, fun i => ?_⟩
      · fin_cases i
        · simpa using hb.1
        · simp
        · simpa using hs
      · fin_cases i
        · simpa using u_shift_lt_one H b hb
        · simp [hc]
        · simpa using h_choice_4
    have hcb : ‖c‖ < ‖b‖ := hb.2.resolve_left hc
    have corollary_Q : b ≠ 0 := by rintro rfl; simp at hcb; exact absurd hcb (not_lt.mpr (norm_nonneg c))
    have coordinate_satisfies_H : H.u b z = 1 := by simpa using u_shift_distinct_eq_one H b hb 0 corollary_Q.symm
    have norm_nonneg_z : z ≠ 0 := by
      intro h
      have h2 : H.u b z = 0 := (Valuation.zero_iff _).mpr h
      rw [coordinate_satisfies_H] at h2; exact one_ne_zero h2
    refine ⟨![b, c / b, s], fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · simpa using hb.1
      · show ‖c / b‖ < 1
        rw [norm_div, div_lt_one (norm_pos_iff.mpr corollary_Q)]; exact hcb
      · simpa using hs
    · fin_cases i
      · simpa using u_shift_lt_one H b hb
      · show H.u b (ι c / z - ι (c / b)) < 1
        have e : ι c / z - ι (c / b) = -(ι (c / b)) * (z - ι b) / z := by
          have : (ι b) ≠ 0 := (map_ne_zero _).mpr corollary_Q
          rw [map_div₀]; field_simp; ring
        rw [e, map_div₀, map_mul, Valuation.map_neg, coordinate_satisfies_H, div_one,
          u_of_nonzero_embedded_eq_one H b hb _ (div_ne_zero hc corollary_Q), one_mul]
        exact u_shift_lt_one H b hb
      · simpa using h_choice_4

lemma valuation_of_triple_bounded (a : K) {w : Valuation F Γ} (hw : compatible_valuation_value_group_triple_and_valuation_bounds H a w) (i : Fin 3) :
    w (![z, ι c / z, η] i) ≤ 1 := by
  obtain ⟨y, hy, h⟩ := approximation_by_small_elements H hf a hw
  have := w.map_add_le (h i).le (compatible_valuation_embedding_le_one H a hw (y i) (hy i).le)
  rwa [sub_add_cancel] at this


lemma aeval_integral_polynomial_bounded (a : K) {w : Valuation F Γ} (hw : compatible_valuation_value_group_triple_and_valuation_bounds H a w) (B : MvPolynomial (Fin 3) K)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) : w (MvPolynomial.aeval ![z, ι c / z, η] B) ≤ 1 := by
  rw [mvpolynomial_aeval_expand]
  exact valuation_sum_prod_le_one B.support (fun d => B.coeff d) hB (fun d => ⇑d) _ (valuation_of_triple_bounded H hf a hw)
    (compatible_valuation_embedding_le_one H a hw)

lemma aeval_integral_polynomial_equals_one (a : K) {w : Valuation F Γ} (hw : compatible_valuation_value_group_triple_and_valuation_bounds H a w) (B : MvPolynomial (Fin 3) K)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (h0 : ‖B.coeff 0‖ = 1) :
    w (MvPolynomial.aeval ![z, ι c / z, η] B) = 1 := by
  obtain ⟨y, hy, hres⟩ := approximation_by_small_elements H hf a hw
  have hd := valuation_sum_prod_sub_lt_one B.support (fun d => B.coeff d) hB (fun d => ⇑d) _ y (valuation_of_triple_bounded H hf a hw)
    (fun i => (hy i).le) hres (compatible_valuation_embedding_le_one H a hw)
  set S := ∑ d ∈ B.support, B.coeff d * ∏ i, y i ^ d i with hS
  have zero_in_ball_2 : (0 : Fin 3 →₀ ℕ) ∈ B.support := MvPolynomial.mem_support_iff.mpr (by
    intro h; rw [h, norm_zero] at h0; exact zero_ne_one h0)
  have hn : ‖S‖ = 1 := by
    rw [hS, Finset.sum_eq_add_sum_sdiff_singleton_of_mem zero_in_ball_2]
    have hr := norm_sum_prod_lt_one (B.support \ {0}) (fun d => B.coeff d) hB (fun d => ⇑d) y hy (fun d hd => by
      right; rw [Ne, Finsupp.coe_eq_zero]
      exact (Finset.mem_sdiff.mp hd).2 ∘ Finset.mem_singleton.mpr)
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h0]; exact hr.ne'), h0]
    exact max_eq_left hr.le
  rw [← mvpolynomial_aeval_expand] at hd
  have := (w).map_add_eq_of_lt_right (x := MvPolynomial.aeval ![z, ι c / z, η] B - ι S)
    (y := ι S) (by rw [compatible_valuation_embedding_eq_one H a hw S hn]; exact hd)
  rwa [sub_add_cancel, compatible_valuation_embedding_eq_one H a hw S hn] at this

omit hf in
lemma product_expansion_triple (e : Fin 3 → ℕ) :
    ∏ i, ![z, ι c / z, η] i ^ e i = z ^ e 0 * (ι c / z) ^ e 1 * η ^ e 2 := by
  simp [Fin.prod_univ_three]

omit hf in
lemma aeval_decomposition_even_odd (Φ : MvPolynomial (Fin 3) K) : MvPolynomial.aeval ![z, ι c / z, η] Φ =
    (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
      ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) +
    η * ∑ m ∈ Φ.support.filter (fun m => m 2 % 2 = 1),
      ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i := by
  rw [mvpolynomial_aeval_expand, ← Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m 2 % 2 = 1),
    add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := (Finset.mem_filter.mp hm).2
    obtain ⟨k, hk⟩ : ∃ k, m 2 = 2 * k := ⟨m 2 / 2, by omega⟩
    rw [product_expansion_triple, product_expansion_triple]
    simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hk, Nat.mul_div_cancel_left k two_pos]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := (Finset.mem_filter.mp hm).2
    obtain ⟨k, hk⟩ : ∃ k, m 2 = 2 * k + 1 := ⟨m 2 / 2, by omega⟩
    have transfer_prop_a : (2 * k + 1) / 2 = k := by omega
    rw [product_expansion_triple, product_expansion_triple]
    simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hk, transfer_prop_a]
    ring

omit hf in
lemma exists_rho_for_small_c (a : K) (ha : stabilized_up_to_n c a ∨ a = 0) (hc1 : ‖c‖ < 1) : ∃ ρ, good_sequence_properties c a ρ := by
  by_cases hc : c = 0
  · obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one K
    exact ⟨x, ha, norm_pos_iff.mp hx0, hx1, by rw [hc, norm_zero]; exact lt_max_of_lt_right hx0⟩
  have hr0 : alg_closed_sqrt c ≠ 0 := by intro h; apply hc; rw [← alg_closed_sqrt_sq c, h]; ring
  have hn : ‖alg_closed_sqrt c‖ ^ 2 = ‖c‖ := by rw [← norm_pow, alg_closed_sqrt_sq]
  have hpos : 0 < ‖alg_closed_sqrt c‖ := norm_pos_iff.mpr hr0
  have hlt : ‖alg_closed_sqrt c‖ < 1 := by
    by_contra h; nlinarith [not_lt.mp h]
  refine ⟨alg_closed_sqrt c, ha, hr0, hlt, lt_max_of_lt_right ?_⟩
  rw [← hn]; nlinarith

variable {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (he : minimal_polynomial_condition_valuation_derivation_framework z c η Φ)
include he

lemma integral_element_coefficient_term (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (m : Fin 3 →₀ ℕ) :
    integral_at_point H a (ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) := by
  rw [product_expansion_triple]
  simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  rw [pow_mul']
  refine integral_at_point_mul H a (integral_at_point_of_norm_le_one H a _ (he.int m)) (integral_at_point_mul H a (integral_at_point_mul H a
    (integral_at_point_pow H a (integral_element_for_unit_norm H a ha) _) (integral_at_point_pow H a (integral_element_for_c_over_z H a hz) _)) (integral_at_point_sq H a _ fun w hw => ?_))
  rw [map_pow]; exact pow_le_one' (by simpa using valuation_of_triple_bounded H hf a hw 2) _

lemma valuation_of_one_minus_cubic_eval_eq_one (a : K) {w : Valuation F Γ} (hw : compatible_valuation_value_group_triple_and_valuation_bounds H a w) :
    w ((1 : F) - odd_part_eval_in_F (p := p) (F := F) Φ (![z, ι c / z, η] : Fin 3 → F)) = 1 := by
  obtain ⟨y, hy, hres⟩ := approximation_by_small_elements H hf a hw
  have moller_character_formula := valuation_sum_prod_sub_lt_one (p := p) (Φ.support.filter (fun m => m 2 % 2 = 1)) (fun m => Φ.coeff m)
    he.int e2 _ y (valuation_of_triple_bounded H hf a hw) (fun i => (hy i).le) hres (compatible_valuation_embedding_le_one H a hw)
  have hd : w (odd_part_eval_in_F (p := p) (F := F) Φ ![z, ι c / z, η] - ι (odd_part_eval_in_K (p := p) Φ y)) < 1 := moller_character_formula
  have hS1 : ‖odd_part_eval_in_K (p := p) Φ y‖ < 1 := norm_sum_prod_lt_one _ (fun m => Φ.coeff m) he.int e2 y hy (fun m hm => by
    by_cases he0 : e2 m = 0
    · left
      have h2 := (Finset.mem_filter.mp hm).2
      have c0 := congrFun he0 0
      have c1 := congrFun he0 1
      have c2 := congrFun he0 2
      simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply] at c0 c1 c2
      have hm1 : m = Finsupp.single 2 1 := by
        ext i; fin_cases i <;> simp <;> omega
      rw [hm1]; exact he.one
    · exact Or.inr he0)
  have h_one_mem_2 : ‖1 - odd_part_eval_in_K (p := p) Φ y‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by
      rw [norm_one, norm_neg]; exact hS1.ne'), norm_one, norm_neg]
    exact max_eq_left hS1.le
  have e : (1 : F) - odd_part_eval_in_F (p := p) (F := F) Φ ![z, ι c / z, η] =
      ι (1 - odd_part_eval_in_K (p := p) Φ y) +
        -(odd_part_eval_in_F (p := p) (F := F) Φ ![z, ι c / z, η] - ι (odd_part_eval_in_K (p := p) Φ y)) := by
    rw [map_sub, map_one]; ring
  rw [e, w.map_add_eq_of_lt_left, compatible_valuation_embedding_eq_one H a hw _ h_one_mem_2]
  rw [Valuation.map_neg, compatible_valuation_embedding_eq_one H a hw _ h_one_mem_2]; exact hd

lemma eta_is_integral_at_a (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, compatible_valuation_value_group_triple_and_valuation_bounds H a w) : integral_at_point H a η := by
  have hsplit : MvPolynomial.aeval ![z, ι c / z, η] Φ =
      (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
        ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) +
      η * odd_part_eval_in_F (p := p) (F := F) Φ ![z, ι c / z, η] := aeval_decomposition_even_odd Φ
  have h1 : ∀ w, compatible_valuation_value_group_triple_and_valuation_bounds H a w → w (1 - odd_part_eval_in_F (p := p) (F := F) Φ ![z, ι c / z, η]) = 1 :=
    fun w hw => valuation_of_one_minus_cubic_eval_eq_one H hf he a hw
  have kernel_nonzero_3 : (1 : F) - odd_part_eval_in_F (p := p) (F := F) Φ ![z, ι c / z, η] ≠ 0 := by
    obtain ⟨w, hw⟩ := hex
    intro h0; have := h1 w hw; rw [h0, map_zero] at this; exact zero_ne_one this
  have hodd : integral_at_point H a (odd_part_eval_in_F (p := p) (F := F) Φ ![z, ι c / z, η]) :=
    integral_at_point_finset_sum H a _ _ fun m _ => integral_element_coefficient_term H hf he a ha hz m
  have heq : η = (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
        ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) *
      (1 - odd_part_eval_in_F (p := p) (F := F) Φ ![z, ι c / z, η])⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ kernel_nonzero_3]
    linear_combination he.root.trans hsplit
  rw [heq]
  refine integral_at_point_mul H a (integral_at_point_finset_sum H a _ _ fun m _ => integral_element_coefficient_term H hf he a ha hz m) (integral_at_point_inv H a ?_ h1)
  have e : (1 : F) - odd_part_eval_in_F (p := p) (F := F) Φ ![z, ι c / z, η] =
      1 + ι (-1) * odd_part_eval_in_F (p := p) (F := F) Φ ![z, ι c / z, η] := by
    rw [map_neg, map_one]; ring
  rw [e]
  exact integral_at_point_add H a (integral_at_point_one H a) (integral_at_point_mul H a (integral_at_point_of_norm_le_one H a _ (by simp)) hodd)

lemma each_entry_of_triple_is_integral (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, compatible_valuation_value_group_triple_and_valuation_bounds H a w) (i : Fin 3) :
    integral_at_point H a (![z, ι c / z, η] i) := by
  fin_cases i
  · exact integral_element_for_unit_norm H a ha
  · exact integral_element_for_c_over_z H a hz
  · exact eta_is_integral_at_a H hf he a ha hz hex

lemma aeval_triple_integral (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, compatible_valuation_value_group_triple_and_valuation_bounds H a w)
    (A : MvPolynomial (Fin 3) K) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    integral_at_point H a (MvPolynomial.aeval ![z, ι c / z, η] A) := by
  rw [mvpolynomial_aeval_expand]
  exact integral_at_point_finset_sum H a _ _ fun d _ => integral_at_point_mul H a (integral_at_point_of_norm_le_one H a _ (hA d))
    (integral_at_point_finset_prod H a _ _ fun i _ => integral_at_point_pow H a (each_entry_of_triple_is_integral H hf he a ha hz hex i) _)

lemma ring_elem_integral_and_bounded (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, compatible_valuation_value_group_triple_and_valuation_bounds H a w) (g : F)
    (hg : g ∈ implies_loc z c η) : integral_at_point H a g ∧ ∀ w, compatible_valuation_value_group_triple_and_valuation_bounds H a w → w g ≤ 1 := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hg
  constructor
  · rw [div_eq_mul_inv]
    exact integral_at_point_mul H a (aeval_triple_integral H hf he a ha hz hex A hA) (integral_at_point_inv H a
      (aeval_triple_integral H hf he a ha hz hex B hB) (fun w hw => aeval_integral_polynomial_equals_one H hf a hw B hB hB0))
  · intro w hw
    rw [map_div₀, aeval_integral_polynomial_equals_one H hf a hw B hB hB0, div_one]
    exact aeval_integral_polynomial_bounded H hf a hw A hA

lemma reflect_or_translate_one (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, compatible_valuation_value_group_triple_and_valuation_bounds H a w) (g : F)
    (hg : g ∈ implies_loc z c η) (hg' : g⁻¹ ∈ implies_loc z c η) (hg0 : g ≠ 0) : ∀ w, compatible_valuation_value_group_triple_and_valuation_bounds H a w → w g = 1 := by
  intro w hw
  have a1 := (ring_elem_integral_and_bounded H hf he a ha hz hex g hg).2 w hw
  have a2 := (ring_elem_integral_and_bounded H hf he a ha hz hex g⁻¹ hg').2 w hw
  rw [map_inv₀] at a2
  have hw0 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
  apply le_antisymm a1
  by_contra hlt
  have := mul_lt_one_of_lt_of_le (not_le.mp hlt) a2
  rw [mul_inv_cancel₀ hw0] at this
  exact lt_irrefl _ this

lemma unit_in_ring_is_equivalent (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, compatible_valuation_value_group_triple_and_valuation_bounds H a w) (g : F)
    (hg : g ∈ implies_loc z c η) (hg' : g⁻¹ ∈ implies_loc z c η) (hg0 : g ≠ 0) : valuation_structure_valuation_core_properties H a ∅ g := by
  obtain ⟨x, hx1, hx2⟩ := (ring_elem_integral_and_bounded H hf he a ha hz hex g hg).1
  have h1 := reflect_or_translate_one H hf he a ha hz hex g hg hg' hg0
  refine ⟨x, hx1, fun ρ hρ => ?_, fun opaque_X_property_from_group_data => ?_, fun b hb _ => hx2 _ (Or.inr ⟨b, hb, rfl⟩)⟩
  · have hw : compatible_valuation_value_group_triple_and_valuation_bounds H a (H.v a ρ) := Or.inl ⟨ρ, hρ, rfl⟩
    rw [h1 _ hw]; exact hx2 _ hw
  · have hw : compatible_valuation_value_group_triple_and_valuation_bounds H a (H.u a) := Or.inr ⟨a, opaque_X_property_from_group_data, rfl⟩
    rw [h1 _ hw]; exact hx2 _ hw

omit hf he in
lemma aeval_nonroot_has_unit_valuation (b : K) (hb : stabilized_up_to_n c b) (P : Polynomial K) (hP : P ≠ 0) (h_poly_eval : b ∉ P.roots) :
    H.u b (Polynomial.aeval z P) = 1 := by
  rw [aeval_factorization_value_group_triple_and_valuation_bounds, map_mul, u_of_nonzero_embedded_eq_one H b hb _ (Polynomial.leadingCoeff_ne_zero.mpr hP), one_mul,
    map_multiset_prod, Multiset.map_map]
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  exact u_shift_distinct_eq_one H b hb r (fun h => h_poly_eval (h ▸ hr))

omit hf he in
lemma aeval_root_has_lt_one_valuation (b : K) (hb : stabilized_up_to_n c b) (Q : Polynomial K) (h_b_ne_zero : b ∈ Q.roots) :
    H.u b (Polynomial.aeval z Q) < 1 := by
  rw [aeval_factorization_value_group_triple_and_valuation_bounds]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h_b_ne_zero
  rw [hs, Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul]
  have h2 : H.u b (s.map fun r => z - ι r).prod ≤ 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_induction (· ≤ 1) _ (fun x y hx hy => mul_le_one' hx hy) le_rfl ?_
    intro x hx
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
    show H.u b (z - ι r) ≤ 1
    exact (H.u b).map_sub_le (u_z_le_one H b hb) (u_le_one_x H b hb r)
  exact lt_of_le_of_lt (mul_le_mul' (u_le_one_x H b hb _) (mul_le_mul' le_rfl h2))
    (by rw [one_mul, mul_one]; exact u_shift_lt_one H b hb)

end

lemma main_gen_properties : prime_two_valuation_decomposition := by
  intro p _ F _ _ D _ z c η Φ H he hf hypothesis_x a ha
  have hz : ∀ r : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F r ≠ 0 := by
    intro r h; apply he.free; rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap r
  have norm_nonneg_z : z ≠ 0 := by simpa using hz 0
  have hex : ∃ w, compatible_valuation_value_group_triple_and_valuation_bounds H a w := by
    obtain ⟨ρ, hρ⟩ := exists_rho_for_small_c a ha H.thin
    exact ⟨_, Or.inl ⟨ρ, hρ, rfl⟩⟩
  have imaginary_part_inequality : ‖a‖ ≤ 1 := by
    rcases ha with h | rfl
    · exact h.1.le
    · simp
  have hpz : ∀ P : Polynomial (PadicAlgCl p), P ≠ 0 → Polynomial.aeval z P ≠ 0 :=
    fun P hP h => he.free ⟨P, hP, h⟩
  have key : ∀ g : F, ∃ x : triple_over_field F, val (z - algebraMap _ F a) x = g ∧
      (∀ ρ, good_sequence_properties c a ρ → Le (z - algebraMap _ F a) (H.v a ρ) x (H.v a ρ g)) ∧
      (stabilized_up_to_n c a → Le (z - algebraMap _ F a) (H.u a) x (H.u a g)) ∧
      ∀ b, stabilized_up_to_n c b → H.u b g ≤ 1 → Le (z - algebraMap _ F a) (H.u b) x 1 := by
    intro g
    by_cases hg : g = 0
    · have e : ∀ w : Valuation F Γ, Le (z - algebraMap _ F a) w (embed_square 0) (w g) := fun w => by
        have := le_embed_square (z - algebraMap _ F a) w 0
        rw [sq, mul_zero] at this; rw [hg]; exact this
      refine ⟨embed_square 0, by rw [val_embed_square_eq_sq, hg]; ring, fun ρ _ => e _, fun _ => e _, fun b _ hgb => ?_⟩
      exact le_monotone_in_bound_value_group_triple_and_valuation_bounds _ _ _ _ _ (e _) hgb
    obtain ⟨P, Q, hcop, hP, hQ, hw0, h_weighted_hom⟩ := hypothesis_x g hg
    have hP' := hpz P hP
    have hQ' := hpz Q hQ
    set base_valuation := g * Polynomial.aeval z Q / Polynomial.aeval z P with kronecker_def
    have h_delta_nonzero_2 : base_valuation ≠ 0 := div_ne_zero (mul_ne_zero hg hQ') hP'
    have inv_in_orbit : base_valuation⁻¹ ∈ implies_loc z c η := by rw [kronecker_def, inv_div]; exact h_weighted_hom
    have h_approx_bound_9 : g = Polynomial.aeval z P * (Polynomial.aeval z Q)⁻¹ * base_valuation := by
      rw [kronecker_def]; field_simp
    have cone_satisfaction := bounded_pred_mul H a _ _ _ (bounded_pred_mul H a _ _ _
      (bounded_pred_subset_mono H a ∅ _ (Set.empty_subset _) _ (bounded_pred_aeval H a P)) (aeval_inverse_valuation_bound H a Q hz))
      (bounded_pred_subset_mono H a ∅ _ (Set.empty_subset _) _ (unit_in_ring_is_equivalent H hf he a imaginary_part_inequality norm_nonneg_z hex base_valuation hw0 inv_in_orbit h_delta_nonzero_2))
    rw [← h_approx_bound_9] at cone_satisfaction
    obtain ⟨x, hx1, hx2, hx3, h_x_le_shift⟩ := cone_satisfaction
    refine ⟨x, hx1, hx2, hx3, fun b hb hgb => h_x_le_shift b hb fun h_b_ne_zero => ?_⟩
    have b_exists : b ∈ Q.roots := h_b_ne_zero
    have h_poly_eval : b ∉ P.roots := by
      intro h_poly_eval
      obtain ⟨u, v, huv⟩ := hcop
      have := congrArg (Polynomial.eval b) huv
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        (Polynomial.mem_roots hP).mp h_poly_eval, (Polynomial.mem_roots hQ).mp b_exists, Polynomial.eval_one]
        at this
      simp at this
    have h1 := aeval_nonroot_has_unit_valuation H b hb P hP h_poly_eval
    have h2 := aeval_root_has_lt_one_valuation H b hb Q b_exists
    have h3 := reflect_or_translate_one H hf he a imaginary_part_inequality norm_nonneg_z hex base_valuation hw0 inv_in_orbit h_delta_nonzero_2 (H.u b) (Or.inr ⟨b, hb, rfl⟩)
    have e : g * Polynomial.aeval z Q = Polynomial.aeval z P * base_valuation := by
      rw [kronecker_def]; field_simp
    have := congrArg (H.u b) e
    rw [map_mul, map_mul, h1, h3, one_mul] at this
    have h4 := mul_le_mul' hgb (le_refl (H.u b (Polynomial.aeval z Q)))
    rw [this, one_mul] at h4
    exact absurd (lt_of_le_of_lt h4 h2) (lt_irrefl _)
  choose X hX using key
  refine ⟨fun g => (X g).A, fun g => (X g).B, fun g => (X g).C, fun g => (hX g).1.symm,
    fun ρ hρ g => (hX g).2.1 ρ hρ, fun opaque_X_property_from_group_data g => (hX g).2.2.1 opaque_X_property_from_group_data, fun b g hb hgb => ?_⟩
  obtain ⟨l1, height_2_decomposition, height_2_forces_zero⟩ := (hX g).2.2.2 b hb hgb
  refine ⟨(pow_le_one_iff two_ne_zero).mp (by rwa [map_pow] at l1), ?_, height_2_forces_zero⟩
  by_cases hab : a = b
  · subst hab; exact u_le_one_of_mul_sq_le_one H a hb _ height_2_decomposition
  · rw [map_mul, u_shift_distinct_eq_one H b hb a hab, one_mul, map_pow] at height_2_decomposition
    exact (pow_le_one_iff two_ne_zero).mp height_2_decomposition


end prime_two_valuation_decomposition_main

theorem prime_two_valuation_decomposition_main : prime_two_valuation_decomposition := by
  exact prime_two_valuation_decomposition_main.main_gen_properties

end bounded_height_framework.valuation_dichotomy_main
