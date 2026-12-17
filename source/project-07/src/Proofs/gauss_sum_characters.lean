module
public import Proofs.theta_series_modular_forms

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open Matrix
open scoped MatrixGroups

namespace rep_mod_p_satisfies_condition

variable {p : ℕ} [Fact p.Prime]

def additive_character_shifted (p : ℕ) [Fact p.Prime] : AddChar (ZMod p) ℂ :=
  (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹

theorem additive_char_eq_exp (t : ZMod p) : additive_character_shifted p t = scaled_additive_character t := by
  simp [additive_character_shifted, scaled_additive_character, AddChar.mulShift_apply]

theorem additive_char_is_homomorphism (u v : ZMod p) : scaled_additive_character (u + v) = scaled_additive_character u * scaled_additive_character v := by
  simp only [← additive_char_eq_exp, AddChar.map_add_eq_mul]

theorem forty_eight_ne_zero_mod_p (hp : 5 ≤ p) : (48 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 48 := (ZMod.natCast_eq_zero_iff 48 p).1 (by exact_mod_cast h)
  have hle : p ≤ 48 := Nat.le_of_dvd (by norm_num) hd
  have hpr := (Fact.out : p.Prime)
  interval_cases p <;> simp_all (config := {decide := true})

theorem two_ne_zero_mod_p_gauss_sum_weil_representation (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  apply forty_eight_ne_zero_mod_p hp
  have : (48 : ZMod p) = 2 * 24 := by norm_num
  rw [this, h, zero_mul]

theorem ring_char_ne_two (hp : 5 ≤ p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

theorem additive_char_is_primitive (hp : 5 ≤ p) : (additive_character_shifted p).IsPrimitive := by
  intro a ha
  rw [additive_character_shifted, AddChar.mulShift_mulShift]
  exact ZMod.isPrimitive_stdAddChar p (mul_ne_zero (inv_ne_zero (forty_eight_ne_zero_mod_p hp)) ha)

def quadratic_char_complex (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem quadratic_char_complex_eval (a : ZMod p) : quadratic_char_complex p a = (quadraticChar (ZMod p) a : ℂ) := by
  simp [quadratic_char_complex, MulChar.ringHomComp_apply]

theorem quadratic_char_complex_is_quadratic : (quadratic_char_complex p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

theorem quadratic_char_complex_ne_one (hp : 5 ≤ p) : quadratic_char_complex p ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (ring_char_ne_two hp)
  intro h
  have := congrArg (fun χ : MulChar (ZMod p) ℂ => χ a) h
  simp [quadratic_char_complex_eval, ha, MulChar.one_apply a.isUnit] at this
  norm_num at this

theorem quadratic_char_complex_squares_to_one {a : ZMod p} (ha : a ≠ 0) : quadratic_char_complex p a * quadratic_char_complex p a = 1 := by
  rw [quadratic_char_complex_eval, ← Int.cast_mul, ← sq, quadraticChar_sq_one ha, Int.cast_one]

theorem quadratic_char_complex_inverse {a : ZMod p} (ha : a ≠ 0) : quadratic_char_complex p a⁻¹ = quadratic_char_complex p a := by
  have h1 : quadratic_char_complex p a * quadratic_char_complex p a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  calc quadratic_char_complex p a⁻¹ = quadratic_char_complex p a * quadratic_char_complex p a * quadratic_char_complex p a⁻¹ := by
        rw [quadratic_char_complex_squares_to_one ha, one_mul]
    _ = quadratic_char_complex p a := by rw [mul_assoc, h1, mul_one]

def gauss_sum_quadratic (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (quadratic_char_complex p) (additive_character_shifted p)

theorem gauss_sum_squared (hp : 5 ≤ p) : gauss_sum_quadratic p ^ 2 = quadratic_char_complex p (-1) * p := by
  have h := gaussSum_sq (quadratic_char_complex_ne_one hp) quadratic_char_complex_is_quadratic (additive_char_is_primitive hp)
  rw [ZMod.card] at h
  exact h

theorem gauss_sum_ne_zero (hp : 5 ≤ p) : gauss_sum_quadratic p ≠ 0 := by
  intro h
  have h2 := gauss_sum_squared hp
  rw [h, zero_pow two_ne_zero] at h2
  have hm1 : quadratic_char_complex p (-1) ≠ 0 := by
    intro h0
    have := quadratic_char_complex_squares_to_one (p := p) (neg_ne_zero.mpr one_ne_zero)
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact mul_ne_zero hm1 hp0 h2.symm

theorem orthogonality_of_additive_character (hp : 5 ≤ p) (β : ZMod p) :
    ∑ z : ZMod p, scaled_additive_character (z * β) = if β = 0 then (p : ℂ) else 0 := by
  simp_rw [← additive_char_eq_exp]
  rw [AddChar.sum_mulShift β (additive_char_is_primitive hp), ZMod.card]
  split_ifs <;> simp

theorem sum_over_squares_decomposition (hp : 5 ≤ p) (f : ZMod p → ℂ) :
    ∑ z : ZMod p, f (z ^ 2) = ∑ t : ZMod p, (quadratic_char_complex p t + 1) * f t := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun z : ZMod p => z ^ 2)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hc := quadraticChar_card_sqrts (ring_char_ne_two hp) t
  rw [Finset.sum_congr rfl (g := fun _ => f t) (fun z hz => by rw [(Finset.mem_filter.1 hz).2]),
    Finset.sum_const, nsmul_eq_mul, quadratic_char_complex_eval]
  congr 1
  have : ((Finset.univ.filter fun z : ZMod p => z ^ 2 = t).card : ℤ) = quadraticChar (ZMod p) t + 1 := by
    rw [← hc, Set.toFinset_ofPred]
  exact_mod_cast this

theorem sum_scaled_squares (hp : 5 ≤ p) {α : ZMod p} (hα : α ≠ 0) :
    ∑ z : ZMod p, scaled_additive_character (α * z ^ 2) = quadratic_char_complex p α * gauss_sum_quadratic p := by
  rw [sum_over_squares_decomposition hp (fun t => scaled_additive_character (α * t))]
  simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
  have h0 : ∑ t : ZMod p, scaled_additive_character (α * t) = 0 := by
    simp_rw [mul_comm α]
    rw [orthogonality_of_additive_character hp, ite_eq_right_iff.2 fun h => absurd h hα]
  have h1 : ∑ t : ZMod p, quadratic_char_complex p t * scaled_additive_character (α * t) =
      gaussSum (quadratic_char_complex p) ((additive_character_shifted p).mulShift (Units.mk0 α hα)) := by
    simp [gaussSum, AddChar.mulShift_apply, additive_char_eq_exp]
  rw [h0, add_zero, h1, gaussSum_mulShift_eq, quadratic_char_complex_is_quadratic.inv, gauss_sum_quadratic]
  rfl

theorem sum_unitary_squares (hp : 5 ≤ p) : ∑ z : ZMod p, scaled_additive_character (z ^ 2) = gauss_sum_quadratic p := by
  simpa using sum_scaled_squares hp (α := 1) one_ne_zero

theorem star_gauss_sum (hp : 5 ≤ p) : star (gauss_sum_quadratic p) = quadratic_char_complex p (-1) * gauss_sum_quadratic p := by
  rw [← sum_scaled_squares hp (neg_ne_zero.mpr one_ne_zero), ← sum_unitary_squares hp, star_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← additive_char_eq_exp, ← additive_char_eq_exp, neg_one_mul, AddChar.map_neg_eq_conj]
  rfl


theorem mul_apply' (s g : SL(2, ZMod p)) (i j : Fin 2) : (s * g) i j = s i 0 * g 0 j + s i 1 * g 1 j := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2_determinant_one (g : SL(2, ZMod p)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.2
  rwa [Matrix.det_fin_two] at this

theorem gauss_sum_inverse_squared (hp : 5 ≤ p) : (gauss_sum_quadratic p)⁻¹ ^ 2 * p = quadratic_char_complex p (-1) := by
  have hm := quadratic_char_complex_squares_to_one (p := p) (neg_ne_zero.mpr one_ne_zero)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [inv_pow, gauss_sum_squared hp, mul_inv, mul_assoc, inv_mul_cancel₀ hp0, mul_one]
  calc (quadratic_char_complex p (-1))⁻¹ = (quadratic_char_complex p (-1))⁻¹ * (quadratic_char_complex p (-1) * quadratic_char_complex p (-1)) := by
        rw [hm, mul_one]
    _ = quadratic_char_complex p (-1) := by
        rw [← mul_assoc, inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one hm), one_mul]

def weil_representation_matrix (g : SL(2, ZMod p)) : Matrix (ZMod p) (ZMod p) ℂ := Matrix.of fun x y =>
  if g 1 0 = 0 then
    (if y = g 0 0 * x then quadratic_char_complex p (g 0 0) * scaled_additive_character (g 0 0 * g 0 1 * x ^ 2) else 0)
  else (gauss_sum_quadratic p)⁻¹ * quadratic_char_complex p (g 1 0) * scaled_additive_character ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0)

theorem weil_rep_upper_triangular_case {g : SL(2, ZMod p)} (hg : g 1 0 = 0) (x y : ZMod p) :
    weil_representation_matrix g x y =
      if y = g 0 0 * x then quadratic_char_complex p (g 0 0) * scaled_additive_character (g 0 0 * g 0 1 * x ^ 2) else 0 := by
  simp [weil_representation_matrix, hg]

theorem weil_rep_nonzero_c_case {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) (x y : ZMod p) :
    weil_representation_matrix g x y = (gauss_sum_quadratic p)⁻¹ * quadratic_char_complex p (g 1 0) *
      scaled_additive_character ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0) := by
  simp [weil_representation_matrix, hg]

theorem weil_rep_mul_upper_triangular {s : SL(2, ZMod p)} (hs : s 1 0 = 0) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (x y : ZMod p) : (weil_representation_matrix s * K) x y =
      quadratic_char_complex p (s 0 0) * scaled_additive_character (s 0 0 * s 0 1 * x ^ 2) * K (s 0 0 * x) y := by
  simp [Matrix.mul_apply, weil_rep_upper_triangular_case hs, ite_mul, zero_mul, Finset.sum_ite_eq']

theorem weil_rep_multiplicativity_upper {s : SL(2, ZMod p)} (hs : s 1 0 = 0) (g : SL(2, ZMod p)) :
    weil_representation_matrix (s * g) = weil_representation_matrix s * weil_representation_matrix g := by
  have hds := sl2_determinant_one s
  rw [hs, mul_zero, sub_zero] at hds
  have ha : s 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hds
  have hd : s 1 1 = (s 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hds
  have block_matrix_product_first_entry : (s * g) 0 0 = s 0 0 * g 0 0 + s 0 1 * g 1 0 := mul_apply' s g 0 0
  have h_upper_unipotent_apply : (s * g) 0 1 = s 0 0 * g 0 1 + s 0 1 * g 1 1 := mul_apply' s g 0 1
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : (s * g) 1 0 = (s 0 0)⁻¹ * g 1 0 := by rw [mul_apply', hs, hd, zero_mul, zero_add]
  have h_block_one : (s * g) 1 1 = (s 0 0)⁻¹ * g 1 1 := by rw [mul_apply', hs, hd, zero_mul, zero_add]
  ext x y
  rw [weil_rep_mul_upper_triangular hs]
  by_cases hg : g 1 0 = 0
  · have main_theorem_assembly_3 := sl2_determinant_one g
    rw [hg, mul_zero, sub_zero] at main_theorem_assembly_3
    have hsg : (s * g) 1 0 = 0 := by rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, hg, mul_zero]
    rw [weil_rep_upper_triangular_case hsg, weil_rep_upper_triangular_case hg, block_matrix_product_first_entry, h_upper_unipotent_apply, hg, mul_zero, add_zero]
    by_cases hy : y = s 0 0 * g 0 0 * x
    · have hy' : y = g 0 0 * (s 0 0 * x) := by rw [hy]; ring
      rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true hy'), map_mul]
      have : scaled_additive_character (s 0 0 * g 0 0 * (s 0 0 *  g 0 1 + s 0 1 * g 1 1) * x ^ 2) =
          scaled_additive_character (s 0 0 * s 0 1 * x ^ 2) * scaled_additive_character (g 0 0 * g 0 1 * (s 0 0 * x) ^ 2) := by
        rw [← additive_char_is_homomorphism]
        congr 1
        linear_combination s 0 0 * s 0 1 * x ^ 2 * main_theorem_assembly_3
      rw [this]
      ring
    · have hy' : ¬ y = g 0 0 * (s 0 0 * x) := fun h => hy (by rw [h]; ring)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false hy'), mul_zero]
  · have kernel_nonzero : (s * g) 1 0 ≠ 0 := by rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]; exact mul_ne_zero (inv_ne_zero ha) hg
    rw [weil_rep_nonzero_c_case kernel_nonzero, weil_rep_nonzero_c_case          hg, block_matrix_product_first_entry, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_block_one, map_mul, quadratic_char_complex_inverse ha]
    have : scaled_additive_character (((s 0 0 * g 0 0 +     s 0 1 * g 1 0) * x ^ 2 - 2 * x * y + (s 0 0)⁻¹ * g 1 1 * y ^ 2) /
        ((s 0 0)⁻¹ * g 1 0)) = scaled_additive_character    (s 0 0 * s 0 1 * x ^ 2) *
          scaled_additive_character ((g 0 0 * (s 0 0 *      x) ^ 2 - 2 * (s 0 0 * x) * y + g 1 1 * y ^ 2) / g 1 0) := by
      rw [← additive_char_is_homomorphism]
      congr 1
      field_simp
      ring
    rw [this]
    ring

def sl2_standard_upper_triangular (p : ℕ) [Fact p.Prime] : SL(2, ZMod p) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

theorem sl2_standard_entries : (sl2_standard_upper_triangular p) 0 0 = 0 ∧ (sl2_standard_upper_triangular p) 0 1 = -1 ∧ (sl2_standard_upper_triangular p) 1 0 = 1 ∧
    (sl2_standard_upper_triangular p) 1 1 = 0 := by
  simp [sl2_standard_upper_triangular]

theorem weil_rep_multiplicativity_standard (hp : 5 ≤ p) (g : SL(2, ZMod p)) :
    weil_representation_matrix (sl2_standard_upper_triangular p * g) = weil_representation_matrix (sl2_standard_upper_triangular p) * weil_representation_matrix g := by
  obtain ⟨h_weyl_entry_2, h_weyl_entries, h_weyl_entry_3, h_weyl_entry⟩ := sl2_standard_entries (p := p)
  have hw : ∀ x z : ZMod p, weil_representation_matrix (sl2_standard_upper_triangular p) x z = (gauss_sum_quadratic p)⁻¹ * scaled_additive_character (-2 * x * z) := by
    intro x z
    rw [weil_rep_nonzero_c_case (by rw [h_weyl_entry_3]; exact one_ne_zero), h_weyl_entry_2, h_weyl_entry_3, h_weyl_entry, map_one, mul_one]
    congr 2
    ring
  have block_matrix_product_first_entry : (sl2_standard_upper_triangular p * g) 0 0 = - g 1 0 := by rw [mul_apply', h_weyl_entry_2, h_weyl_entries]; ring
  have h_upper_unipotent_apply : (sl2_standard_upper_triangular p * g) 0 1 = - g 1 1 := by rw [mul_apply', h_weyl_entry_2, h_weyl_entries]; ring
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : (sl2_standard_upper_triangular p * g) 1 0 = g 0 0 := by rw [mul_apply', h_weyl_entry_3, h_weyl_entry]; ring
  have h_block_one : (sl2_standard_upper_triangular p * g) 1 1 = g 0 1 := by rw [mul_apply', h_weyl_entry_3, h_weyl_entry]; ring
  have hG := gauss_sum_ne_zero hp
  have main_theorem_assembly_3 := sl2_determinant_one g
  ext x y
  simp only [Matrix.mul_apply, hw]
  by_cases hc : g 1 0 = 0
  ·
    rw [hc, mul_zero, sub_zero] at main_theorem_assembly_3
    have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one main_theorem_assembly_3
    rw [weil_rep_nonzero_c_case (by rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]; exact ha), block_matrix_product_first_entry, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_block_one]
    simp only [weil_rep_upper_triangular_case hc, mul_ite, mul_zero]
    have hz : ∀ z : ZMod p, (y = g 0 0 * z) ↔ (z = (g 0 0)⁻¹ * y) := by
      intro z
      constructor
      · intro h; rw [h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      · intro h; rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    simp only [hz, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hc, neg_zero, zero_mul, zero_sub]
    have : scaled_additive_character ((-(2 * x * y) + g 0 1 * y ^ 2) / g 0 0) =
        scaled_additive_character (-2 * x * ((g 0 0)⁻¹ * y)) * scaled_additive_character (g 0 0 * g 0 1 * ((g 0 0)⁻¹ * y) ^ 2) := by
      rw [← additive_char_is_homomorphism]
      congr 1
      field_simp
    rw [this]
    ring
  · by_cases ha : g 0 0 = 0
    ·
      rw [weil_rep_upper_triangular_case (by rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]; exact ha), block_matrix_product_first_entry, h_upper_unipotent_apply]
      simp only [weil_rep_nonzero_c_case hc]
      have key : ∀ z : ZMod p, (gauss_sum_quadratic p)⁻¹ * scaled_additive_character (-2 * x * z) * ((gauss_sum_quadratic p)⁻¹ * quadratic_char_complex p (g 1 0) *
          scaled_additive_character ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0)) =
          (gauss_sum_quadratic p)⁻¹ ^ 2 * quadratic_char_complex p (g 1 0) * scaled_additive_character (g 1 1 * y ^ 2 / g 1 0) *
            scaled_additive_character (z * (-2 * x - 2 * y / g 1 0)) := by
        intro z
        have : scaled_additive_character (-2 * x * z) * scaled_additive_character ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0) =
            scaled_additive_character (g 1 1 * y ^ 2 / g 1 0) * scaled_additive_character (z * (-2 * x - 2 * y / g 1 0)) := by
          rw [← additive_char_is_homomorphism, ← additive_char_is_homomorphism]
          congr 1
          rw [ha]
          field_simp
          ring
        linear_combination (gauss_sum_quadratic p)⁻¹ ^ 2 * quadratic_char_complex p (g 1 0) * this
      simp only [key]
      rw [← Finset.mul_sum, orthogonality_of_additive_character hp]
      have h2 := two_ne_zero_mod_p_gauss_sum_weil_representation hp
      have h_nilpotent_3 : (-2 * x - 2 * y / g 1 0 = 0) ↔ (y = -g 1 0 * x) := by
        have hr : -2 * x - 2 * y / g 1 0 = -(2 * (g 1 0 * x + y)) / g 1 0 := by
          field_simp
          ring
        rw [hr, neg_div, neg_eq_zero, div_eq_zero_iff, or_iff_left hc, mul_eq_zero, or_iff_right h2]
        constructor
        · intro h; linear_combination h
        · intro h; linear_combination h
      by_cases hy : y = -g 1 0 * x
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true (h_nilpotent_3.2 hy)), hy]
        have hχ : quadratic_char_complex p (-g 1 0) = quadratic_char_complex p (-1) * quadratic_char_complex p (g 1 0) := by
          rw [← map_mul, neg_one_mul]
        have hψ : g 1 1 * (-g 1 0 * x) ^ 2 / g 1 0 = -g 1 0 * -g 1 1 * x ^ 2 := by
          field_simp
        rw [hχ, hψ, ← gauss_sum_inverse_squared hp]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hy (h_nilpotent_3.1 h))),
          mul_zero]
    ·
      rw [weil_rep_nonzero_c_case (by rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]; exact ha), block_matrix_product_first_entry, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_block_one]
      simp only [weil_rep_nonzero_c_case hc]
      have hb : g 0 1 = (g 0 0 * g 1 1 - 1) / g 1 0 := by
        rw [eq_div_iff hc]
        linear_combination -main_theorem_assembly_3
      have key : ∀ z : ZMod p, (gauss_sum_quadratic p)⁻¹ * scaled_additive_character (-2 * x * z) * ((gauss_sum_quadratic p)⁻¹ * quadratic_char_complex p (g 1 0) *
          scaled_additive_character ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0)) =
          (gauss_sum_quadratic p)⁻¹ ^ 2 * quadratic_char_complex p (g 1 0) *
            scaled_additive_character ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
            scaled_additive_character (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) := by
        intro z
        have : scaled_additive_character (-2 * x * z) * scaled_additive_character ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0) =
            scaled_additive_character ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
              scaled_additive_character (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) := by
          rw [← additive_char_is_homomorphism, ← additive_char_is_homomorphism]
          congr 1
          rw [hb]
          field_simp
          ring
        linear_combination (gauss_sum_quadratic p)⁻¹ ^ 2 * quadratic_char_complex p (g 1 0) * this
      simp only [key]
      rw [← Finset.mul_sum]
      have hshift : ∑ z : ZMod p, scaled_additive_character (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) =
          ∑ z : ZMod p, scaled_additive_character (g 0 0 / g 1 0 * z ^ 2) :=
        Fintype.sum_equiv (Equiv.subRight ((g 1 0 * x + y) / g 0 0)) _ _ (fun z => rfl)
      have hχ : quadratic_char_complex p (g 0 0 / g 1 0) = quadratic_char_complex p (g 0 0) * quadratic_char_complex p (g 1 0) := by
        rw [div_eq_mul_inv, map_mul, quadratic_char_complex_inverse hc]
      rw [hshift, sum_scaled_squares hp (div_ne_zero ha hc), hχ]
      have hcc := quadratic_char_complex_squares_to_one hc
      calc (gauss_sum_quadratic p)⁻¹ * quadratic_char_complex p (g 0 0) *
            scaled_additive_character ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0)
          = (gauss_sum_quadratic p)⁻¹ * quadratic_char_complex p (g 0 0) *
            scaled_additive_character ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
              ((quadratic_char_complex p (g 1 0) * quadratic_char_complex p (g 1 0)) * ((gauss_sum_quadratic p)⁻¹ * gauss_sum_quadratic p)) := by
            rw [hcc, inv_mul_cancel₀ hG, mul_one, mul_one]
        _ = _ := by ring

def sl2_borel_element (t b : ZMod p) (ht : t ≠ 0) : SL(2, ZMod p) :=
  ⟨!![t, b; 0, t⁻¹], by simp [Matrix.det_fin_two, ht]⟩

theorem sl2_bruhat_decomposition {g : SL(2, ZMod p)} (hc : g 1 0 ≠ 0) :
    ∃ u v : SL(2, ZMod p), u 1 0 = 0 ∧ v 1 0 = 0 ∧ g = u * (sl2_standard_upper_triangular p * v) := by
  refine ⟨sl2_borel_element 1 (g 0 0 / g 1 0) one_ne_zero, sl2_borel_element (g 1 0) (g 1 1) hc, by simp [sl2_borel_element],
    by simp [sl2_borel_element], ?_⟩
  have main_theorem_assembly_3 := sl2_determinant_one g
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [mul_apply'] <;> simp [sl2_borel_element, sl2_standard_upper_triangular]
  · field_simp
  · field_simp
    linear_combination -main_theorem_assembly_3

theorem sl2_to_complex_mul (hp : 5 ≤ p) (g h : SL(2, ZMod p)) :
    weil_representation_matrix (g * h) = weil_representation_matrix g * weil_representation_matrix h := by
  by_cases hc : g 1 0 = 0
  · exact weil_rep_multiplicativity_upper hc h
  · obtain ⟨u, v, hu, boolean_component_weight, rfl⟩ := sl2_bruhat_decomposition hc
    simp only [mul_assoc, weil_rep_multiplicativity_upper hu, weil_rep_multiplicativity_upper boolean_component_weight, weil_rep_multiplicativity_standard hp]

theorem zero_eq_one_gauss_sum_weil_representation : scaled_additive_character (0 : ZMod p) = 1 := by
  rw [← additive_char_eq_exp, AddChar.map_zero_eq_one]

theorem one_eq_one_gauss_sum_weil_representation : weil_representation_matrix (1 : SL(2, ZMod p)) = 1 := by
  have h : (1 : SL(2, ZMod p)) 1 0 = 0 := by simp
  ext x y
  rw [weil_rep_upper_triangular_case h]
  simp [Matrix.one_apply, eq_comm, zero_eq_one_gauss_sum_weil_representation]

theorem sl2_inverse_entries (g : SL(2, ZMod p)) : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧
    g⁻¹ 1 1 = g 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem star_self (a : ZMod p) : star (quadratic_char_complex p a) = quadratic_char_complex p a := by
  rw [quadratic_char_complex_eval]
  simp

theorem star_negation (t : ZMod p) : star (scaled_additive_character t) = scaled_additive_character (-t) := by
  rw [← additive_char_eq_exp, ← additive_char_eq_exp, AddChar.map_neg_eq_conj]
  rfl

theorem star_inverse (hp : 5 ≤ p) : star (gauss_sum_quadratic p)⁻¹ = quadratic_char_complex p (-1) * (gauss_sum_quadratic p)⁻¹ := by
  have hm := quadratic_char_complex_squares_to_one (p := p) (neg_ne_zero.mpr one_ne_zero)
  rw [star_inv₀, star_gauss_sum hp, mul_inv]
  congr 1
  exact inv_eq_of_mul_eq_one_right hm

theorem hermitian_eq_inverse (hp : 5 ≤ p) (g : SL(2, ZMod p)) : (weil_representation_matrix g)ᴴ = weil_representation_matrix g⁻¹ := by
  obtain ⟨h_inverse_entry, inverse_entries_bound, gamma_two_upper_bound, exponential_growth_bound_choice_cardinality_bounds⟩ := sl2_inverse_entries g
  have main_theorem_assembly_3 := sl2_determinant_one g
  ext x y
  rw [Matrix.conjTranspose_apply]
  by_cases hc : g 1 0 = 0
  · have hci : g⁻¹ 1 0 = 0 := by rw [gamma_two_upper_bound, hc, neg_zero]
    rw [hc, mul_zero, sub_zero] at main_theorem_assembly_3
    have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one main_theorem_assembly_3
    have hd : g 1 1 = (g 0 0)⁻¹ := eq_inv_of_mul_eq_one_right main_theorem_assembly_3
    rw [weil_rep_upper_triangular_case hc, weil_rep_upper_triangular_case       hci, h_inverse_entry, inverse_entries_bound, hd, quadratic_char_complex_inverse ha]
    by_cases hx : x = g 0 0 * y
    · have hy : y = (g 0 0)⁻¹ * x := by rw [hx, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx), ite_eq_left_of_eq_true _ _ (eq_true hy), star_mul',
        star_self, star_negation,                hx]
      congr 2
      field_simp
    · have hy : ¬ y = (g 0 0)⁻¹ * x := fun h => hx (by rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul])
      rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hy), star_zero]
  · have hci : g⁻¹ 1 0 ≠ 0 := by rw [gamma_two_upper_bound]; exact neg_ne_zero.mpr hc
    rw [weil_rep_nonzero_c_case hc, weil_rep_nonzero_c_case       hci, h_inverse_entry, gamma_two_upper_bound, exponential_growth_bound_choice_cardinality_bounds, star_mul', star_mul', star_inverse hp,
      star_self, star_negation]
    have hχ : quadratic_char_complex p (-g 1     0) = quadratic_char_complex p (-1) * quadratic_char_complex p (g 1 0) := by
      rw [← map_mul, neg_one_mul]
    rw [hχ]
    have : -((g 0 0 * y ^ 2 - 2 * y * x + g 1 1 * x ^ 2) / g 1 0) =
        (g 1 1 * x ^ 2 - 2 * x * y + g 0 0 * y ^ 2) / -g 1 0 := by
      rw [div_neg, neg_inj]
      ring
    rw [this]
    ring

theorem unitary_x (hp : 5 ≤ p) (g : SL(2, ZMod p)) :
    weil_representation_matrix g * (weil_representation_matrix g)ᴴ = 1 := by
  rw [hermitian_eq_inverse hp, ← sl2_to_complex_mul hp, mul_inv_cancel, one_eq_one_gauss_sum_weil_representation]

theorem mem_ring_gauss_sum_weil_representation_2 (t : ZMod p) : scaled_additive_character t ∈ cyclotomic_subring p := by
  have h : ∀ u : ZMod p, (ZMod.stdAddChar u : ℂ) = ZMod.stdAddChar (1 : ZMod p) ^ u.val := by
    intro u
    have e : ((u.val : ℕ) : ZMod p) = u.val • (1 : ZMod p) := (nsmul_one _).symm
    conv_lhs => rw [← ZMod.natCast_zmod_val u, e]
    exact AddChar.map_nsmul_eq_pow _ _ _
  unfold scaled_additive_character cyclotomic_subring
  rw [h ((48 : ZMod p)⁻¹ * t)]
  exact pow_mem (Subring.subset_closure (Set.mem_singleton (ZMod.stdAddChar (1 : ZMod p) : ℂ))) _

theorem mem_ring_gauss_sum_weil_representation_3 (a : ZMod p) : quadratic_char_complex p a ∈ cyclotomic_subring p := by
  rw [quadratic_char_complex_eval]
  exact intCast_mem _ _

theorem mem_ring_gauss_sum_weil_representation_4 : gauss_sum_quadratic p ∈ cyclotomic_subring p := by
  refine Subring.sum_mem _ fun a _ => Subring.mul_mem _ (mem_ring_gauss_sum_weil_representation_3 a) ?_
  rw [additive_char_eq_exp]
  exact mem_ring_gauss_sum_weil_representation_2 a

theorem inverse_scaling_gauss_sum_weil_representation (hp : 5 ≤ p) : (p : ℂ) ^ 2 * (gauss_sum_quadratic p)⁻¹ = p * quadratic_char_complex p (-1) * gauss_sum_quadratic p := by
  have term_wzxwjk := gauss_sum_squared hp
  have hm := quadratic_char_complex_squares_to_one (p := p) (neg_ne_zero.mpr one_ne_zero)
  rw [mul_comm, inv_mul_eq_iff_eq_mul₀ (gauss_sum_ne_zero hp)]
  linear_combination (-(p : ℂ) * quadratic_char_complex p (-1)) * term_wzxwjk - (p : ℂ) ^ 2 * hm

theorem entries_mem_ring (hp : 5 ≤ p) (g : SL(2, ZMod p)) (x y : ZMod p) :
    (p : ℂ) ^ 2 * weil_representation_matrix g x y ∈ cyclotomic_subring p := by
  have pm_intertwining : ((p : ℂ) ^ 2) ∈ cyclotomic_subring p := Subring.pow_mem _ (natCast_mem _ p) _
  by_cases hc : g 1 0 = 0
  · rw [weil_rep_upper_triangular_case hc]
    split_ifs
    · exact Subring.mul_mem _ pm_intertwining (Subring.mul_mem _ (mem_ring_gauss_sum_weil_representation_3 _) (mem_ring_gauss_sum_weil_representation_2 _))
    · rw [mul_zero]
      exact Subring.zero_mem _
  · rw [weil_rep_nonzero_c_case hc, ← mul_assoc, ← mul_assoc, inverse_scaling_gauss_sum_weil_representation hp]
    refine Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _
      (natCast_mem _ p) (mem_ring_gauss_sum_weil_representation_3 _)) mem_ring_gauss_sum_weil_representation_4) (mem_ring_gauss_sum_weil_representation_3 _)) (mem_ring_gauss_sum_weil_representation_2 _)

def sl2_to_matrix_homomorphism (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ where
  toFun := weil_representation_matrix
  map_one' := one_eq_one_gauss_sum_weil_representation
  map_mul' := sl2_to_complex_mul hp

theorem eval_at_construction (hp : 5 ≤ p) : is_valid_weil_representation (sl2_to_matrix_homomorphism p hp) :=
  ⟨fun g => unitary_x hp g, fun g x y => entries_mem_ring hp g x y,
    fun g hg => ⟨(gauss_sum_quadratic p)⁻¹ * quadratic_char_complex p (g 1 0), fun x y => weil_rep_nonzero_c_case hg x y⟩,
    fun g hg => ⟨quadratic_char_complex p (g 0 0), fun h => by rw [h, map_one], fun x y => weil_rep_upper_triangular_case hg x y⟩⟩

end rep_mod_p_satisfies_condition

theorem main_namespace_instance_valuation_height_bounds_5 : rep_mod_p_satisfies_condition := fun p _ hp => ⟨rep_mod_p_satisfies_condition.sl2_to_matrix_homomorphism p hp, rep_mod_p_satisfies_condition.eval_at_construction hp⟩


end valuation_height_bounds_4
