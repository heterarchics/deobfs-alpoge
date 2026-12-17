import Proofs.field_parametrization
import Proofs.transcendence_conjectures

noncomputable section

namespace bounded_height_framework.quartic_invariant_dependence_conjectures

open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

namespace matrix_right_inverse_existence

theorem invariant_of_quadruple_via_discriminants {R : Type} [CommRing R] (a b c d : R) :
    quartic_invariant ![a, b, c, d] = discriminant_like_poly_quartic_invariant_dependence_conjectures ((a - b) ^ 2 - 4 * (c * d)) (a * b) (c * d) := rfl

theorem invariant_scaling_degree8 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    quartic_invariant (c • u) = c ^ 8 * quartic_invariant u := by
  simp only [quartic_invariant, discriminant_like_poly_quartic_invariant_dependence_conjectures, Pi.smul_apply, smul_eq_mul]
  ring

theorem parametrization_of_special_tuple {R : Type} [CommRing R] (x y : R) :
    curve_point_to_tuple (x, y) = ![(x ^ 2 + 3 - 2 * y) ^ 2, (x ^ 2 + 3 + 2 * y) ^ 2, -2 * (x + 1) ^ 4, -32] := rfl

theorem scalar_mul_fin4_componentwise {R : Type} [CommRing R] (c a b d e : R) :
    c • ![a, b, d, e] = ![c * a, c * b, c * d, c * e] := by
  funext j
  fin_cases j <;> rfl

theorem fin4_vector_congruence {R : Type} {a b c d a' b' c' d' : R} (h0 : a = a') (h1 : b = b') (h2 : c = c')
    (h3 : d = d') : ![a, b, c, d] = ![a', b', c', d'] := by
  rw [h0, h1, h2, h3]

def poly_quartic_invariant_factorization {R : Type} [CommRing R] (X : R) : R :=
  2 * X ^ 8 - 224 * X ^ 6 + 2240 * X ^ 4 - 3584 * X ^ 2 + 512

theorem def_reindex_slice {R : Type} [CommRing R] (X p : R) :
    discriminant_like_poly_quartic_invariant_dependence_conjectures (4 * ((X ^ 4 - 16) ^ 2 - p)) p (64 * X ^ 4) =
      256 * (p - (X - 2) ^ 8) * (p - (X + 2) ^ 8) * (p ^ 2 - p * poly_quartic_invariant_factorization X + (X ^ 2 + 4) ^ 8) := by
  unfold discriminant_like_poly_quartic_invariant_dependence_conjectures poly_quartic_invariant_factorization
  ring

theorem quadratic_factor_with_imaginary_unit {R : Type} [CommRing R] (X p i : R) (hi : i ^ 2 = -1) :
    (p - (i * X - 2) ^ 8) * (p - (i * X + 2) ^ 8) = p ^ 2 - p * poly_quartic_invariant_factorization X + (X ^ 2 + 4) ^ 8 := by
  unfold poly_quartic_invariant_factorization
  linear_combination (X ^ 16 * i ^ 14 - X ^ 16 - 32 * X ^ 14 - 448 * X ^ 12 - 3584 * X ^ 10
    + 2 * X ^ 8 * p - 17920 * X ^ 8 - 224 * X ^ 6 * p - 57344 * X ^ 6 + 2240 * X ^ 4 * p
    - 114688 * X ^ 4 - 3584 * X ^ 2 * p - 131072 * X ^ 2 + i ^ 12 * (-X ^ 16 - 32 * X ^ 14)
    + i ^ 10 * (X ^ 16 + 32 * X ^ 14 + 448 * X ^ 12)
    + i ^ 8 * (-X ^ 16 - 32 * X ^ 14 - 448 * X ^ 12 - 3584 * X ^ 10)
    + i ^ 6 * (X ^ 16 + 32 * X ^ 14 + 448 * X ^ 12 + 3584 * X ^ 10 - 2 * X ^ 8 * p
      + 17920 * X ^ 8)
    + i ^ 4 * (-X ^ 16 - 32 * X ^ 14 - 448 * X ^ 12 - 3584 * X ^ 10 + 2 * X ^ 8 * p
      - 17920 * X ^ 8 - 224 * X ^ 6 * p - 57344 * X ^ 6)
    + i ^ 2 * (X ^ 16 + 32 * X ^ 14 + 448 * X ^ 12 + 3584 * X ^ 10 - 2 * X ^ 8 * p
      + 17920 * X ^ 8 + 224 * X ^ 6 * p + 57344 * X ^ 6 - 2240 * X ^ 4 * p
      + 114688 * X ^ 4)) * hi

theorem cons_zero_extend {K : Type} [Field K] [CharZero K] (m p t X i : K) (h : discriminant_like_poly_quartic_invariant_dependence_conjectures m p t = 0)
    (hm : m = 4 * ((X ^ 4 - 16) ^ 2 - p)) (ht : t = 64 * X ^ 4) (hi : i ^ 2 = -1) :
    ∃ W : K, W ^ 4 = X ^ 4 ∧ p = (W - 2) ^ 8 := by
  subst hm ht
  rw [def_reindex_slice, ← quadratic_factor_with_imaginary_unit X p i hi] at h
  have mem_k : (256 : K) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, mem_k, false_or] at h
  rcases h with (h | h) | h | h
  · exact ⟨X, rfl, h⟩
  · exact ⟨-X, by ring, by rw [h]; ring⟩
  · exact ⟨i * X, by linear_combination X ^ 4 * (i ^ 2 - 1) * hi, h⟩
  · exact ⟨-(i * X), by linear_combination X ^ 4 * (i ^ 2 - 1) * hi, by rw [h]; ring⟩

theorem invariant_zero_implies_parametrization {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 4 → K)
    (hs : ∑ i, v i = 0) (h3 : v 3 = -32) (ho : quartic_invariant v = 0) : ∃ P ∈ elliptic_curve_set K, v = curve_point_to_tuple P := by
  obtain ⟨X, hX⟩ := IsAlgClosed.exists_pow_nat_eq (-v 2 / 2) (by norm_num : 0 < 4)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 2)
  rw [Fin.sum_univ_four] at hs
  have h2 : v 2 = -2 * X ^ 4 := by rw [hX]; ring
  have h1 : v 1 = 32 + 2 * X ^ 4 - v 0 := by linear_combination hs - h2 - h3
  have boolean_component_weight : v = ![v 0, 32 + 2 * X ^ 4 - v 0, -2 * X ^ 4, -32] := by
    rw [← h1, ← h2, ← h3]
    funext j
    fin_cases j <;> rfl
  rw [boolean_component_weight, invariant_of_quadruple_via_discriminants] at ho
  obtain ⟨W, hW, hp⟩ := cons_zero_extend _ _ _ X i ho (by ring) (by ring) hi
  obtain ⟨x, rfl⟩ : ∃ x, W = x + 1 := ⟨W - 1, by ring⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + x + 2) (by norm_num : 0 < 2)
  have hsum : (x ^ 2 + 3 - 2 * y) ^ 2 + (x ^ 2 + 3 + 2 * y) ^ 2 = 32 + 2 * X ^ 4 := by
    rw [← hW]
    linear_combination 8 * hy
  have H_product_rule : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 = (x + 1 - 2) ^ 8 := by
    linear_combination (-4 * ((x ^ 2 + 3) ^ 2 - 4 * y ^ 2 + (x - 1) ^ 4)) * hy
  have hq : (v 0 - (x ^ 2 + 3 - 2 * y) ^ 2) * (v 0 - (x ^ 2 + 3 + 2 * y) ^ 2) = 0 := by
    linear_combination (-v 0) * hsum + H_product_rule - hp
  rw [boolean_component_weight]
  rcases mul_eq_zero.1 hq with h | h
  · refine ⟨(x, y), hy, ?_⟩
    rw [parametrization_of_special_tuple]
    exact fin4_vector_congruence (by linear_combination h) (by linear_combination -hsum - h) (by rw [← hW]) rfl
  · refine ⟨(x, -y), by show (-y) ^ 2 = x ^ 3 + x + 2; rw [neg_sq]; exact hy, ?_⟩
    rw [parametrization_of_special_tuple]
    exact fin4_vector_congruence (by linear_combination h) (by linear_combination -hsum - h) (by rw [← hW]) rfl

end matrix_right_inverse_existence

theorem matrix_right_inverse_existence : surjective_pair_condition := by
  intro K _ _ _ u
  constructor
  · rintro ⟨hs, ho⟩
    by_cases h3 : u 3 = 0
    · have boolean_component_weight : u = ![u 0, u 1, u 2, 0] := by
        rw [← h3]
        funext j
        fin_cases j <;> rfl
      rw [Fin.sum_univ_four, h3] at hs
      rw [boolean_component_weight, matrix_right_inverse_existence.invariant_of_quadruple_via_discriminants] at ho
      have z_sub_x_ne_zero : (u 0 - u 1) ^ 8 = 0 := by rw [← ho]; unfold discriminant_like_poly_quartic_invariant_dependence_conjectures; ring
      have height_zero_one_bound : u 0 - u 1 = 0 := pow_eq_zero_iff (by norm_num) |>.1 z_sub_x_ne_zero
      refine ⟨u 0, Or.inl ?_⟩
      conv_lhs => rw [boolean_component_weight]
      rw [matrix_right_inverse_existence.scalar_mul_fin4_componentwise]
      exact matrix_right_inverse_existence.fin4_vector_congruence (by ring) (by linear_combination -height_zero_one_bound)
        (by linear_combination hs + height_zero_one_bound) (by ring)
    · obtain ⟨c, h_c_def⟩ : ∃ c : K, c = -u 3 / 32 := ⟨_, rfl⟩
      have hc : c ≠ 0 := by
        intro h
        rw [h_c_def] at h
        apply h3
        linear_combination -32 * h
      have h_projection : (c⁻¹ • u) 3 = -32 := by
        show c⁻¹ * u 3 = -32
        rw [inv_mul_eq_iff_eq_mul₀ hc, h_c_def]
        ring
      have hvs : ∑ i, (c⁻¹ • u) i = 0 := by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs, mul_zero]
      have hvo : quartic_invariant (c⁻¹ • u) = 0 := by rw [matrix_right_inverse_existence.invariant_scaling_degree8, ho, mul_zero]
      obtain ⟨P, hP, neg_j_matrix_linear_form⟩ := matrix_right_inverse_existence.invariant_zero_implies_parametrization _ hvs h_projection hvo
      refine ⟨c, Or.inr ⟨P, hP, ?_⟩⟩
      rw [← neg_j_matrix_linear_form, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rintro ⟨c, h | ⟨⟨x, y⟩, hP, h⟩⟩ <;> subst h
    · constructor
      · rw [Fin.sum_univ_four]
        show c * 1 + c * 1 + c * (-2) + c * 0 = 0
        ring
      · rw [matrix_right_inverse_existence.invariant_scaling_degree8, matrix_right_inverse_existence.invariant_of_quadruple_via_discriminants]
        unfold discriminant_like_poly_quartic_invariant_dependence_conjectures
        ring
    · have hy : y ^ 2 = x ^ 3 + x + 2 := hP
      constructor
      · rw [Fin.sum_univ_four, matrix_right_inverse_existence.parametrization_of_special_tuple]
        show c * (x ^ 2 + 3 - 2 * y) ^ 2 + c * (x ^ 2 + 3 + 2 * y) ^ 2 + c * (-2 * (x + 1) ^ 4)
          + c * (-32) = 0
        linear_combination (8 * c) * hy
      · rw [matrix_right_inverse_existence.invariant_scaling_degree8, matrix_right_inverse_existence.parametrization_of_special_tuple, matrix_right_inverse_existence.invariant_of_quadruple_via_discriminants]
        have hz : discriminant_like_poly_quartic_invariant_dependence_conjectures (4 * (((x + 1) ^ 4 - 16) ^ 2 - (x + 1 - 2) ^ 8)) ((x + 1 - 2) ^ 8)
            (64 * (x + 1) ^ 4) = 0 := by
          rw [matrix_right_inverse_existence.def_reindex_slice]
          simp only [sub_self, mul_zero, zero_mul]
        have hm : ((x ^ 2 + 3 - 2 * y) ^ 2 - (x ^ 2 + 3 + 2 * y) ^ 2) ^ 2 -
            4 * (-2 * (x + 1) ^ 4 * -32) = 4 * (((x + 1) ^ 4 - 16) ^ 2 - (x + 1 - 2) ^ 8) := by
          linear_combination 64 * (x ^ 2 + 3) ^ 2 * hy
        have hp : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 = (x + 1 - 2) ^ 8 := by
          linear_combination (-4 * ((x ^ 2 + 3) ^ 2 - 4 * y ^ 2 + (x - 1) ^ 4)) * hy
        have ht : -2 * (x + 1) ^ 4 * -32 = 64 * (x + 1) ^ 4 := by ring
        rw [hm, hp, ht, hz, mul_zero]

end bounded_height_framework.quartic_invariant_dependence_conjectures
