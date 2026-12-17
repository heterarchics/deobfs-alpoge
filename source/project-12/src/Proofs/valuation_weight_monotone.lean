import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace quadratic_error_valuation_bounds

theorem valuation_linear_upper_bound {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : log_cubed_bound a ≤ log_cubed_bound b := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  simp only [log_cubed_bound, ha, hb, dite_false, WithZero.unzero_coe]
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem valuation_order_reflect {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ha' : valuation_int_part a = 0) (hb' : valuation_int_part b = 0)
    (h : log_cubed_bound a ≤ log_cubed_bound b) : a ≤ b := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp only [log_cubed_bound, ha, hb, dite_false, WithZero.unzero_coe] at h
  simp only [valuation_int_part, ha, dite_false, WithZero.unzero_coe,
    neg_eq_zero] at ha'
  simp only [valuation_int_part, hb, dite_false, WithZero.unzero_coe,
    neg_eq_zero] at hb'
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

section Dir
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir)

theorem weight_monotone_quadratic_error_valuation_bounds {x y : F} (h : S.w d x ≤ S.w d y) : S.base_valuation x ≤ S.base_valuation y := by
  by_cases hx : x = 0
  · simp [hx]
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h)
  have h1 := valuation_linear_upper_bound ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h
  rw [S.size, S.size] at h1
  exact valuation_order_reflect ((S.base_valuation).ne_zero_iff.mpr hx) ((S.base_valuation).ne_zero_iff.mpr hy) (S.valuation_int_zero x) (S.valuation_int_zero y) h1

theorem weight_bound_transfer {x c a b : F} {n : ℕ}
    (h : S.w d x ≤ S.w d c * max (S.w d a) (S.w d b) ^ n) :
    S.base_valuation x ≤ S.base_valuation c * max (S.base_valuation a) (S.base_valuation b) ^ n := by
  rcases le_total (S.w d a) (S.w d b) with hab | hab
  · rw [max_eq_right hab] at h
    have e : S.w d c * S.w d b ^ n = S.w d (c * b ^ n) := by rw [map_mul, map_pow]
    rw [e] at h
    have h' := weight_monotone_quadratic_error_valuation_bounds S d h
    rw [map_mul, map_pow] at h'
    exact h'.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) n))
  · rw [max_eq_left hab] at h
    have e : S.w d c * S.w d a ^ n = S.w d (c * a ^ n) := by rw [map_mul, map_pow]
    rw [e] at h
    have h' := weight_monotone_quadratic_error_valuation_bounds S d h
    rw [map_mul, map_pow] at h'
    exact h'.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) n))

theorem bound_preservation {δ q : F → F} (h : q_add_mul_structure (S.w d) δ q) : q_add_mul_structure S.base_valuation δ q where
  bound g := by
    have h1 := h.bound g
    rw [← map_pow] at h1
    rw [← map_pow]
    exact weight_monotone_quadratic_error_valuation_bounds S d h1
  add g g' := weight_bound_transfer S d (h.add g g')
  mul g g' := by
    have h1 := h.mul g g'
    have e : S.w d 2 * (S.w d g * S.w d g') ^ 2 = S.w d (2 * (g * g') ^ 2) := by
      rw [map_mul, map_pow, map_mul]
    rw [e] at h1
    have h2 := weight_monotone_quadratic_error_valuation_bounds S d h1
    rwa [map_mul, map_pow, map_mul] at h2

end Dir

end quadratic_error_valuation_bounds

namespace quadratic_error_valuation_bounds

section Core
variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (v : Valuation F Γ) (δ0 intermediate_field_witness q0 q_bracket_bound : F → F) (φ : F)

omit [CharZero F] in
theorem prime_at_least_two : v (2 : F) ≤ 1 := by
  rw [← one_add_one_eq_two]
  exact v.map_add_le (by simp) (by simp)

theorem valuation_of_two_positive_quadratic_error_valuation_bounds : 0 < v (2 : F) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr two_ne_zero)

def r (g : F) : F := (intermediate_field_witness g - δ0 g - φ * D g) / 2

def sc_nnreal (g : F) : F := q_bracket_bound g - q0 g - r D δ0 intermediate_field_witness φ g ^ 2

theorem r_decomposition_identity (g : F) : intermediate_field_witness g = δ0 g + φ * D g + 2 * r D δ0 intermediate_field_witness φ g := by
  unfold r; ring

variable {D v δ0 intermediate_field_witness q0 q_bracket_bound φ}
variable (hc : ∀ g, v (intermediate_field_witness g - δ0 g - φ * D g) ≤ v 2 * v g) (pair_zero_eq_encode_decode_state : q_add_mul_structure v δ0 q0)
  (f1 : q_add_mul_structure v intermediate_field_witness q_bracket_bound) (a0 : approximation_sequence 2 v δ0)
include hc

theorem valuation_r_le_valuation_g (g : F) : v (r D δ0 intermediate_field_witness φ g) ≤ v g := by
  have e : intermediate_field_witness g - δ0 g - φ * D g = 2 * r D δ0 intermediate_field_witness φ g := by unfold r; ring
  have h := hc g
  rw [e, map_mul] at h
  exact (mul_le_mul_iff_right₀ (valuation_of_two_positive_quadratic_error_valuation_bounds v)).mp h

include pair_zero_eq_encode_decode_state f1

theorem epsilon_bound_le_two_lambda (x : F) : v (sc_nnreal D δ0 intermediate_field_witness q0 q_bracket_bound φ x) ≤ v x ^ 2 := by
  unfold sc_nnreal
  refine v.map_sub_le (v.map_sub_le (f1.bound x) (pair_zero_eq_encode_decode_state.bound x)) ?_
  rw [map_pow]
  exact pow_le_pow_left' (valuation_r_le_valuation_g hc x) 2

include a0

theorem quadratic_error_additivity_bound (x y : F) :
    v (sc_nnreal D δ0 intermediate_field_witness q0 q_bracket_bound φ (x + y) - sc_nnreal D δ0 intermediate_field_witness q0 q_bracket_bound φ x - sc_nnreal D δ0 intermediate_field_witness q0 q_bracket_bound φ y) ≤
      v 2 * max (v x) (v y) ^ 2 := by
  have hA1 := f1.add x y
  have h_poly_coeff_nonneg := pair_zero_eq_encode_decode_state.add x y
  have hΔ := a0.add x y
  simp only [Nat.cast_ofNat] at hΔ
  have e : sc_nnreal D δ0 intermediate_field_witness q0 q_bracket_bound φ (x + y) - sc_nnreal D δ0 intermediate_field_witness q0 q_bracket_bound φ x - sc_nnreal D δ0 intermediate_field_witness q0 q_bracket_bound φ y =
      (q_bracket_bound (x + y) - q_bracket_bound x - q_bracket_bound y - x * y - ((intermediate_field_witness (x + y) - intermediate_field_witness x - intermediate_field_witness y) / 2) ^ 2) -
      (q0 (x + y) - q0 x - q0 y - x * y - ((δ0 (x + y) - δ0 x - δ0 y) / 2) ^ 2) +
      (δ0 (x + y) - δ0 x - δ0 y) *
        (r D δ0 intermediate_field_witness φ (x + y) - r D δ0 intermediate_field_witness φ x - r D δ0 intermediate_field_witness φ y) -
      2 * (r D δ0 intermediate_field_witness φ x * r D δ0 intermediate_field_witness φ y) -
      2 * ((r D δ0 intermediate_field_witness φ (x + y) - r D δ0 intermediate_field_witness φ x - r D δ0 intermediate_field_witness φ y) * r D δ0 intermediate_field_witness φ x) -
      2 * ((r D δ0 intermediate_field_witness φ (x + y) - r D δ0 intermediate_field_witness φ x - r D δ0 intermediate_field_witness φ y) * r D δ0 intermediate_field_witness φ y) := by
    rw [r_decomposition_identity D δ0 intermediate_field_witness φ (x + y), r_decomposition_identity D δ0 intermediate_field_witness φ x, r_decomposition_identity D δ0 intermediate_field_witness φ y, map_add D x y]
    unfold sc_nnreal; ring
  rw [e]
  have hx : v x ≤ max (v x) (v y) := le_max_left _ _
  have hy : v y ≤ max (v x) (v y) := le_max_right _ _
  have h_config_exists := (valuation_r_le_valuation_g hc x).trans hx
  have r_eq_aeval_ratio := (valuation_r_le_valuation_g hc y).trans hy
  have hRs := (valuation_r_le_valuation_g hc (x + y)).trans (v.map_add x y)
  have hX : v (r D δ0 intermediate_field_witness φ (x + y) - r D δ0 intermediate_field_witness φ x - r D δ0 intermediate_field_witness φ y) ≤ max (v x) (v y) :=
    v.map_sub_le (v.map_sub_le hRs h_config_exists) r_eq_aeval_ratio
  have sq' : max (v x) (v y) ^ 2 = max (v x) (v y) * max (v x) (v y) := sq _
  have h3 : v ((δ0 (x + y) - δ0 x - δ0 y) *
      (r D δ0 intermediate_field_witness φ (x + y) - r D δ0 intermediate_field_witness φ x - r D δ0 intermediate_field_witness φ y)) ≤ v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, sq', ← mul_assoc]; exact mul_le_mul' hΔ hX
  have h4 : v (2 * (r D δ0 intermediate_field_witness φ x * r D δ0 intermediate_field_witness φ y)) ≤ v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' h_config_exists r_eq_aeval_ratio)
  have h5 : v (2 * ((r D δ0 intermediate_field_witness φ (x + y) - r D δ0 intermediate_field_witness φ x - r D δ0 intermediate_field_witness φ y) * r D δ0 intermediate_field_witness φ x)) ≤
      v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hX h_config_exists)
  have reduction_coordinate_height_dichotomy : v (2 * ((r D δ0 intermediate_field_witness φ (x + y) - r D δ0 intermediate_field_witness φ x - r D δ0 intermediate_field_witness φ y) * r D δ0 intermediate_field_witness φ y)) ≤
      v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hX r_eq_aeval_ratio)
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_sub_le hA1 h_poly_coeff_nonneg) h3) h4) h5) reduction_coordinate_height_dichotomy

theorem quadratic_error_multiplication_bound (x y : F) :
    v (sc_nnreal D δ0 intermediate_field_witness q0 q_bracket_bound φ (x * y) - x ^ 2 * sc_nnreal D δ0 intermediate_field_witness q0 q_bracket_bound φ y -
      y ^ 2 * sc_nnreal D δ0 intermediate_field_witness q0 q_bracket_bound φ x) ≤ v 2 * (v x * v y) ^ 2 := by
  have hA1 := f1.mul x y
  have h_poly_coeff_nonneg := pair_zero_eq_encode_decode_state.mul x y
  have hΔ := a0.mul x y
  simp only [Nat.cast_ofNat] at hΔ
  have e : sc_nnreal D δ0 intermediate_field_witness q0 q_bracket_bound φ (x * y) - x ^ 2 * sc_nnreal D δ0 intermediate_field_witness q0 q_bracket_bound φ y -
      y ^ 2 * sc_nnreal D δ0 intermediate_field_witness q0 q_bracket_bound φ x =
      (q_bracket_bound (x * y) - x ^ 2 * q_bracket_bound y - y ^ 2 * q_bracket_bound x - ((intermediate_field_witness (x * y) - x * intermediate_field_witness y - y * intermediate_field_witness x) / 2) ^ 2) -
      (q0 (x * y) - x ^ 2 * q0 y - y ^ 2 * q0 x - ((δ0 (x * y) - x * δ0 y - y * δ0 x) / 2) ^ 2) +
      (δ0 (x * y) - x * δ0 y - y * δ0 x) *
        (r D δ0 intermediate_field_witness φ (x * y) - x * r D δ0 intermediate_field_witness φ y - y * r D δ0 intermediate_field_witness φ x) -
      2 * ((x * y) * (r D δ0 intermediate_field_witness φ x * r D δ0 intermediate_field_witness φ y)) -
      2 * ((r D δ0 intermediate_field_witness φ (x * y) - x * r D δ0 intermediate_field_witness φ y - y * r D δ0 intermediate_field_witness φ x) *
        (x * r D δ0 intermediate_field_witness φ y)) -
      2 * ((r D δ0 intermediate_field_witness φ (x * y) - x * r D δ0 intermediate_field_witness φ y - y * r D δ0 intermediate_field_witness φ x) *
        (y * r D δ0 intermediate_field_witness φ x)) := by
    rw [r_decomposition_identity D δ0 intermediate_field_witness φ (x * y), r_decomposition_identity D δ0 intermediate_field_witness φ x, r_decomposition_identity D δ0 intermediate_field_witness φ y, D.leibniz x y,
      smul_eq_mul, smul_eq_mul]
    unfold sc_nnreal; ring
  rw [e]
  have h_config_exists := valuation_r_le_valuation_g hc x
  have r_eq_aeval_ratio := valuation_r_le_valuation_g hc y
  have hxy : v (x * r D δ0 intermediate_field_witness φ y) ≤ v x * v y := by rw [map_mul]; exact mul_le_mul' le_rfl r_eq_aeval_ratio
  have hyx : v (y * r D δ0 intermediate_field_witness φ x) ≤ v x * v y := by
    rw [map_mul, mul_comm (v x)]; exact mul_le_mul' le_rfl h_config_exists
  have hRs : v (r D δ0 intermediate_field_witness φ (x * y)) ≤ v x * v y := (valuation_r_le_valuation_g hc (x * y)).trans (map_mul v x y).le
  have hY : v (r D δ0 intermediate_field_witness φ (x * y) - x * r D δ0 intermediate_field_witness φ y - y * r D δ0 intermediate_field_witness φ x) ≤ v x * v y :=
    v.map_sub_le (v.map_sub_le hRs hxy) hyx
  have sq' : (v x * v y) ^ 2 = (v x * v y) * (v x * v y) := sq _
  have h3 : v ((δ0 (x * y) - x * δ0 y - y * δ0 x) *
      (r D δ0 intermediate_field_witness φ (x * y) - x * r D δ0 intermediate_field_witness φ y - y * r D δ0 intermediate_field_witness φ x)) ≤
        v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, sq', ← mul_assoc]; exact mul_le_mul' hΔ hY
  have h4 : v (2 * ((x * y) * (r D δ0 intermediate_field_witness φ x * r D δ0 intermediate_field_witness φ y))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, map_mul, map_mul, sq']
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' h_config_exists r_eq_aeval_ratio))
  have h5 : v (2 * ((r D δ0 intermediate_field_witness φ (x * y) - x * r D δ0 intermediate_field_witness φ y - y * r D δ0 intermediate_field_witness φ x) *
      (x * r D δ0 intermediate_field_witness φ y))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hY hxy)
  have reduction_coordinate_height_dichotomy : v (2 * ((r D δ0 intermediate_field_witness φ (x * y) - x * r D δ0 intermediate_field_witness φ y - y * r D δ0 intermediate_field_witness φ x) *
      (y * r D δ0 intermediate_field_witness φ x))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hY hyx)
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_sub_le hA1 h_poly_coeff_nonneg) h3) h4) h5) reduction_coordinate_height_dichotomy

end Core

end quadratic_error_valuation_bounds

namespace quadratic_error_valuation_bounds

section Key
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ}

omit [Algebra K F] in
theorem valuation_mul_bound_valuation_bounds_for_derivations {x y x' y' : F} (hx : v x ≤ v x') (hy : v y ≤ v y') : v (x * y) ≤ v (x' * y') := by
  rw [map_mul, map_mul]; exact mul_le_mul' hx hy

omit [Algebra K F] in
theorem valuation_pow_monotone {x y : F} (n : ℕ) (h : v x ≤ v y) : v (x ^ n) ≤ v (y ^ n) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h n

omit [Algebra K F] in
theorem valuation_two_mul_le (x : F) : v (2 * x) ≤ v x := by
  rw [map_mul]
  refine mul_le_of_le_one_left' ?_
  rw [← one_add_one_eq_two]
  exact v.map_add_le (by simp) (by simp)

omit [Algebra K F] in
theorem valuation_product_bound_quadratic_error_valuation_bounds (c : Γ) {P Q : F} (hP : v P ≤ c) (hQ : v Q ≤ c) : v (2 * (P * Q)) ≤ v 2 * c ^ 2 := by
  rw [map_mul, map_mul, sq]; exact mul_le_mul' le_rfl (mul_le_mul' hP hQ)

variable (T : F → F)
  (bound_add_diophantine_approximation_bounds_7 : ∀ x y, v (T (x + y) - T x - T y) ≤ v 2 * max (v x) (v y) ^ 2)
  (hmul : ∀ x y, v (T (x * y) - x ^ 2 * T y - y ^ 2 * T x) ≤ v 2 * (v x * v y) ^ 2)
  (hle : ∀ x, v (T x) ≤ v x ^ 2) {t : F} (ht : is_special_element_valuation_dichotomy_main v t)
  (hB : ∀ g, v (D g * t) ≤ v g * v (D t))
include bound_add_diophantine_approximation_bounds_7 hmul hle ht hB

theorem def_reindex_slice (g : F) : v (D t ^ 2 * T g - D g ^ 2 * T t) ≤ v (2 * g ^ 2 * D t ^ 2) := by
  obtain ⟨a, b, he⟩ := ht.2.2 g
  obtain ⟨e, e_def⟩ : ∃ e, e = g - a ^ 2 - t * b ^ 2 := ⟨_, rfl⟩
  have hg : g = a ^ 2 + t * b ^ 2 + e := by rw [e_def]; ring
  rw [← e_def] at he
  have h2 : v (2 : F) ≤ 1 := by
    rw [← one_add_one_eq_two]; exact v.map_add_le (by simp) (by simp)
  have e2_intertwining : v e ≤ v g := he.trans (mul_le_of_le_one_left' h2)
  have hS : v (a ^ 2 + t * b ^ 2) ≤ v g := by
    rw [show a ^ 2 + t * b ^ 2 = g - e by rw [hg]; ring]
    exact (v.map_sub g e).trans (max_le le_rfl e2_intertwining)
  have boolean_component_weight := ht.2.1 a b
  rw [boolean_component_weight] at hS
  have ha : v a ^ 2 ≤ v g := (le_max_left _ _).trans hS
  have product_valuation_bound_relation_valuation_construction : v t * v b ^ 2 ≤ v g := (le_max_right _ _).trans hS
  have main_implication_one_holds_number_theoretic_transfer : v (a ^ 2) ≤ v g := by rw [map_pow]; exact ha
  have h_val_bound : v (t * b ^ 2) ≤ v g := by rw [map_mul, map_pow]; exact product_valuation_bound_relation_valuation_construction
  have hS2 : v (a ^ 2 + t * b ^ 2) ≤ v g := by rw [boolean_component_weight]; exact max_le ha product_valuation_bound_relation_valuation_construction
  have weighted_finsupp_sum_def : v (T e) ≤ v 2 * v g ^ 2 := by
    refine (hle e).trans ?_
    rw [sq, sq, ← mul_assoc]; exact mul_le_mul' he e2_intertwining
  have E2 := (bound_add_diophantine_approximation_bounds_7 (a ^ 2 + t * b ^ 2) e).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hS2 e2_intertwining) 2))
  have lie_adjugation_intertwining := (bound_add_diophantine_approximation_bounds_7 (a ^ 2) (t * b ^ 2)).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (max_le main_implication_one_holds_number_theoretic_transfer h_val_bound) 2))
  have weight_decomposition_proximity : v (2 * (a ^ 2 * T a)) ≤ v 2 * v g ^ 2 :=
    valuation_product_bound_quadratic_error_valuation_bounds _ main_implication_one_holds_number_theoretic_transfer ((hle a).trans ha)
  have valuation_integrality_spectral := hmul a a
  rw [← sq a, ← sq (v a)] at valuation_integrality_spectral
  have h_spectral_bound := valuation_integrality_spectral.trans (mul_le_mul' le_rfl (pow_le_pow_left' ha 2))
  have E6 : v (2 * ((t * b ^ 2) * (t * T b))) ≤ v 2 * v g ^ 2 := by
    refine valuation_product_bound_quadratic_error_valuation_bounds _ h_val_bound ((valuation_mul_bound_valuation_bounds_for_derivations le_rfl ((hle b).trans_eq (map_pow v b 2).symm)).trans h_val_bound)
  have E7 : v (t ^ 2 * (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b)) ≤ v 2 * v g ^ 2 := by
    have h7 := hmul b b
    rw [← sq b, ← sq (v b)] at h7
    rw [map_mul, map_pow]
    calc v t ^ 2 * v (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b)
        ≤ v t ^ 2 * (v 2 * (v b ^ 2) ^ 2) := mul_le_mul' le_rfl h7
      _ = v 2 * (v t * v b ^ 2) ^ 2 := by rw [mul_pow, mul_left_comm]
      _ ≤ v 2 * v g ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' product_valuation_bound_relation_valuation_construction 2)
  have E8 := hmul t (b ^ 2)
  rw [map_pow] at E8
  have w_trans_bound := E8.trans (mul_le_mul' le_rfl (pow_le_pow_left' product_valuation_bound_relation_valuation_construction 2))
  have hA : v (T g - (b ^ 2) ^ 2 * T t) ≤ v (2 * g ^ 2) := by
    rw [map_mul, map_pow]
    have eq : T g - (b ^ 2) ^ 2 * T t =
        T e + (T (a ^ 2 + t * b ^ 2 + e) - T (a ^ 2 + t * b ^ 2) - T e) +
        (T (a ^ 2 + t * b ^ 2) - T (a ^ 2) - T (t * b ^ 2)) + 2 * (a ^ 2 * T a) +
        (T (a ^ 2) - a ^ 2 * T a - a ^ 2 * T a) + 2 * ((t * b ^ 2) * (t * T b)) +
        t ^ 2 * (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b) +
        (T (t * b ^ 2) - t ^ 2 * T (b ^ 2) - (b ^ 2) ^ 2 * T t) := by
      rw [← hg]; ring
    rw [eq]
    exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_add_le weighted_finsupp_sum_def E2) lie_adjugation_intertwining) weight_decomposition_proximity) h_spectral_bound) E6) E7) w_trans_bound
  obtain ⟨Z, h_z_def⟩ : ∃ Z, Z = 2 * a * D a + 2 * t * b * D b + D e := ⟨_, rfl⟩
  have h_valuation_bound_7 : D g = b ^ 2 * D t + Z := by
    rw [h_z_def, hg, map_add, map_add, sq, sq, D.leibniz, D.leibniz, D.leibniz]
    simp only [smul_eq_mul]; ring
  have effective_transfer_property_holds : ∀ x, v (D x * t) ≤ v (x * D t) := fun x => (hB x).trans_eq (map_mul v x (D t)).symm
  have morphism_evaluation_at_points : v (t * Z) ≤ v (2 * (g * D t)) := by
    rw [show t * Z = 2 * (a * (D a * t)) + 2 * ((t * b) * (D b * t)) + D e * t by
      rw [h_z_def]; ring]
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · refine (valuation_mul_bound_valuation_bounds_for_derivations le_rfl (valuation_mul_bound_valuation_bounds_for_derivations le_rfl (effective_transfer_property_holds a))).trans ?_
      rw [show a * (a * D t) = a ^ 2 * D t by ring]
      exact valuation_mul_bound_valuation_bounds_for_derivations le_rfl (valuation_mul_bound_valuation_bounds_for_derivations main_implication_one_holds_number_theoretic_transfer le_rfl)
    · refine (valuation_mul_bound_valuation_bounds_for_derivations le_rfl (valuation_mul_bound_valuation_bounds_for_derivations le_rfl (effective_transfer_property_holds b))).trans ?_
      rw [show t * b * (b * D t) = (t * b ^ 2) * D t by ring]
      exact valuation_mul_bound_valuation_bounds_for_derivations le_rfl (valuation_mul_bound_valuation_bounds_for_derivations h_val_bound le_rfl)
    · refine (effective_transfer_property_holds e).trans ?_
      rw [map_mul, map_mul, map_mul, ← mul_assoc]
      exact mul_le_mul' he le_rfl
  have h_tendsto : v (T t) ≤ v (t ^ 2) := (hle t).trans_eq (map_pow v t 2).symm
  rw [h_valuation_bound_7]
  rw [show D t ^ 2 * T g - (b ^ 2 * D t + Z) ^ 2 * T t =
      D t ^ 2 * (T g - (b ^ 2) ^ 2 * T t) - T t * (2 * (b ^ 2 * D t * Z)) - T t * Z ^ 2 by ring]
  refine v.map_sub_le (v.map_sub_le ?_ ?_) ?_
  · refine (valuation_mul_bound_valuation_bounds_for_derivations le_rfl hA).trans (le_of_eq ?_)
    congr 1; ring
  · refine (valuation_mul_bound_valuation_bounds_for_derivations h_tendsto le_rfl).trans ?_
    rw [show t ^ 2 * (2 * (b ^ 2 * D t * Z)) = (t * b ^ 2) * (t * Z) * (2 * D t) by ring]
    refine (valuation_mul_bound_valuation_bounds_for_derivations (valuation_mul_bound_valuation_bounds_for_derivations h_val_bound morphism_evaluation_at_points) le_rfl).trans ?_
    rw [show g * (2 * (g * D t)) * (2 * D t) = 2 * (2 * (g ^ 2 * D t ^ 2)) by ring]
    refine (valuation_two_mul_le _).trans (le_of_eq ?_)
    congr 1; ring
  · refine (valuation_mul_bound_valuation_bounds_for_derivations h_tendsto le_rfl).trans ?_
    rw [show t ^ 2 * Z ^ 2 = (t * Z) ^ 2 by ring]
    refine (valuation_pow_monotone 2 morphism_evaluation_at_points).trans ?_
    rw [show (2 * (g * D t)) ^ 2 = 2 * (2 * (g ^ 2 * D t ^ 2)) by ring]
    refine (valuation_two_mul_le _).trans (le_of_eq ?_)
    congr 1; ring

end Key

end quadratic_error_valuation_bounds

namespace quadratic_error_valuation_bounds

section witt_vector_height_bounds
variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ} {δ0 intermediate_field_witness q0 q_bracket_bound : F → F} {φ : F}
  (hc : ∀ g, v (intermediate_field_witness g - δ0 g - φ * D g) ≤ v 2 * v g) (pair_zero_eq_encode_decode_state : q_add_mul_structure v δ0 q0)
  (f1 : q_add_mul_structure v intermediate_field_witness q_bracket_bound) (a0 : approximation_sequence 2 v δ0) {t : F} (ht : is_special_element_valuation_dichotomy_main v t)
  (hB : ∀ g, v (D g * t) ≤ v g * v (D t)) (h_diff_det : D t ≠ 0)
include hc pair_zero_eq_encode_decode_state f1 a0 ht hB h_diff_det

theorem operator_difference_valuation_bound {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v (submodule_x D intermediate_field_witness q_bracket_bound g h - submodule_x D δ0 q0 g h) ≤ v 2 * size D v δ0 g h ^ 2 := by
  have F_a_relation := def_reindex_slice (sc_nnreal D δ0 intermediate_field_witness q0 q_bracket_bound φ) (quadratic_error_additivity_bound hc pair_zero_eq_encode_decode_state f1 a0) (quadratic_error_multiplication_bound hc pair_zero_eq_encode_decode_state f1 a0)
    (epsilon_bound_le_two_lambda hc pair_zero_eq_encode_decode_state f1) ht hB
  have integral_valued_implies_bounded_denominator : ∀ z, q_bracket_bound z = q0 z + sc_nnreal D δ0 intermediate_field_witness q0 q_bracket_bound φ z + r D δ0 intermediate_field_witness φ z ^ 2 := fun z => by
    unfold sc_nnreal; ring
  have moller_column_decomposition : ∀ z, intermediate_field_witness z = δ0 z + φ * D z + 2 * r D δ0 intermediate_field_witness φ z := r_decomposition_identity D δ0 intermediate_field_witness φ
  have h_t := epsilon_bound_le_two_lambda hc pair_zero_eq_encode_decode_state f1
  have hR := valuation_r_le_valuation_g hc
  generalize sc_nnreal D δ0 intermediate_field_witness q0 q_bracket_bound φ = T at F_a_relation integral_valued_implies_bounded_denominator h_t
  generalize r D δ0 intermediate_field_witness φ = R at integral_valued_implies_bounded_denominator moller_column_decomposition hR
  have hκ : ∀ z, v (T z - D z ^ 2 * (T t / D t ^ 2)) ≤ v (2 * z ^ 2) := by
    intro z
    have hpos : 0 < v (D t ^ 2) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr (pow_ne_zero 2 h_diff_det))
    have e : D t ^ 2 * (T z - D z ^ 2 * (T t / D t ^ 2)) = D t ^ 2 * T z - D z ^ 2 * T t := by
      field_simp
    have k := F_a_relation z
    rw [← e, show 2 * z ^ 2 * D t ^ 2 = D t ^ 2 * (2 * z ^ 2) by ring, map_mul, map_mul] at k
    exact (mul_le_mul_iff_right₀ hpos).mp k
  have hj : v (delta_symbol_half D δ0 g h) ≤ size D v δ0 g h := le_max_left _ _
  have equiv_left_ne_zero : v (derivative_ratio_valuation_dichotomy_main D g) ≤ size D v δ0 g h := (le_max_left _ _).trans (le_max_right _ _)
  have h_o_le_h : v (derivative_ratio_valuation_dichotomy_main D h) ≤ size D v δ0 g h := (le_max_right _ _).trans (le_max_right _ _)
  have hρ : ∀ z, z ≠ 0 → v (R z / z) ≤ 1 := fun z hz => by
    rw [Valuation.map_div]
    exact (div_le_one₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr hz))).mpr (hR z)
  have eq : submodule_x D intermediate_field_witness q_bracket_bound g h - submodule_x D δ0 q0 g h =
      2 * (delta_symbol_half D δ0 g h * (R g / g * derivative_ratio_valuation_dichotomy_main D h - R h / h * derivative_ratio_valuation_dichotomy_main D g)) +
      2 * ((R g / g) ^ 2 * derivative_ratio_valuation_dichotomy_main D h ^ 2 + (R h / h) ^ 2 * derivative_ratio_valuation_dichotomy_main D g ^ 2 -
        (R g / g * (R h / h)) * (derivative_ratio_valuation_dichotomy_main D g * derivative_ratio_valuation_dichotomy_main D h)) +
      2 * ((T t / D t ^ 2 * derivative_ratio_valuation_dichotomy_main D h ^ 2) * derivative_ratio_valuation_dichotomy_main D g ^ 2) +
      (T g - D g ^ 2 * (T t / D t ^ 2)) / g ^ 2 * derivative_ratio_valuation_dichotomy_main D h ^ 2 +
      (T h - D h ^ 2 * (T t / D t ^ 2)) / h ^ 2 * derivative_ratio_valuation_dichotomy_main D g ^ 2 := by
    simp only [submodule_x, delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main]
    rw [moller_column_decomposition g, moller_column_decomposition h, integral_valued_implies_bounded_denominator g, integral_valued_implies_bounded_denominator h]
    ring
  rw [eq]
  have hL : v (R g / g * derivative_ratio_valuation_dichotomy_main D h - R h / h * derivative_ratio_valuation_dichotomy_main D g) ≤ size D v δ0 g h :=
    v.map_sub_le (by rw [map_mul]; exact (mul_le_of_le_one_left' (hρ g hg)).trans h_o_le_h)
      (by rw [map_mul]; exact (mul_le_of_le_one_left' (hρ h hh)).trans equiv_left_ne_zero)
  have T1 := valuation_product_bound_quadratic_error_valuation_bounds _ hj hL
  have iterated_tower_bounds : v (2 * ((R g / g) ^ 2 * derivative_ratio_valuation_dichotomy_main D h ^ 2 + (R h / h) ^ 2 * derivative_ratio_valuation_dichotomy_main D g ^ 2 -
      (R g / g * (R h / h)) * (derivative_ratio_valuation_dichotomy_main D g * derivative_ratio_valuation_dichotomy_main D h))) ≤ v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul]
    refine mul_le_mul' le_rfl (v.map_sub_le (v.map_add_le ?_ ?_) ?_)
    · rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' (hρ g hg) 2)).trans (pow_le_pow_left' h_o_le_h 2)
    · rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' (hρ h hh) 2)).trans (pow_le_pow_left' equiv_left_ne_zero 2)
    · rw [map_mul, map_mul, map_mul]
      refine (mul_le_of_le_one_left' (mul_le_one' (hρ g hg) (hρ h hh))).trans ?_
      rw [sq]; exact mul_le_mul' equiv_left_ne_zero h_o_le_h
  have hC : v (T t / D t ^ 2 * derivative_ratio_valuation_dichotomy_main D h ^ 2) ≤ 1 := by
    rw [derivative_ratio_valuation_dichotomy_main, div_pow, div_mul_div_comm, Valuation.map_div]
    refine (div_le_one₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr
      (mul_ne_zero (pow_ne_zero 2 h_diff_det) (pow_ne_zero 2 hh))))).mpr ?_
    calc v (T t * D h ^ 2) ≤ v (t ^ 2 * D h ^ 2) :=
          valuation_mul_bound_valuation_bounds_for_derivations ((h_t t).trans_eq (map_pow v t 2).symm) le_rfl
      _ = v ((D h * t) ^ 2) := by rw [show t ^ 2 * D h ^ 2 = (D h * t) ^ 2 by ring]
      _ ≤ v ((h * D t) ^ 2) := valuation_pow_monotone 2 ((hB h).trans_eq (map_mul v h (D t)).symm)
      _ = v (D t ^ 2 * h ^ 2) := by rw [show (h * D t) ^ 2 = D t ^ 2 * h ^ 2 by ring]
  have approximation_hypotheses_valuation_definitions : v (2 * ((T t / D t ^ 2 * derivative_ratio_valuation_dichotomy_main D h ^ 2) * derivative_ratio_valuation_dichotomy_main D g ^ 2)) ≤ v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_mul]
    refine mul_le_mul' le_rfl ((mul_le_of_le_one_left' hC).trans ?_)
    rw [map_pow]; exact pow_le_pow_left' equiv_left_ne_zero 2
  have hk : ∀ z, z ≠ 0 → v ((T z - D z ^ 2 * (T t / D t ^ 2)) / z ^ 2) ≤ v 2 := fun z hz => by
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr (pow_ne_zero 2 hz)))]
    exact (hκ z).trans_eq (map_mul v 2 (z ^ 2))
  have diophantine_approximation_and_covering : v ((T g - D g ^ 2 * (T t / D t ^ 2)) / g ^ 2 * derivative_ratio_valuation_dichotomy_main D h ^ 2) ≤
      v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_pow]; exact mul_le_mul' (hk g hg) (pow_le_pow_left' h_o_le_h 2)
  have T5 : v ((T h - D h ^ 2 * (T t / D t ^ 2)) / h ^ 2 * derivative_ratio_valuation_dichotomy_main D g ^ 2) ≤
      v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_pow]; exact mul_le_mul' (hk h hh) (pow_le_pow_left' equiv_left_ne_zero 2)
  exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le T1 iterated_tower_bounds) approximation_hypotheses_valuation_definitions) diophantine_approximation_and_covering) T5

end witt_vector_height_bounds

end quadratic_error_valuation_bounds

theorem quadratic_error_valuation_bounds : derivation_difference_bound := by
  intro K F _ _ _ _ _ D u hu S q0 q hb rational_in_zmultiples_implies_zero hf d g h hg hh
  obtain ⟨t, ht⟩ := hb
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have h_diff_det : D t ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij⟩ := hu.coprime_quadruple_derivative_nonzero
    have h1 := ht.2 (u i / u j)
    rw [h0, map_zero, mul_zero] at h1
    have h2 : D (u i / u j) * t = 0 := (S.base_valuation).zero_iff.mp (le_antisymm h1 zero_le)
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hij h3
    · exact ht.1.1 h3
  exact bounded_height_framework.valuation_dichotomy_main.quadratic_error_valuation_bounds.operator_difference_valuation_bound hφ rational_in_zmultiples_implies_zero (bounded_height_framework.valuation_dichotomy_main.quadratic_error_valuation_bounds.bound_preservation S d (hf d)) S.alpha_idempotent_on_projection
    ht.1 ht.2 h_diff_det hg hh

end bounded_height_framework.valuation_dichotomy_main
