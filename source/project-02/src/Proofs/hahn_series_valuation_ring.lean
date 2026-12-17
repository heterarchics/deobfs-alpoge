import Proofs.valuation_order_transfer

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace valuation_approximation_quartic

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]


lemma valuation_inv_negates (j : K →ₐ[κ] κ⸨X⸩) {z : K} (hz : z ≠ 0) : (j z⁻¹).order = -(j z).order := by
  have h1 : j z ≠ 0 := (map_ne_zero j).mpr hz
  have h2 : j z⁻¹ ≠ 0 := (map_ne_zero j).mpr (inv_ne_zero hz)
  have := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hz, map_one, HahnSeries.order_one] at this
  omega

def ring (j : K →ₐ[κ] κ⸨X⸩) : ValuationSubring K where
  carrier := {z | 0 ≤ (j z).order}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    rcases eq_or_ne (j a) 0 with h1 | h1
    · simp [h1]
    rcases eq_or_ne (j b) 0 with h2 | h2
    · simp [h2]
    rw [HahnSeries.order_mul h1 h2]; omega
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    rcases eq_or_ne (j a + j b) 0 with h | h
    · simp [h]
    exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [HahnSeries.order_neg] using ha
  mem_or_inv_mem' z := by
    rcases eq_or_ne z 0 with rfl | hz
    · left; simp
    show 0 ≤ (j z).order ∨ 0 ≤ (j z⁻¹).order
    rw [valuation_inv_negates j hz]; omega

lemma mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation {j : K →ₐ[κ] κ⸨X⸩} {z : K} : z ∈ ring j ↔ 0 ≤ (j z).order := Iff.rfl

lemma algebra_map_eq_hahn_C_valuation_approximation_quartic (c : κ) : algebraMap κ κ⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

lemma algebra_map_in_ring_j (j : K →ₐ[κ] κ⸨X⸩) (c : κ) : algebraMap κ K c ∈ ring j := by
  rw [mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation, AlgHom.commutes, algebra_map_eq_hahn_C_valuation_approximation_quartic]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [HahnSeries.order_C]

lemma valuation_lt_one_iff_inv_notin (P : ValuationSubring K) {z : K} (hz : z ≠ 0) : P.valuation z < 1 ↔ z⁻¹ ∉ P := by
  rw [← P.valuation_le_one_iff, map_inv₀, not_le,
    one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz))]

lemma valuation_lt_one_iff_order_pos {j : K →ₐ[κ] κ⸨X⸩} {z : K} (hz : z ≠ 0) :
    (ring j).valuation z < 1 ↔ 0 < (j z).order := by
  rw [valuation_lt_one_iff_inv_notin _ hz, mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation, valuation_inv_negates j hz]; omega

lemma valuation_of_exp_value {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h : (ring j).valuation z = 1) : (j z).order = 0 := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have h1 : z ∈ ring j := (ring j).mem_of_valuation_le_one _ h.le
  have h2 : z⁻¹ ∈ ring j := (ring j).mem_of_valuation_le_one _ (by rw [map_inv₀, h, inv_one])
  rw [mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation] at h1 h2; rw [valuation_inv_negates j hz] at h2; omega

lemma valuation_lt_one_implies_coeff_zero {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h : (ring j).valuation z < 1) : (j z).coeff 0 = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  exact HahnSeries.coeff_eq_zero_of_lt_order ((valuation_lt_one_iff_order_pos hz).mp h)

lemma approx_x_valuation_lt_one {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : hahn_series_embedding_condition j x y a b) :
    (ring j).valuation (x - algebraMap κ K a) < 1 := by
  have : j (x - algebraMap κ K a) = HahnSeries.single 1 1 := by
    rw [map_sub, hj.1, AlgHom.commutes]; ring
  have hz : x - algebraMap κ K a ≠ 0 := by
    intro h; rw [h, map_zero] at this
    exact one_ne_zero (HahnSeries.single_eq_zero_iff.mp this.symm)
  rw [valuation_lt_one_iff_order_pos hz, this, HahnSeries.order_single one_ne_zero]; norm_num

lemma approx_y_valuation_lt_one {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : hahn_series_embedding_condition j x y a b) :
    (ring j).valuation (y - algebraMap κ K b) < 1 := by
  rcases eq_or_ne (y - algebraMap κ K b) 0 with h | hz
  · rw [h, map_zero]; exact zero_lt_one
  rw [valuation_lt_one_iff_order_pos hz]
  have hm : 0 ≤ (j (y - algebraMap κ K b)).order :=
    sub_mem (mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation.mpr hj.2.1.ge) (algebra_map_in_ring_j j b)
  have hc : (j (y - algebraMap κ K b)).coeff 0 = 0 := by
    rw [map_sub, AlgHom.commutes, algebra_map_eq_hahn_C_valuation_approximation_quartic, HahnSeries.coeff_sub, hj.2.2.1, HahnSeries.C_apply,
      HahnSeries.coeff_single_same, sub_self]
  have kernel_nonzero : j (y - algebraMap κ K b) ≠ 0 := (map_ne_zero j).mpr hz
  rcases hm.lt_or_eq with h | h
  · exact h
  · exfalso; apply kernel_nonzero; rw [← HahnSeries.coeff_order_eq_zero, ← h]; exact hc


section
variable {P : ValuationSubring K}

lemma valuation_le_one_of_mem_valuation_approximation_quartic {z : K} (h : z ∈ P) : P.valuation z ≤ 1 := (P.valuation_le_one_iff _).mpr h

lemma valuation_algebra_map_scaling (hκ : ∀ a, algebraMap κ K a ∈ P) {c : κ} (hc : c ≠ 0) :
    P.valuation (algebraMap κ K c) = 1 := by
  apply le_antisymm (valuation_le_one_of_mem_valuation_approximation_quartic (hκ c))
  have h := valuation_le_one_of_mem_valuation_approximation_quartic (hκ c⁻¹)
  rw [map_inv₀, map_inv₀] at h
  have kernel_nonzero : P.valuation (algebraMap κ K c) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hc)
  exact (inv_le_one₀ (zero_lt_iff.mpr kernel_nonzero)).mp h

lemma valuation_one_or_neg_one_eq_one (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} {c : κ} (hc : c ≠ 0)
    (h : P.valuation (z - algebraMap κ K c) < 1) : P.valuation z = 1 := by
  rw [Valuation.map_eq_of_sub_lt _ (h.trans_eq (valuation_algebra_map_scaling hκ hc).symm), valuation_algebra_map_scaling hκ hc]

lemma mul_small_by_member {a A : K} (ha : P.valuation a < 1) (hA : A ∈ P) : P.valuation (a * A) < 1 := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_le_one_of_mem_valuation_approximation_quartic hA)) ha

lemma sqrt_mem_of_sq_mem {s : K} (h : s ^ 2 ∈ P) : s ∈ P := by
  rcases P.mem_or_inv_mem s with hs | hs
  · exact hs
  rcases eq_or_ne s 0 with rfl | h0
  · exact P.zero_mem
  have : s = s ^ 2 * s⁻¹ := by field_simp
  rw [this]; exact mul_mem h hs

lemma difference_factorization_valuation {s b : K} (h : P.valuation (s ^ 2 - b ^ 2) < 1) (hs : s ∈ P) (hb : b ∈ P) :
    P.valuation (s - b) < 1 ∨ P.valuation (s + b) < 1 := by
  rw [show s ^ 2 - b ^ 2 = (s - b) * (s + b) by ring, map_mul] at h
  by_contra hc
  simp only [not_or, not_lt] at hc
  have h1 : P.valuation (s - b) = 1 := le_antisymm (valuation_le_one_of_mem_valuation_approximation_quartic (sub_mem hs hb)) hc.1
  have h2 : P.valuation (s + b) = 1 := le_antisymm (valuation_le_one_of_mem_valuation_approximation_quartic (add_mem hs hb)) hc.2
  rw [h1, h2, one_mul] at h; exact lt_irrefl _ h

lemma aeval_fin_bot_in_adjoin (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} (hz : z ∈ P) (p : κ[X]) :
    aeval z p ∈ P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hκ c) (pow_mem hz n)

lemma aeval_close_to_eval_valuation_approximation_quartic (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} {a : κ} (element_in_b : z ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (p : κ[X]) :
    P.valuation (aeval z p - algebraMap κ K (p.eval a)) < 1 := by
  obtain ⟨r, hr⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := a) (p := p)
  have h := congrArg (aeval z) hr
  simp only [map_sub, map_mul, aeval_C, aeval_X] at h
  rw [h]; exact mul_small_by_member hz (aeval_fin_bot_in_adjoin hκ element_in_b r)

lemma sqrt_close_to_sqrt_eval (hκ : ∀ a, algebraMap κ K a ∈ P) {z s : K} {a b : κ} {p : κ[X]} (element_in_b : z ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (hs : s ^ 2 = aeval z p) (hb : b ^ 2 = p.eval a) :
    s ∈ P ∧ (P.valuation (s - algebraMap κ K b) < 1 ∨ P.valuation (s + algebraMap κ K b) < 1) := by
  have hsP : s ∈ P := sqrt_mem_of_sq_mem (hs ▸ aeval_fin_bot_in_adjoin hκ element_in_b p)
  refine ⟨hsP, difference_factorization_valuation ?_ hsP (hκ b)⟩
  rw [← map_pow, hb, hs]; exact aeval_close_to_eval_valuation_approximation_quartic hκ element_in_b hz p

lemma valuation_approximation_bound_valuation_approximation_quartic (hκ : ∀ a, algebraMap κ K a ∈ P) {z s : K} {a b : κ} (element_in_b : z ∈ P) (hsP : s ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (hs : P.valuation (s - algebraMap κ K b) < 1)
    (p q : κ[X]) :
    P.valuation (aeval z p + aeval z q * s - algebraMap κ K (p.eval a + q.eval a * b)) < 1 := by
  have : aeval z p + aeval z q * s - algebraMap κ K (p.eval a + q.eval a * b) =
      (aeval z p - algebraMap κ K (p.eval a)) + ((aeval z q - algebraMap κ K (q.eval a)) * s +
        (s - algebraMap κ K b) * algebraMap κ K (q.eval a)) := by
    simp only [map_add, map_mul]; ring
  rw [this]
  exact Valuation.map_add_lt _ (aeval_close_to_eval_valuation_approximation_quartic hκ element_in_b hz p)
    (Valuation.map_add_lt _ (mul_small_by_member (aeval_close_to_eval_valuation_approximation_quartic hκ element_in_b hz q) hsP) (mul_small_by_member hs (hκ _)))

end


def quartic_poly_t (t : κ) : κ[X] := C (5 * t ^ 2 - 6 * t + 5) * X ^ 4 - C (18 * t ^ 2 - 12 * t + 2) * X ^ 3 +
  C (27 * t ^ 2 - 18 * t + 3) * X ^ 2 - C (20 * t ^ 2 - 12 * t) * X + C (6 * t ^ 2)

def linear_poly_t (t : κ) : κ[X] := C (2 * t - 2) * X - C (2 * t)

def reversed_quartic_poly_t (t : κ) : κ[X] := C (5 * t ^ 2 - 6 * t + 5) - C (18 * t ^ 2 - 12 * t + 2) * X +
  C (27 * t ^ 2 - 18 * t + 3) * X ^ 2 - C (20 * t ^ 2 - 12 * t) * X ^ 3 + C (6 * t ^ 2) * X ^ 4

def reversed_linear_poly_t (t : κ) : κ[X] := C (2 * t - 2) - C (2 * t) * X

abbrev color_count (t : κ) (x y : K) : K := aeval x (quartic_poly_t t) + aeval x (-linear_poly_t t) * y

abbrev congruence_bound (t : κ) (x y : K) : K := aeval x (quartic_poly_t t) + aeval x (linear_poly_t t) * y

lemma factorization_valuation_approximation_quartic (t : κ) (x : K) : aeval x (combined_field_map t) = (4 * x ^ 2 - 4 * x + 3) *
    (algebraMap κ K t * (x - 1) ^ 2 + x * (x + 2)) *
      (algebraMap κ K t * ((x - 1) * (x - 3)) + x ^ 2) := by
  simp only [combined_field_map, map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C, map_ofNat, map_one]

lemma expanded_form (t : κ) : combined_field_map t = C (4 * t ^ 2 + 8 * t + 4) * X ^ 6 +
    C (-28 * t ^ 2 - 24 * t + 4) * X ^ 5 + C (75 * t ^ 2 + 6 * t - 5) * X ^ 4 +
    C (-106 * t ^ 2 + 28 * t + 6) * X ^ 3 + C (88 * t ^ 2 - 36 * t) * X ^ 2 +
    C (-42 * t ^ 2 + 18 * t) * X + C (9 * t ^ 2) := by
  simp only [combined_field_map, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring

lemma leading_coefficient (t : κ) : (combined_field_map t).coeff 6 = 4 * (t + 1) ^ 2 := by
  rw [expanded_form]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num; ring

lemma as_ratio (t : κ) (x y : K) :
    rational_function (algebraMap κ K t) x y = color_count t x y / ((algebraMap κ K t - 3) ^ 2 * x ^ 4) := by
  simp only [rational_function, color_count, quartic_poly_t, linear_poly_t, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  ring

lemma norm_eq_determinant (t : κ) (x y : K) (hy : y ^ 2 = aeval x (combined_field_map t)) :
    color_count t x y * congruence_bound t x y = (algebraMap κ K t - 3) ^ 2 * (3 * algebraMap κ K t - 1) ^ 2 * x ^ 4 *
      (x - 1) ^ 4 := by
  rw [factorization_valuation_approximation_quartic] at hy
  simp only [color_count, congruence_bound, quartic_poly_t, linear_poly_t, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  linear_combination (-((2 * algebraMap κ K t - 2) * x - 2 * algebraMap κ K t) ^ 2) * hy

lemma infimum_equals_val_at_argmin (t : κ) (x y : K) (hx : x ≠ 0) (ht : algebraMap κ K t - 3 ≠ 0) :
    rational_function (algebraMap κ K t) x y * (algebraMap κ K t - 3) ^ 2 =
      aeval x⁻¹ (reversed_quartic_poly_t t) + aeval x⁻¹ (-reversed_linear_poly_t t) * (y / x ^ 3) := by
  rw [as_ratio]
  simp only [color_count, quartic_poly_t, linear_poly_t, reversed_quartic_poly_t, reversed_linear_poly_t, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  field_simp
  try ring

lemma twelve_nonzero (reduction_coordinate_height_dichotomy : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0) : (12 : κ) ≠ 0 := by
  have : (12 : κ) = 2 * 6 := by norm_num
  rw [this]; exact mul_ne_zero h2 reduction_coordinate_height_dichotomy

lemma eval_zero_neg_linear_identity (t : κ) : (quartic_poly_t t).eval 0 + (-linear_poly_t t).eval 0 * (3 * t) = 12 * t ^ 2 := by
  simp [quartic_poly_t, linear_poly_t]; ring
lemma e2 (t : κ) : (quartic_poly_t t).eval 0 + (linear_poly_t t).eval 0 * -(3 * t) = 12 * t ^ 2 := by
  simp [quartic_poly_t, linear_poly_t]; ring
lemma eval_one_neg_three_sum_twelve (t : κ) : (quartic_poly_t t).eval 1 + (-linear_poly_t t).eval 1 * 3 = 12 := by
  simp [quartic_poly_t, linear_poly_t]; ring
lemma eval_one_plus_three_sum_twelve (t : κ) : (quartic_poly_t t).eval 1 + (linear_poly_t t).eval 1 * -3 = 12 := by
  simp [quartic_poly_t, linear_poly_t]; ring
lemma eval_zero_neg_poly_eq_t_minus_three_sq (t : κ) : (reversed_quartic_poly_t t).eval 0 + (-reversed_linear_poly_t t).eval 0 * (2 * (t + 1)) = (t - 3) ^ 2 := by
  simp [reversed_quartic_poly_t, reversed_linear_poly_t]; ring
lemma eval_zero_neg_poly_eq_three_t_minus_one_sq (t : κ) : (reversed_quartic_poly_t t).eval 0 + (-reversed_linear_poly_t t).eval 0 * -(2 * (t + 1)) = (3 * t - 1) ^ 2 := by
  simp [reversed_quartic_poly_t, reversed_linear_poly_t]; ring


lemma height_one_valuation_mul (j : K →ₐ[κ] κ⸨X⸩) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (j (a * b)).order = (j a).order + (j b).order := by
  rw [map_mul]; exact HahnSeries.order_mul ((map_ne_zero j).mpr ha) ((map_ne_zero j).mpr hb)

lemma valuation_nat_pow_scales (j : K →ₐ[κ] κ⸨X⸩) (a : K) (n : ℕ) : (j (a ^ n)).order = n • (j a).order := by
  rw [map_pow, HahnSeries.order_pow]

lemma valuation_complex_scalar_zero (j : K →ₐ[κ] κ⸨X⸩) (c : κ) : (j (algebraMap κ K c)).order = 0 := by
  rw [AlgHom.commutes, algebra_map_eq_hahn_C_valuation_approximation_quartic, HahnSeries.order_C]

lemma order_shift_unit {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : hahn_series_embedding_condition j x y a b) :
    (j (x - algebraMap κ K a)).order = 1 := by
  rw [map_sub, hj.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]

lemma valuation_lt_one_from_order_nonneg {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h0 : 0 ≤ (j z).order) (hc : (j z).coeff 0 = 0) :
    (ring j).valuation z < 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [map_zero]; exact zero_lt_one
  rw [valuation_lt_one_iff_order_pos hz]
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso; apply (map_ne_zero j).mpr hz; rw [← HahnSeries.coeff_order_eq_zero, ← h]; exact hc

lemma valuation_subring_membership_from_order (j : K →ₐ[κ] κ⸨X⸩) (V : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ V)
    (hV : ∀ z ∈ V, 0 ≤ (j z).order) {z : K} (hz : 0 ≤ (j z).order) : z ∈ V := by
  by_contra hzV
  have norm_nonneg_z : z ≠ 0 := fun h => hzV (h ▸ V.zero_mem)
  have hw : z⁻¹ ∈ V := (V.mem_or_inv_mem z).resolve_left hzV
  have hw1 : V.valuation z⁻¹ < 1 := by rw [valuation_lt_one_iff_inv_notin V (inv_ne_zero norm_nonneg_z), inv_inv]; exact hzV
  have add_order_eq_n : (j z⁻¹).order = 0 := by
    have := hV _ hw; rw [valuation_inv_negates j norm_nonneg_z] at this ⊢; omega
  have hc0 : (j z⁻¹).coeff 0 ≠ 0 := by
    rw [← add_order_eq_n]; exact fun h =>
      ((map_ne_zero j).mpr (inv_ne_zero norm_nonneg_z)) (HahnSeries.coeff_order_eq_zero.mp h)
  set c := (j z⁻¹).coeff 0 with hc
  have he1 : V.valuation (z⁻¹ - algebraMap κ K c) = 1 :=
    valuation_one_or_neg_one_eq_one hκ (neg_ne_zero.mpr hc0) (by rwa [map_neg, sub_neg_eq_add, sub_add_cancel])
  have he0 : z⁻¹ - algebraMap κ K c ≠ 0 := by
    intro h; rw [h, map_zero] at he1; exact zero_ne_one he1
  have hinv : (z⁻¹ - algebraMap κ K c)⁻¹ ∈ V :=
    V.mem_of_valuation_le_one _ (by rw [map_inv₀, he1, inv_one])
  have h1 := hV _ hinv
  rw [valuation_inv_negates j he0] at h1
  have hm : 0 ≤ (j (z⁻¹ - algebraMap κ K c)).order :=
    sub_mem (show z⁻¹ ∈ ring j from add_order_eq_n.ge) (algebra_map_in_ring_j j c)
  have hcc : (j (z⁻¹ - algebraMap κ K c)).coeff 0 = 0 := by
    rw [map_sub, AlgHom.commutes, algebra_map_eq_hahn_C_valuation_approximation_quartic, HahnSeries.coeff_sub, ← hc, HahnSeries.C_apply,
      HahnSeries.coeff_single_same, sub_self]
  have h2 := (valuation_lt_one_iff_order_pos he0).mp (valuation_lt_one_from_order_nonneg hm hcc)
  omega


lemma discriminant_formula_valuation_approximation_quartic (t : κ) (x y : K) (hy : y ^ 2 = aeval x (combined_field_map t))
    (hT : algebraMap κ K t - 3 ≠ 0) (hx : x ≠ 0) (hc : congruence_bound t x y ≠ 0) :
    rational_function (algebraMap κ K t) x y = (3 * algebraMap κ K t - 1) ^ 2 * (x - 1) ^ 4 / congruence_bound t x y := by
  rw [as_ratio, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 4 hx)) hc]
  linear_combination norm_eq_determinant t x y hy

lemma sqrt_2 (t : κ) (x y : K) (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P)
    (reduction_coordinate_height_dichotomy : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0) (height_of_finite_family_nonneg : t ≠ 0) (height_of_pair_u_one : 3 * t - 1 ≠ 0)
    (max_coefficient_norm : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) (hy : y ^ 2 = aeval x (combined_field_map t))
    (hw : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (combined_field_map t)))
    (hi : P.valuation (x - algebraMap κ K 1) < 1 → P.valuation (y - algebraMap κ K (-3)) < 1 →
      False)
    (hj : P.valuation (x - algebraMap κ K 0) < 1 → P.valuation (y - algebraMap κ K (3 * t)) < 1 →
      False) :
    rational_function (algebraMap κ K t) x y ∈ P ∧ (rational_function (algebraMap κ K t) x y)⁻¹ ∈ P := by
  have eT : algebraMap κ K t - 3 = algebraMap κ K (t - 3) := by rw [map_sub, map_ofNat]
  have h_pairing_collinear : 3 * algebraMap κ K t - 1 = algebraMap κ K (3 * t - 1) := by
    rw [map_sub, map_mul, map_ofNat, map_one]
  have hT : algebraMap κ K t - 3 ≠ 0 := by rw [eT]; exact (_root_.map_ne_zero _).mpr max_coefficient_norm
  have hT' : 3 * algebraMap κ K t - 1 ≠ 0 := by rw [h_pairing_collinear]; exact (_root_.map_ne_zero _).mpr height_of_pair_u_one
  have h_theta_vanishing : P.valuation (algebraMap κ K t - 3) = 1 := by rw [eT]; exact valuation_algebra_map_scaling hκ max_coefficient_norm
  have h_val_eq_one_2 : P.valuation (3 * algebraMap κ K t - 1) = 1 := by rw [h_pairing_collinear]; exact valuation_algebra_map_scaling hκ height_of_pair_u_one
  have hN := norm_eq_determinant t x y hy
  have H_product_rule : color_count t x y * congruence_bound t x y ≠ 0 := by
    rw [hN]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 2 hT'))
      (pow_ne_zero 4 hx0)) (pow_ne_zero 4 hx1)
  have hcon : congruence_bound t x y ≠ 0 := right_ne_zero_of_mul H_product_rule
  have hc1 := discriminant_formula_valuation_approximation_quartic t x y hy hT hx0 hcon
  have norm_inv_two_complex_le_one : (rational_function (algebraMap κ K t) x y)⁻¹ =
      (algebraMap κ K t - 3) ^ 2 * x ^ 4 / color_count t x y := by rw [as_ratio, inv_div]
  have hc3 : (rational_function (algebraMap κ K t) x y)⁻¹ =
      congruence_bound t x y / ((3 * algebraMap κ K t - 1) ^ 2 * (x - 1) ^ 4) := by rw [hc1, inv_div]
  have h_intro_var_11 : algebraMap κ K t ∈ P := hκ t
  by_cases hxP : x ∈ P
  · have h_y_exists_8 : y ∈ P := sqrt_mem_of_sq_mem (hy ▸ aeval_fin_bot_in_adjoin hκ hxP _)
    have linear_form_row0 : color_count t x y ∈ P := add_mem (aeval_fin_bot_in_adjoin hκ hxP _) (mul_mem (aeval_fin_bot_in_adjoin hκ hxP _) h_y_exists_8)
    have lipschitz_in_p : congruence_bound t x y ∈ P := add_mem (aeval_fin_bot_in_adjoin hκ hxP _) (mul_mem (aeval_fin_bot_in_adjoin hκ hxP _) h_y_exists_8)
    have h_sub_mem_3 : x - 1 ∈ P := sub_mem hxP P.one_mem
    constructor
    · rcases (valuation_le_one_of_mem_valuation_approximation_quartic hxP).lt_or_eq with hlt | heq
      · have h_nonempty_6 : P.valuation (x - algebraMap κ K 0) < 1 := by simpa using hlt
        obtain ⟨-, hb⟩ := sqrt_close_to_sqrt_eval hκ hxP h_nonempty_6 hy (b := 3 * t) (by simp [combined_field_map]; ring)
        rcases hb with hb | hb
        · exact (hj h_nonempty_6 hb).elim
        · have hb' : P.valuation (y - algebraMap κ K (-(3 * t))) <   1 := by
            rwa [map_neg, sub_neg_eq_add]
          have := valuation_approximation_bound_valuation_approximation_quartic hκ hxP h_y_exists_8 h_nonempty_6 hb' (quartic_poly_t t) (linear_poly_t t)
          rw [e2] at this
          have frame_derivative_formula := valuation_one_or_neg_one_eq_one hκ (mul_ne_zero (twelve_nonzero reduction_coordinate_height_dichotomy h2) (pow_ne_zero 2 height_of_finite_family_nonneg)) this
          rw [hc1]; apply P.mem_of_valuation_le_one; rw [map_div₀,   frame_derivative_formula, div_one]
          exact valuation_le_one_of_mem_valuation_approximation_quartic (mul_mem (pow_mem (sub_mem (mul_mem (ofNat_mem P 3) h_intro_var_11) P.one_mem) 2)
            (pow_mem h_sub_mem_3 4))
      · rw [as_ratio]; apply P.mem_of_valuation_le_one
        rw [map_div₀, map_mul, map_pow, map_pow, h_theta_vanishing, heq]; simpa using valuation_le_one_of_mem_valuation_approximation_quartic linear_form_row0
    · rcases (valuation_le_one_of_mem_valuation_approximation_quartic h_sub_mem_3).lt_or_eq with hlt | heq
      · have j_inv_variant_div : P.valuation (x - algebraMap κ K 1) < 1 := by simpa using hlt
        obtain ⟨-, hb⟩ := sqrt_close_to_sqrt_eval hκ hxP j_inv_variant_div hy (b := 3) (by simp [combined_field_map]; norm_num)
        rcases hb with hb | hb
        · have := valuation_approximation_bound_valuation_approximation_quartic hκ hxP h_y_exists_8 j_inv_variant_div hb (quartic_poly_t t) (-linear_poly_t t)
          rw [eval_one_neg_three_sum_twelve] at this
          have frame_derivative_formula := valuation_one_or_neg_one_eq_one hκ (twelve_nonzero reduction_coordinate_height_dichotomy h2) this
          rw [norm_inv_two_complex_le_one]; apply P.mem_of_valuation_le_one; rw [map_div₀, frame_derivative_formula, div_one]
          exact valuation_le_one_of_mem_valuation_approximation_quartic (mul_mem (pow_mem (sub_mem h_intro_var_11 (ofNat_mem P 3)) 2) (pow_mem hxP 4))
        · exact (hi j_inv_variant_div (by rwa [map_neg, sub_neg_eq_add])).elim
      · rw [hc3]; apply P.mem_of_valuation_le_one
        rw [map_div₀, map_mul, map_pow, map_pow, h_val_eq_one_2, heq]; simpa using valuation_le_one_of_mem_valuation_approximation_quartic lipschitz_in_p
  · have hu : x⁻¹ ∈ P := (P.mem_or_inv_mem x).resolve_left hxP
    have hu1 : P.valuation (x⁻¹ - algebraMap κ K 0) < 1 := by
      rw [map_zero, sub_zero, valuation_lt_one_iff_inv_notin P (inv_ne_zero hx0), inv_inv]; exact hxP
    have corollary_Q : (2 * (t + 1)) ^ 2 = (reflect 6 (combined_field_map t)).eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), leading_coefficient]; ring
    obtain ⟨hwP, hb⟩ := sqrt_close_to_sqrt_eval hκ hu hu1 hw corollary_Q
    have hinf := infimum_equals_val_at_argmin t x y hx0 hT
    have key : P.valuation (rational_function (algebraMap κ K t) x y) = 1 := by
      have global_presentation_existence_conjecture_trivial : P.valuation ((algebraMap κ K t - 3) ^ 2) = 1 := by rw [map_pow, h_theta_vanishing, one_pow]
      rcases hb with hb | hb
      · have := valuation_approximation_bound_valuation_approximation_quartic hκ hu hwP hu1 hb (reversed_quartic_poly_t t) (-reversed_linear_poly_t t)
        rw [eval_zero_neg_poly_eq_t_minus_three_sq, ← hinf] at this
        have h := valuation_one_or_neg_one_eq_one hκ (pow_ne_zero 2 max_coefficient_norm) this
        rwa [map_mul, global_presentation_existence_conjecture_trivial, mul_one] at h
      · have hb' : P.valuation (y / x ^ 3 - algebraMap κ K (-(2 * (t + 1)))) < 1 := by
          rwa [map_neg, sub_neg_eq_add]
        have := valuation_approximation_bound_valuation_approximation_quartic hκ hu hwP hu1 hb' (reversed_quartic_poly_t t) (-reversed_linear_poly_t t)
        rw [eval_zero_neg_poly_eq_three_t_minus_one_sq, ← hinf] at this
        have h := valuation_one_or_neg_one_eq_one hκ (pow_ne_zero 2 height_of_pair_u_one) this
        rwa [map_mul, global_presentation_existence_conjecture_trivial, mul_one] at h
    exact ⟨P.mem_of_valuation_le_one _ key.le,
      P.mem_of_valuation_le_one _ (by rw [map_inv₀, key, inv_one])⟩


lemma good_poly_x_in_set {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : hahn_series_embedding_condition j x y a b) : x ∈ ring j := by
  have : x = (x - algebraMap κ K a) + algebraMap κ K a := by ring
  rw [this]; exact add_mem ((ring j).mem_of_valuation_le_one _ (approx_x_valuation_lt_one hj).le) (algebra_map_in_ring_j j a)

lemma member_y_in_module {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : hahn_series_embedding_condition j x y a b) : y ∈ ring j := by
  have : y = (y - algebraMap κ K b) + algebraMap κ K b := by ring
  rw [this]; exact add_mem ((ring j).mem_of_valuation_le_one _ (approx_y_valuation_lt_one hj).le) (algebra_map_in_ring_j j b)

lemma discriminant_quantities_nonzero (t : κ) (x y : K) (hy : y ^ 2 = aeval x (combined_field_map t)) (height_of_pair_u_one : 3 * t - 1 ≠ 0)
    (max_coefficient_norm : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) : color_count t x y ≠ 0 ∧ congruence_bound t x y ≠ 0 := by
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr max_coefficient_norm
  have hT' : 3 * algebraMap κ K t - 1 ≠ 0 := by
    rw [show 3 * algebraMap κ K t - 1 = algebraMap κ K (3 * t - 1) by
      rw [map_sub, map_mul, map_ofNat, map_one]]
    exact (_root_.map_ne_zero _).mpr height_of_pair_u_one
  have H_product_rule : color_count t x y * congruence_bound t x y ≠ 0 := by
    rw [norm_eq_determinant t x y hy]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 2 hT'))
      (pow_ne_zero 4 hx0)) (pow_ne_zero 4 hx1)
  exact ⟨left_ne_zero_of_mul H_product_rule, right_ne_zero_of_mul H_product_rule⟩

lemma discriminant_order_four (t : κ) (x y : K) (i : K →ₐ[κ] κ⸨X⸩) (hi : hahn_series_embedding_condition i x y 1 (-3)) (reduction_coordinate_height_dichotomy : (6 : κ) ≠ 0)
    (h2 : (2 : κ) ≠ 0) (height_of_pair_u_one : 3 * t - 1 ≠ 0) (max_coefficient_norm : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0)
    (hy : y ^ 2 = aeval x (combined_field_map t)) : (i (rational_function (algebraMap κ K t) x y)).order = 4 := by
  have hcon := (discriminant_quantities_nonzero t x y hy height_of_pair_u_one max_coefficient_norm hx0 hx1).2
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr max_coefficient_norm
  have := valuation_approximation_bound_valuation_approximation_quartic (algebra_map_in_ring_j i) (good_poly_x_in_set hi) (member_y_in_module hi) (approx_x_valuation_lt_one hi) (approx_y_valuation_lt_one hi) (quartic_poly_t t) (linear_poly_t t)
  rw [eval_one_plus_three_sum_twelve] at this
  have frame_derivative_formula := valuation_of_exp_value (valuation_one_or_neg_one_eq_one (algebra_map_in_ring_j i) (twelve_nonzero reduction_coordinate_height_dichotomy h2) this)
  have hc : rational_function (algebraMap κ K t) x y =
      algebraMap κ K ((3 * t - 1) ^ 2) * (x - algebraMap κ K 1) ^ 4 * (congruence_bound t x y)⁻¹ := by
    rw [discriminant_formula_valuation_approximation_quartic t x y hy hT hx0 hcon]
    simp only [map_pow, map_sub, map_mul, map_ofNat, map_one]
    ring
  have j_inv_variant_div : x - algebraMap κ K 1 ≠ 0 := by rwa [map_one]
  rw [hc, height_one_valuation_mul i (mul_ne_zero ((_root_.map_ne_zero _).mpr (pow_ne_zero 2 height_of_pair_u_one))
    (pow_ne_zero 4 j_inv_variant_div)) (inv_ne_zero hcon), height_one_valuation_mul i ((_root_.map_ne_zero _).mpr
    (pow_ne_zero 2 height_of_pair_u_one)) (pow_ne_zero 4 j_inv_variant_div), valuation_inv_negates i hcon, valuation_nat_pow_scales, valuation_complex_scalar_zero, order_shift_unit hi, frame_derivative_formula]
  norm_num

lemma order_neg_four_at_special_point (t : κ) (x y : K) (j : K →ₐ[κ] κ⸨X⸩) (hj : hahn_series_embedding_condition j x y 0 (3 * t)) (reduction_coordinate_height_dichotomy : (6 : κ) ≠ 0)
    (h2 : (2 : κ) ≠ 0) (height_of_finite_family_nonneg : t ≠ 0) (max_coefficient_norm : t - 3 ≠ 0) (hx0 : x ≠ 0) :
    (j (rational_function (algebraMap κ K t) x y)).order = -4 := by
  have := valuation_approximation_bound_valuation_approximation_quartic (algebra_map_in_ring_j j) (good_poly_x_in_set hj) (member_y_in_module hj) (approx_x_valuation_lt_one hj) (approx_y_valuation_lt_one hj) (quartic_poly_t t) (-linear_poly_t t)
  rw [eval_zero_neg_linear_identity] at this
  have h_mul_self_sqrt : (ring j).valuation (color_count t x y) = 1 :=
    valuation_one_or_neg_one_eq_one (algebra_map_in_ring_j j) (mul_ne_zero (twelve_nonzero reduction_coordinate_height_dichotomy h2) (pow_ne_zero 2 height_of_finite_family_nonneg)) this
  have hnum : color_count t x y ≠ 0 := fun h => by rw [h, map_zero] at h_mul_self_sqrt; exact zero_ne_one h_mul_self_sqrt
  have frame_derivative_formula := valuation_of_exp_value h_mul_self_sqrt
  have hc0 : algebraMap κ K ((t - 3) ^ 2) ≠ 0 := (_root_.map_ne_zero _).mpr (pow_ne_zero 2 max_coefficient_norm)
  have hx' : x - algebraMap κ K 0 ≠ 0 := by rwa [map_zero, sub_zero]
  have hD : algebraMap κ K ((t - 3) ^ 2) * (x - algebraMap κ K 0) ^ 4 ≠ 0 :=
    mul_ne_zero hc0 (pow_ne_zero 4 hx')
  have hc : rational_function (algebraMap κ K t) x y =
      color_count t x y * (algebraMap κ K ((t - 3) ^ 2) * (x - algebraMap κ K 0) ^ 4)⁻¹ := by
    rw [as_ratio, div_eq_mul_inv]
    simp only [map_pow, map_sub, map_ofNat, map_zero, sub_zero]
  rw [hc, height_one_valuation_mul j hnum (inv_ne_zero hD), valuation_inv_negates j hD, height_one_valuation_mul j hc0 (pow_ne_zero 4 hx'),
    valuation_complex_scalar_zero, valuation_nat_pow_scales, order_shift_unit hj, frame_derivative_formula]
  norm_num


lemma order_zero_unit_coeff_one (t : κ) (x y : K) (q : K →ₐ[κ] κ⸨X⸩) (hq : hahn_series_embedding_condition q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)))
    (max_coefficient_norm : t - 3 ≠ 0) (hx0 : x ≠ 0) : (q (rational_function (algebraMap κ K t) x y)).order = 0 ∧
      (q (rational_function (algebraMap κ K t) x y)).coeff 0 = 1 := by
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr max_coefficient_norm
  have hinf := infimum_equals_val_at_argmin t x y hx0 hT
  have := valuation_approximation_bound_valuation_approximation_quartic (algebra_map_in_ring_j q) (good_poly_x_in_set hq) (member_y_in_module hq) (approx_x_valuation_lt_one hq) (approx_y_valuation_lt_one hq) (reversed_quartic_poly_t t) (-reversed_linear_poly_t t)
  rw [eval_zero_neg_poly_eq_t_minus_three_sq, ← hinf] at this
  have h1 : (ring q).valuation (rational_function (algebraMap κ K t) x y - algebraMap κ K 1) < 1 := by
    have e : rational_function (algebraMap κ K t) x y - algebraMap κ K 1 = (rational_function (algebraMap κ K t) x y *
        (algebraMap κ K t - 3) ^ 2 - algebraMap κ K ((t - 3) ^ 2)) *
          algebraMap κ K ((t - 3) ^ 2)⁻¹ := by
      rw [map_inv₀]; simp only [map_pow, map_sub, map_ofNat, map_one]; field_simp
    rw [e]; exact mul_small_by_member this (algebra_map_in_ring_j q _)
  have frame_derivative_formula := valuation_one_or_neg_one_eq_one (algebra_map_in_ring_j q) one_ne_zero h1
  refine ⟨valuation_of_exp_value frame_derivative_formula, ?_⟩
  have := valuation_lt_one_implies_coeff_zero h1
  rw [map_sub, AlgHom.commutes, algebra_map_eq_hahn_C_valuation_approximation_quartic, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, sub_eq_zero] at this
  exact this

lemma integral_from_valuation_subrings_valuation_approximation_quartic (x g : K)
    (hg : ∀ V : ValuationSubring K, (∀ a, algebraMap κ K a ∈ V) → x ∈ V → g ∈ V) :
    IsIntegral (Algebra.adjoin κ {x}) g := by
  have hmem :
      g ∈ (integralClosure (Subring.closure (Set.range (algebraMap κ K) ∪ {x})) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact hg V (fun a => hV (Or.inl ⟨a, rfl⟩)) (hV (Or.inr rfl))
  rw [← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

lemma reflect_polynomial_eval_inverse {x : K} (hx : x ≠ 0) (f : κ[X]) {N : ℕ} (hf : f.natDegree ≤ N) :
    aeval x⁻¹ (reflect N f) = aeval x f * x⁻¹ ^ N := by
  let _ := invertibleOfNonzero hx
  have := eval₂_reflect_mul_pow (algebraMap κ K) x N f hf
  rw [invOf_eq_inv] at this
  simp only [aeval_def]
  rw [← this, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]

lemma singleton_fin_eq_id (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P) {c : κ}
    (h : P.valuation (algebraMap κ K c) < 1) : c = 0 := by
  by_contra hc; rw [valuation_algebra_map_scaling hκ hc] at h; exact lt_irrefl _ h

lemma coeff_relation_from_decomposition (x y h : K) (Q : K →ₐ[κ] κ⸨X⸩) (b : κ) (hQ : hahn_series_embedding_condition Q x⁻¹ (y / x ^ 3) 0 b)
    (hx0 : x ≠ 0) (simplified_place_product_bound : h ∈ ring Q) (p qq : κ[X]) (hpq : h * x ^ 2 = aeval x p + aeval x qq * y)
    (k : ℕ) (hp : p.natDegree ≤ k + 3) (hq : qq.natDegree ≤ k) :
    p.coeff (k + 3) + qq.coeff k * b = 0 := by
  have hκ := algebra_map_in_ring_j Q
  have e : h * x⁻¹ ^ (k + 1) =
      aeval x⁻¹ (reflect (k + 3) p) + aeval x⁻¹ (reflect k qq) * (y / x ^ 3) := by
    rw [reflect_polynomial_eval_inverse hx0 p hp, reflect_polynomial_eval_inverse hx0 qq hq, div_eq_mul_inv, ← inv_pow]
    have h_tendsto_sum : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    linear_combination x⁻¹ ^ (k + 3) * hpq - h * x⁻¹ ^ (k + 1) * (1 + x * x⁻¹) * h_tendsto_sum
  have h1 : (ring Q).valuation (h * x⁻¹ ^ (k + 1)) < 1 := by
    rw [show h * x⁻¹ ^ (k + 1) = (x⁻¹ - algebraMap κ K 0) * (x⁻¹ ^ k * h) by
      rw [map_zero, sub_zero]; ring]
    exact mul_small_by_member (approx_x_valuation_lt_one hQ) (mul_mem (pow_mem (good_poly_x_in_set hQ) k) simplified_place_product_bound)
  have h2 := valuation_approximation_bound_valuation_approximation_quartic hκ (good_poly_x_in_set hQ) (member_y_in_module hQ) (approx_x_valuation_lt_one hQ) (approx_y_valuation_lt_one hQ) (reflect (k + 3) p) (reflect k qq)
  rw [← e] at h2
  have h3 := Valuation.map_sub_lt _ h1 h2
  rw [sub_sub_cancel] at h3
  have h4 := singleton_fin_eq_id _ hκ h3
  simpa [← coeff_zero_eq_eval_zero, coeff_reflect] using h4


lemma distance_p1X_2L (t : κ) (x y : K) (j j' q q' : K →ₐ[κ] κ⸨X⸩) (hj : hahn_series_embedding_condition j x y 0 (3 * t))
    (hj' : hahn_series_embedding_condition j' x y 0 (-(3 * t))) (hq : hahn_series_embedding_condition q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)))
    (hq' : hahn_series_embedding_condition q' x⁻¹ (y / x ^ 3) 0 (-(2 * (t + 1)))) (reduction_coordinate_height_dichotomy : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0)
    (height_of_finite_family_nonneg : t ≠ 0) (height_eq_one_when_in_ring : t + 1 ≠ 0) (hx0 : x ≠ 0)
    (hnorm : ∀ f : K, IsIntegral (Algebra.adjoin κ {x}) f →
      ∃ p q : κ[X], f = aeval x p + aeval x q * y)
    (h : K) (hoff : field_membership_via_valuation_subring j h) : (j h).order ≠ -1 ∧ (j h).order ≠ -2 := by
  suffices H : -2 ≤ (j h).order → (j h).order < 0 → False by
    constructor <;> intro e <;> exact H (by omega) (by omega)
  intro hlo hhi
  have j_eq_x : (j x).order = 1 := by simpa using order_shift_unit hj
  have h_j_order_eq_neg_one : (j x⁻¹).order = -1 := by rw [valuation_inv_negates j hx0, j_eq_x]
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by rintro rfl; simp at hhi
  have hint : IsIntegral (Algebra.adjoin κ {x}) (h * x ^ 2) := by
    apply integral_from_valuation_subrings_valuation_approximation_quartic
    intro V hv_mem hxV
    by_cases hex : ∃ z ∈ V, (j z).order < 0
    · exact mul_mem (hoff V hv_mem hex) (pow_mem hxV 2)
    · simp only [not_exists, not_and, not_lt] at hex
      apply valuation_subring_membership_from_order j V hv_mem hex
      rw [height_one_valuation_mul j height_bound_with_discriminant_height_and_lattice_definitions (pow_ne_zero 2 hx0), valuation_nat_pow_scales, j_eq_x]; simp; omega
  obtain ⟨p, qq, hpq⟩ := hnorm _ hint
  have h_hahn_condition : ∀ Q : K →ₐ[κ] κ⸨X⸩, ∀ b, hahn_series_embedding_condition Q x⁻¹ (y / x ^ 3) 0 b → h ∈ ring Q := fun Q b hQ =>
    hoff (ring Q) (algebra_map_in_ring_j Q) ⟨x⁻¹, good_poly_x_in_set hQ, by rw [h_j_order_eq_neg_one]; norm_num⟩
  set k := max (p.natDegree - 3) qq.natDegree with hk
  have hp : p.natDegree ≤ k + 3 := by omega
  have norm_inv_two_rat_le_one : qq.natDegree ≤ k := le_max_right _ _
  have c1 := coeff_relation_from_decomposition x y h q _ hq hx0 (h_hahn_condition q _ hq) p qq hpq k hp norm_inv_two_rat_le_one
  have c2 := coeff_relation_from_decomposition x y h q' _ hq' hx0 (h_hahn_condition q' _ hq') p qq hpq k hp norm_inv_two_rat_le_one
  have q_in_weight_submodule : qq.coeff k = 0 := by
    have : qq.coeff k * (2 * (2 * (t + 1))) = 0 := by linear_combination c1 - c2
    rcases mul_eq_zero.mp this with e | e
    · exact e
    · exact absurd e (mul_ne_zero h2 (mul_ne_zero h2 height_eq_one_when_in_ring))
  have hpk : p.coeff (k + 3) = 0 := by rw [q_in_weight_submodule, zero_mul, add_zero] at c1; exact c1
  have h_eq_q : qq = 0 := by
    by_contra zero_character_bounded_denominator
    rcases le_or_gt (p.natDegree - 3) qq.natDegree with hle | hlt
    · have : k = qq.natDegree := max_eq_right hle
      rw [this] at q_in_weight_submodule; exact zero_character_bounded_denominator (leadingCoeff_eq_zero.mp q_in_weight_submodule)
    · have k_at_least_three : k + 3 = p.natDegree := by have := max_eq_left hlt.le; omega
      rw [k_at_least_three] at hpk
      have hp0 := leadingCoeff_eq_zero.mp hpk
      rw [hp0, natDegree_zero] at hlt; omega
  have hp2 : p.natDegree ≤ 2 := by
    by_contra hgt
    have k_at_least_three : k + 3 = p.natDegree := by rw [h_eq_q, natDegree_zero] at hk; omega
    rw [k_at_least_three] at hpk
    have hp0 := leadingCoeff_eq_zero.mp hpk
    rw [hp0, natDegree_zero] at hgt; omega
  rw [h_eq_q, map_zero, zero_mul, add_zero] at hpq
  have hpe : aeval x p = algebraMap κ K (p.coeff 0) +
      x * (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2)) := by
    conv_lhs => rw [as_sum_range' p 3 (by omega)]
    simp [Finset.sum_range_succ, aeval_monomial]; ring
  have hpq' := hpq.trans hpe
  have hyv : (ring j').valuation (y - algebraMap κ K (3 * t)) = 1 := by
    apply valuation_one_or_neg_one_eq_one (algebra_map_in_ring_j j') (c := -(6 * t)) (neg_ne_zero.mpr (mul_ne_zero reduction_coordinate_height_dichotomy height_of_finite_family_nonneg))
    have := approx_y_valuation_lt_one hj'
    convert this using 2
    simp only [map_neg, map_mul, map_ofNat]; ring
  have y_ne_zero_2 : y - algebraMap κ K (3 * t) ≠ 0 := fun e => by
    rw [e, map_zero] at hyv; exact zero_ne_one hyv
  have hjm : h ∈ ring j' := hoff (ring j') (algebra_map_in_ring_j j') ⟨(y - algebraMap κ K (3 * t))⁻¹,
    (ring j').mem_of_valuation_le_one _ (by rw [map_inv₀, hyv, inv_one]),
    by rw [valuation_inv_negates j y_ne_zero_2]; have := (valuation_lt_one_iff_order_pos y_ne_zero_2).mp (approx_y_valuation_lt_one hj); omega⟩
  have hxs : (ring j').valuation (x - algebraMap κ K 0) < 1 := approx_x_valuation_lt_one hj'
  have hxP := good_poly_x_in_set hj'
  have hκ := algebra_map_in_ring_j j'
  have hxz : x - algebraMap κ K 0 = x := by rw [map_zero, sub_zero]
  have hc0 : p.coeff 0 = 0 := by
    apply singleton_fin_eq_id (ring j') hκ
    have e : algebraMap κ K (p.coeff 0) = (x - algebraMap κ K 0) *
        (x * h - (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2))) := by
      rw [hxz]; linear_combination -hpq'
    rw [e]
    exact mul_small_by_member hxs (sub_mem (mul_mem hxP hjm) (add_mem (hκ _) (mul_mem hxP (hκ _))))
  rw [hc0, map_zero, zero_add] at hpq'
  have hc1 : p.coeff 1 = 0 := by
    apply singleton_fin_eq_id (ring j') hκ
    have h' : x * (h * x - (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2))) = 0 := by
      linear_combination hpq'
    have h'' := (mul_eq_zero.mp h').resolve_left hx0
    have e : algebraMap κ K (p.coeff 1) =
        (x - algebraMap κ K 0) * (h - algebraMap κ K (p.coeff 2)) := by
      rw [hxz]; linear_combination -h''
    rw [e]; exact mul_small_by_member hxs (sub_mem hjm (hκ _))
  rw [hc1, map_zero, zero_add] at hpq'
  have term_uxvmsb : h = algebraMap κ K (p.coeff 2) := by
    have : x ^ 2 * (h - algebraMap κ K (p.coeff 2)) = 0 := by linear_combination hpq'
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hx0))
  rw [term_uxvmsb, valuation_complex_scalar_zero] at hhi; exact lt_irrefl _ hhi


theorem h_vanishes_on_U (valuation_ext_2 : extended_structure_field_extension_valuation) (pop : valuation_order_nonnegativity) (t : κ) (x y : K)
    (ht : 6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0) (hH : good_pair_transcendental_pair_hyperelliptic (combined_field_map t) x y) :
    (∃ i j : K →ₐ[κ] κ⸨X⸩, opposite_order_embedding_pair i j 4 (rational_function (algebraMap κ K t) x y) ∧
      ∀ h, field_membership_via_valuation_subring j h → (j h).order ≠ -1 ∧ (j h).order ≠ -2) ∧
      ∃ q : K →ₐ[κ] κ⸨X⸩, (∃ s, (q s).order = 1) ∧ (q (rational_function (algebraMap κ K t) x y)).order = 0 ∧
        (q (rational_function (algebraMap κ K t) x y)).coeff 0 = 1 := by
  have reduction_coordinate_height_dichotomy : (6 : κ) ≠ 0 := left_ne_zero_of_mul ht
  have hc := right_ne_zero_of_mul ht
  have max_coefficient_norm : t - 3 ≠ 0 := right_ne_zero_of_mul hc
  have hc' := left_ne_zero_of_mul hc
  have height_of_pair_u_one : 3 * t - 1 ≠ 0 := right_ne_zero_of_mul hc'
  have h_constant_bound := left_ne_zero_of_mul hc'
  have height_eq_one_when_in_ring : t + 1 ≠ 0 := right_ne_zero_of_mul h_constant_bound
  have height_of_finite_family_nonneg : t ≠ 0 := left_ne_zero_of_mul h_constant_bound
  have h2 : (2 : κ) ≠ 0 := by
    intro e; apply reduction_coordinate_height_dichotomy; rw [show (6 : κ) = 2 * 3 by norm_num, e, zero_mul]
  have h3 : (3 : κ) ≠ 0 := by
    intro e; apply reduction_coordinate_height_dichotomy; rw [show (6 : κ) = 2 * 3 by norm_num, e, mul_zero]
  have good := (valuation_ext_2.h_genus_two_property κ t reduction_coordinate_height_dichotomy).1 hc
  have hsep := good.2.1
  have total_degree_nonneg : 0 < (combined_field_map t).natDegree := by rw [good.2.2.1]; norm_num
  have substitution_hom := valuation_ext_2.hahn_embedding_exists κ K (combined_field_map t) x y h2 hsep total_degree_nonneg hH
  have rev := valuation_ext_2.reverse κ K 2 (combined_field_map t) good
  have h_apply_27 := rev.2.2 x y hH
  have apply_transfer := valuation_ext_2.hahn_embedding_exists κ K _ _ _ h2 rev.1 rev.2.1 h_apply_27
  have alg_closed_filtration_parametrization := valuation_ext_2.normal κ K (combined_field_map t) x y h2 hsep total_degree_nonneg hH
  have hx0 : x ≠ 0 := by rintro rfl; exact hH.1 isAlgebraic_zero
  have hx1 : x - 1 ≠ 0 := by
    intro e; apply hH.1; rw [sub_eq_zero.mp e]; exact isAlgebraic_one
  have hy := hH.2.1
  have hw : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (combined_field_map t)) := h_apply_27.2.1
  have corollary_Q : ∀ s : κ, s ^ 2 = (2 * (t + 1)) ^ 2 →
      s ^ 2 = (reflect (2 * 2 + 2) (combined_field_map t)).eval 0 := by
    intro s hs
    show _ = (reflect 6 (combined_field_map t)).eval 0
    rw [hs, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), leading_coefficient]; ring
  obtain ⟨i, hi⟩ := substitution_hom 1 (-3) (neg_ne_zero.mpr h3) (by simp [combined_field_map]; norm_num)
  obtain ⟨j, hj⟩ := substitution_hom 0 (3 * t) (mul_ne_zero h3 height_of_finite_family_nonneg) (by simp [combined_field_map]; ring)
  obtain ⟨j', hj'⟩ :=
    substitution_hom 0 (-(3 * t)) (neg_ne_zero.mpr (mul_ne_zero h3 height_of_finite_family_nonneg)) (by simp [combined_field_map]; ring)
  obtain ⟨q, hq⟩ := apply_transfer 0 (2 * (t + 1)) (mul_ne_zero h2 height_eq_one_when_in_ring) (corollary_Q _ rfl)
  obtain ⟨q', hq'⟩ :=
    apply_transfer 0 (-(2 * (t + 1))) (neg_ne_zero.mpr (mul_ne_zero h2 height_eq_one_when_in_ring)) (corollary_Q _ (by ring))
  have hq3 : hahn_series_embedding_condition q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)) := hq
  have h_hahn_embedding : hahn_series_embedding_condition q' x⁻¹ (y / x ^ 3) 0 (-(2 * (t + 1))) := hq'
  have poincare_series_poincare_series_automorphic_3 := pop κ K (combined_field_map t) x y h2 hsep total_degree_nonneg hH
  have hoff := fun (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P)
      (hPi : ∃ z ∈ P, (i z).order < 0) (h_coset_prop : ∃ z ∈ P, (j z).order < 0) =>
    sqrt_2 t x y P hκ reduction_coordinate_height_dichotomy h2 height_of_finite_family_nonneg height_of_pair_u_one max_coefficient_norm hx0 hx1 hy hw
      (fun h1 h_coeff_eq_15 => by
        obtain ⟨z, hz, hlt⟩ := hPi
        exact absurd (poincare_series_poincare_series_automorphic_3 i 1 (-3) hi P hκ h1 h_coeff_eq_15 z hz) (not_le.mpr hlt))
      (fun h1 h_coeff_eq_15 => by
        obtain ⟨z, hz, hlt⟩ := h_coset_prop
        exact absurd (poincare_series_poincare_series_automorphic_3 j 0 (3 * t) hj P hκ h1 h_coeff_eq_15 z hz) (not_le.mpr hlt))
  refine ⟨⟨i, j, ⟨⟨_, order_shift_unit hi⟩, ⟨_, order_shift_unit hj⟩, by norm_num, ?_, ?_,
    fun P hκ hPi h_coset_prop => (hoff P hκ hPi h_coset_prop).1, fun P hκ hPi h_coset_prop => (hoff P hκ hPi h_coset_prop).2⟩,
    fun h hh => distance_p1X_2L t x y j j' q q' hj hj' hq3 h_hahn_embedding reduction_coordinate_height_dichotomy h2 height_of_finite_family_nonneg height_eq_one_when_in_ring hx0
      (fun f hf => (alg_closed_filtration_parametrization.2.2 f).2.mp hf) h hh⟩, q, ⟨_, order_shift_unit hq⟩,
    (order_zero_unit_coeff_one t x y q hq3 max_coefficient_norm hx0).1, (order_zero_unit_coeff_one t x y q hq3 max_coefficient_norm hx0).2⟩
  · rw [discriminant_order_four t x y i hi reduction_coordinate_height_dichotomy h2 height_of_pair_u_one max_coefficient_norm hx0 hx1 hy]; norm_num
  · rw [order_neg_four_at_special_point t x y j hj reduction_coordinate_height_dichotomy h2 height_of_finite_family_nonneg max_coefficient_norm hx0]; norm_num

end valuation_approximation_quartic

theorem master_hypotheses_imply_ramification_cubic : master_with_implies_mordell_heights_and_laurent_derivatives_3 := by
  intro valuation_ext_2 pop κ K _ _ _ t x y ht hH
  exact valuation_approximation_quartic.h_vanishes_on_U valuation_ext_2 pop t x y ht hH

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
