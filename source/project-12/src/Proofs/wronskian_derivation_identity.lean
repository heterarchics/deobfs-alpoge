import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace main_theorem_holds

def wronskian_like_quotient {F : Type} [Field F] (δ diophantine_approx_class : F → F) (g h : F) : F :=
  (δ g * diophantine_approx_class h - δ h * diophantine_approx_class g) / (g * h) / 2

def teichmuller_rep_eval {F : Type} [Field F] (δ q diophantine_approx_class : F → F) (g h : F) : F :=
  wronskian_like_quotient δ diophantine_approx_class g h ^ 2 + q g / g ^ 2 * (diophantine_approx_class h / h) ^ 2 + q h / h ^ 2 * (diophantine_approx_class g / g) ^ 2 +
    diophantine_approx_class g / g * (diophantine_approx_class h / h)

lemma p_map_decomposition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : submodule_x D δ q g h = teichmuller_rep_eval δ q D g h := rfl

lemma equals_wronskian_quotient_and_derivation_identities_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : delta_symbol_half D δ g h = wronskian_like_quotient δ D g h := rfl

lemma main_sum_residue_identity {F : Type} [Field F] (δ q diophantine_approx_class : F → F) (x0 x1 z : F) (h2 : (2 : F) ≠ 0)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (hz : z ≠ 0) (hs : x0 + x1 + z = 1)
    (hD : diophantine_approx_class z = -(diophantine_approx_class x0 + diophantine_approx_class x1)) (h_sum_le_height : diophantine_approx_class (-1) = 0) (hq : q (x0 + x1 + z + -1) = 0)
    (hδ : δ (x0 + x1 + z + -1) = 0) :
    x0 ^ 2 * teichmuller_rep_eval δ q diophantine_approx_class x0 z + x1 ^ 2 * teichmuller_rep_eval δ q diophantine_approx_class x1 z -
        x0 * x1 * (diophantine_approx_class z / z) * ((diophantine_approx_class x0 / x0 - diophantine_approx_class x1 / x1) + diophantine_approx_class z / z) =
      -((diophantine_approx_class z / z) ^ 2 * (q (x0 + x1) - q x0 - q x1 - x0 * x1 -
          ((δ (x0 + x1) - δ x0 - δ x1) / 2) ^ 2))
      - (diophantine_approx_class z / z) ^ 2 * (q (x0 + x1 + z) - q (x0 + x1) - q z - (x0 + x1) * z -
          ((δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2) ^ 2)
      - (diophantine_approx_class z / z) ^ 2 * (q (x0 + x1 + z + -1) - q (x0 + x1 + z) - q (-1) -
          (x0 + x1 + z) * -1 - ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2) ^ 2)
      - (teichmuller_rep_eval δ q diophantine_approx_class (-1) z - (diophantine_approx_class z / z) ^ 2)
      - 2 * (x0 * wronskian_like_quotient δ diophantine_approx_class x0 z * (x1 * wronskian_like_quotient δ diophantine_approx_class x1 z) + x0 * wronskian_like_quotient δ diophantine_approx_class x0 z * (-1 * wronskian_like_quotient δ diophantine_approx_class (-1) z)
          + x1 * wronskian_like_quotient δ diophantine_approx_class x1 z * (-1 * wronskian_like_quotient δ diophantine_approx_class (-1) z)
          - (diophantine_approx_class z / z) ^ 2 * ((δ (x0 + x1) - δ x0 - δ x1) / 2 *
              ((δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2)
            + (δ (x0 + x1) - δ x0 - δ x1) / 2 *
              ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2)
            + (δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2 *
              ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2))
          + q z / z ^ 2 * diophantine_approx_class x0 * diophantine_approx_class x1 + (diophantine_approx_class z / z) ^ 2 * (x0 * x1 + z * (x0 + x1))
          + diophantine_approx_class z / z * x1 * diophantine_approx_class x0) := by
  rw [hq, hδ]
  simp only [teichmuller_rep_eval, wronskian_like_quotient, hD, h_sum_le_height]
  obtain rfl : x1 = 1 - x0 - z := by linear_combination hs
  field_simp
  ring

lemma derivation_sum_identity_wronskian_quotient_and_derivation_identities {F : Type} [Field F] (δ diophantine_approx_class : F → F) (a b c : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hD : diophantine_approx_class c = -(diophantine_approx_class a + diophantine_approx_class b)) :
    b * wronskian_like_quotient δ diophantine_approx_class b c + a * wronskian_like_quotient δ diophantine_approx_class a c = diophantine_approx_class c / c * ((δ a + δ b + δ c) / 2) := by
  simp only [wronskian_like_quotient]
  rw [hD]
  field_simp
  ring

lemma conv {F : Type} [Field F] (δ diophantine_approx_class : F → F) (U a c : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hc : c ≠ 0) (algebra_map_prod : diophantine_approx_class (-a) = -diophantine_approx_class a) (hdc_2 : diophantine_approx_class (-c) = -diophantine_approx_class c) :
    U * (-a * wronskian_like_quotient δ diophantine_approx_class (-a) (-c)) = -(U * a * wronskian_like_quotient δ diophantine_approx_class a c
      - (δ (-a) + δ a) / 2 * (U * (diophantine_approx_class c / c)) + (δ (-c) + δ c) / 2 / c * (U * a * (diophantine_approx_class a / a))) := by
  simp only [wronskian_like_quotient, algebra_map_prod, hdc_2]
  field_simp
  ring

lemma derivation_unit_negation {F : Type} [Field F] (δ diophantine_approx_class : F → F) (U c : F) (h2 : (2 : F) ≠ 0)
    (hc : c ≠ 0) (h_sum_le_height : diophantine_approx_class (-1) = 0) (hdc_2 : diophantine_approx_class (-c) = -diophantine_approx_class c) :
    U * (-1 * wronskian_like_quotient δ diophantine_approx_class (-1) (-c)) = δ (-1) / 2 * (U * (diophantine_approx_class c / c)) := by
  simp only [wronskian_like_quotient, h_sum_le_height, hdc_2]
  field_simp
  ring


section
variable {F : Type} [Field F] (w : Valuation F Γ)

lemma valuation_quotient_bound_wronskian_quotient_and_derivation_identities {X Y : F} {r : Γ} (hY : Y ≠ 0) (h : w X ≤ w Y * r) : w (X / Y) ≤ r := by
  have hw : w Y ≠ 0 := (Valuation.ne_zero_iff w).mpr hY
  rw [map_div₀]
  calc w X / w Y = w X * (w Y)⁻¹ := div_eq_mul_inv _ _
    _ ≤ w Y * r * (w Y)⁻¹ := mul_le_mul_left h _
    _ = r := by rw [mul_comm (w Y) r, mul_assoc, mul_inv_cancel₀ hw, mul_one]

lemma le_one_pow {A B : F} {R : Γ} (hA : w A ≤ 1) (hB : w B ≤ R) : w (A * B) ≤ R := by
  rw [map_mul]
  calc w A * w B ≤ 1 * R := mul_le_mul' hA hB
    _ = R := one_mul R

lemma swap_limit {P Q C : F} {R : Γ} (hP : w P ≤ R) (hQ : w Q ≤ R) (hC : w C ≤ 1) :
    w (P * Q * C) ≤ R ^ 2 := by
  rw [map_mul, map_mul, sq]
  calc w P * w Q * w C ≤ R * R * 1 := mul_le_mul' (mul_le_mul' hP hQ) hC
    _ = R * R := mul_one _

lemma exists_perm_reducing (U ω A1 A2 coeff_map_ideal_image E2 residual_vector parameter_y_at_least_one h_zero_set_cover e1 e2 ratio_bilinear_derivation_difference restricted_subring_def d0 d1 x0 x1 z : F) (R : Γ)
    (hω : w (U * ω) ≤ R) (hy0 : w (U * residual_vector) ≤ R) (hy1 : w (U * parameter_y_at_least_one) ≤ R) (h_recursion_snd : w (U * h_zero_set_cover) ≤ R)
    (moller_character_formula : w (U * d0) ≤ R) (moller_column_decomposition : w (U * d1) ≤ R) (he1 : w e1 ≤ 1) (e2_intertwining : w e2 ≤ 1)
    (h_ratio_bound_3 : w ratio_bilinear_derivation_difference ≤ 1) (hQ : w restricted_subring_def ≤ 1) (hx0 : w x0 ≤ 1) (hx1 : w x1 ≤ 1) (hz : w z ≤ 1)
    (hA1 : w A1 ≤ w 2) (hA2 : w A2 ≤ w 2) (coeff_map_2 : w coeff_map_ideal_image ≤ w 2) (hE : w E2 ≤ w 2 * w ω ^ 2) :
    w (U ^ 2 * (-(ω ^ 2 * A1) - ω ^ 2 * A2 - ω ^ 2 * coeff_map_ideal_image - E2 -
      2 * (residual_vector * parameter_y_at_least_one + residual_vector * h_zero_set_cover + parameter_y_at_least_one * h_zero_set_cover - ω ^ 2 * (e1 * e2 + e1 * ratio_bilinear_derivation_difference + e2 * ratio_bilinear_derivation_difference) + restricted_subring_def * d0 * d1 +
        ω ^ 2 * (x0 * x1 + z * (x0 + x1)) + ω * x1 * d0))) ≤ w 2 * R ^ 2 := by
  have key : U ^ 2 * (-(ω ^ 2 * A1) - ω ^ 2 * A2 - ω ^ 2 * coeff_map_ideal_image - E2 -
      2 * (residual_vector * parameter_y_at_least_one + residual_vector * h_zero_set_cover + parameter_y_at_least_one * h_zero_set_cover - ω ^ 2 * (e1 * e2 + e1 * ratio_bilinear_derivation_difference + e2 * ratio_bilinear_derivation_difference) + restricted_subring_def * d0 * d1 +
        ω ^ 2 * (x0 * x1 + z * (x0 + x1)) + ω * x1 * d0)) =
      -((U * ω) ^ 2 * A1) - (U * ω) ^ 2 * A2 - (U * ω) ^ 2 * coeff_map_ideal_image - U ^ 2 * E2 -
      2 * ((U * residual_vector) * (U * parameter_y_at_least_one) * 1 + (U * residual_vector) * (U * h_zero_set_cover) * 1 + (U * parameter_y_at_least_one) * (U * h_zero_set_cover) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * ratio_bilinear_derivation_difference + e2 * ratio_bilinear_derivation_difference) + (U * d0) * (U * d1) * restricted_subring_def
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1) := by ring
  rw [key]
  have hA : ∀ A : F, w A ≤ w 2 → w ((U * ω) ^ 2 * A) ≤ w 2 * R ^ 2 := fun A h => by
    rw [map_mul, map_pow]
    calc w (U * ω) ^ 2 * w A ≤ R ^ 2 * w 2 := mul_le_mul' (pow_le_pow_left' hω 2) h
      _ = w 2 * R ^ 2 := mul_comm _ _
  have h_k_exists : w (U ^ 2 * E2) ≤ w 2 * R ^ 2 := by
    rw [map_mul, map_pow]
    calc w U ^ 2 * w E2 ≤ w U ^ 2 * (w 2 * w ω ^ 2) := mul_le_mul_right hE _
      _ = w 2 * w (U * ω) ^ 2 := by rw [map_mul, mul_pow]; ac_rfl
      _ ≤ w 2 * R ^ 2 := mul_le_mul_right (pow_le_pow_left' hω 2) _
  have h1 : w (1 : F) ≤ 1 := by rw [map_one]
  have hee : w (e1 * e2 + e1 * ratio_bilinear_derivation_difference + e2 * ratio_bilinear_derivation_difference) ≤ 1 :=
    w.map_add_le (w.map_add_le (le_one_pow w he1 e2_intertwining) (le_one_pow w he1 h_ratio_bound_3)) (le_one_pow w e2_intertwining h_ratio_bound_3)
  have hxx : w (x0 * x1 + z * (x0 + x1)) ≤ 1 :=
    w.map_add_le (le_one_pow w hx0 hx1) (le_one_pow w hz (w.map_add_le hx0 hx1))
  have hS : w ((U * residual_vector) * (U * parameter_y_at_least_one) * 1 + (U * residual_vector) * (U * h_zero_set_cover) * 1 + (U * parameter_y_at_least_one) * (U * h_zero_set_cover) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * ratio_bilinear_derivation_difference + e2 * ratio_bilinear_derivation_difference) + (U * d0) * (U * d1) * restricted_subring_def
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1) ≤ R ^ 2 :=
    w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_add_le
      (swap_limit w hy0 hy1 h1) (swap_limit w hy0 h_recursion_snd h1)) (swap_limit w hy1 h_recursion_snd h1)) (swap_limit w hω hω hee))
      (swap_limit w moller_character_formula moller_column_decomposition hQ)) (swap_limit w hω hω hxx)) (swap_limit w hω moller_character_formula hx1)
  have h_iter_le : w (2 * ((U * residual_vector) * (U * parameter_y_at_least_one) * 1 + (U * residual_vector) * (U * h_zero_set_cover) * 1 + (U * parameter_y_at_least_one) * (U * h_zero_set_cover) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * ratio_bilinear_derivation_difference + e2 * ratio_bilinear_derivation_difference) + (U * d0) * (U * d1) * restricted_subring_def
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1)) ≤
      w 2 * R ^ 2 := by
    rw [map_mul]; exact mul_le_mul_right hS _
  exact w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le
    (by rw [Valuation.map_neg]; exact hA A1 hA1) (hA A2 hA2)) (hA coeff_map_ideal_image coeff_map_2)) h_k_exists) h_iter_le

end

end main_theorem_holds

theorem main_theorem_holds : prop_many_hyp_implies := by
  intro hL K F _ _ _ _ _ D u hs w δ q exists_lift_with_decomposition hA hF hmax
  have hL2 : ∀ h : F, h ≠ 0 → w (submodule_x D δ q (-1) h - derivative_ratio_valuation_dichotomy_main D h ^ 2) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D h) ^ 2 :=
    fun h hh => (hL K F D u hs w δ q exists_lift_with_decomposition hA hF 1 h 1 one_ne_zero hh one_ne_zero).2.1
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hU : u 3 ≠ 0 := hs.ne 3
  have hle : ∀ i, w (u i) ≤ w (u 3) := fun i => by
    rw [hmax]; exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hs.eq
  have additivity : ∀ g h : F, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := fun g h => by
    have := hA.add g h; rwa [Nat.cast_ofNat] at this
  have h_delta_bilinear_bound : ∀ g h : F, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hA.mul g h; rwa [Nat.cast_ofNat] at this
  have h_delta_nonneg : δ 0 = 0 := by
    have h := h_delta_bilinear_bound 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hδ1 : w (δ 1) ≤ w 2 := by
    have h := h_delta_bilinear_bound 1 1
    simp only [map_one, mul_one, one_mul] at h
    have h' : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [h', Valuation.map_neg] at h
  have h_triple_bound : w (δ (-1)) ≤ w 2 := by
    have h := additivity 1 (-1)
    rw [add_neg_cancel, h_delta_nonneg, Valuation.map_neg, map_one, max_self, mul_one] at h
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]; exact w.map_sub_le (by rw [Valuation.map_neg]; exact h) hδ1
  have zero_character_bounded_denominator : q 0 = 0 := by
    have h := hF.bound 0
    rw [map_zero, zero_pow two_ne_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hμ : ∀ g, w (δ (-g) + δ g) ≤ w 2 * w g := fun g => by
    have h := h_delta_bilinear_bound (-1) g
    rw [neg_one_mul, Valuation.map_neg, map_one, one_mul] at h
    have e : δ (-g) + δ g = (δ (-g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by ring
    rw [e]; refine w.map_add_le h ?_
    rw [map_mul]
    calc w g * w (δ (-1)) ≤ w g * w 2 := mul_le_mul_right h_triple_bound _
      _ = w 2 * w g := mul_comm _ _
  have h_kahler_additive : ∀ g h : F, w g ≤ 1 → w h ≤ 1 → w (δ (g + h) - δ g - δ h) ≤ w 2 := fun g h hg hh =>
    calc _ ≤ w 2 * max (w g) (w h) := additivity g h
      _ ≤ w 2 * 1 := mul_le_mul_right (max_le hg hh) _
      _ = w 2 := mul_one _
  have he : ∀ g h : F, w g ≤ 1 → w h ≤ 1 → w ((δ (g + h) - δ g - δ h) / 2) ≤ 1 :=
    fun g h hg hh => main_theorem_holds.valuation_quotient_bound_wronskian_quotient_and_derivation_identities w h2 (by rw [mul_one]; exact h_kahler_additive g h hg hh)
  have hFa : ∀ g h : F, w g ≤ 1 → w h ≤ 1 →
      w (q (g + h) - q g - q h - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤ w 2 :=
    fun g h hg hh => calc _ ≤ w 2 * max (w g) (w h) ^ 2 := hF.add g h
      _ ≤ w 2 * 1 := mul_le_mul_right (pow_le_one' (max_le hg hh) 2) _
      _ = w 2 := mul_one _
  have h_sum_le_height : D (-1 : F) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have h_clearable_product : ∀ g : F, D (-g) = -D g := fun g => map_neg D g
  have log_height_bound_2 : specific_cross_term D δ q u = submodule_x D δ q (-(u 1 / u 3)) (-(u 2 / u 3)) := by simp only [specific_cross_term, neg_div]
  have s2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have main_theorem_chain_2_main_implication_chains : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  have h_total_degree : specific_cross_term D δ q (u ∘ swap 0 1) = submodule_x D δ q (-(u 0 / u 3)) (-(u 2 / u 3)) := by
    simp only [specific_cross_term, Function.comp_apply, swap_apply_right, s2, main_theorem_chain_2_main_implication_chains, neg_div]
  have h_int_rat_pair : u 0 / u 1 = u 0 / u 3 / (u 1 / u 3) := by field_simp
  rw [log_height_bound_2, h_total_degree, show weight_function_sum_of_ratios D u = derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) + derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) from rfl, h_int_rat_pair]
  have hu0 : u 0 = u 3 * (u 0 / u 3) := by field_simp
  have hu1 : u 1 = u 3 * (u 1 / u 3) := by field_simp
  have hu2 : u 2 = u 3 * (u 2 / u 3) := by field_simp
  have hwa : w (u 0 / u 3) ≤ 1 := main_theorem_holds.valuation_quotient_bound_wronskian_quotient_and_derivation_identities w hU (by rw [mul_one]; exact hle 0)
  have hwb : w (u 1 / u 3) ≤ 1 := main_theorem_holds.valuation_quotient_bound_wronskian_quotient_and_derivation_identities w hU (by rw [mul_one]; exact hle 1)
  have hwc : w (u 2 / u 3) ≤ 1 := main_theorem_holds.valuation_quotient_bound_wronskian_quotient_and_derivation_identities w hU (by rw [mul_one]; exact hle 2)
  have ha : u 0 / u 3 ≠ 0 := div_ne_zero (hs.ne 0) hU
  have hb : u 1 / u 3 ≠ 0 := div_ne_zero (hs.ne 1) hU
  have hc : u 2 / u 3 ≠ 0 := div_ne_zero (hs.ne 2) hU
  generalize u 0 / u 3 = a at hu0 hwa ha ⊢
  generalize u 1 / u 3 = b at hu1 hwb hb ⊢
  generalize u 2 / u 3 = c at hu2 hwc hc ⊢
  have habc : a + b + c = -1 := by
    rw [hu0, hu1, hu2] at hsum
    have h' : u 3 * (a + b + c + 1) = 0 := by linear_combination hsum
    have := (mul_eq_zero.mp h').resolve_left hU
    linear_combination this
  rw [hu0, hu1]
  have h_sum_sieve : D c = -(D a + D b) := by
    have h := congrArg D habc
    rw [map_add, map_add, h_sum_le_height] at h
    linear_combination h
  have hwn : ∀ g : F, w g ≤ 1 → w (-g) ≤ 1 := fun g hg => by rwa [Valuation.map_neg]
  have hw1 : w (-1 : F) ≤ 1 := by rw [Valuation.map_neg, map_one]
  have h_main_apply : w (u 3 * a * main_theorem_holds.wronskian_like_quotient δ D a c) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * derivative_ratio_valuation_dichotomy_main D c)) := by
    calc w (u 3 * a * main_theorem_holds.wronskian_like_quotient δ D a c) = w (u 3 * a) * w (delta_symbol_half D δ a c) := map_mul _ _ _
      _ ≤ w (u 3 * a) * size D w δ a c := mul_le_mul_right (le_max_left _ _) _
      _ ≤ _ := le_max_of_le_left (le_max_right _ _)
  have hRb : w (u 3 * b * main_theorem_holds.wronskian_like_quotient δ D b c) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * derivative_ratio_valuation_dichotomy_main D c)) := by
    calc w (u 3 * b * main_theorem_holds.wronskian_like_quotient δ D b c) = w (u 3 * b) * w (delta_symbol_half D δ b c) := map_mul _ _ _
      _ ≤ w (u 3 * b) * size D w δ b c := mul_le_mul_right (le_max_left _ _) _
      _ ≤ _ := le_max_of_le_left (le_max_left _ _)
  have h_w_bound : w (u 3 * a * (D a / a)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * derivative_ratio_valuation_dichotomy_main D c)) := by
    calc w (u 3 * a * (D a / a)) = w (u 3 * a) * w (derivative_ratio_valuation_dichotomy_main D a) := map_mul _ _ _
      _ ≤ w (u 3 * a) * size D w δ a c :=
        mul_le_mul_right (le_max_of_le_right (le_max_left _ _)) _
      _ ≤ _ := le_max_of_le_left (le_max_right _ _)
  have w_ub_max_prod : w (u 3 * b * (D b / b)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * derivative_ratio_valuation_dichotomy_main D c)) := by
    calc w (u 3 * b * (D b / b)) = w (u 3 * b) * w (derivative_ratio_valuation_dichotomy_main D b) := map_mul _ _ _
      _ ≤ w (u 3 * b) * size D w δ b c :=
        mul_le_mul_right (le_max_of_le_right (le_max_left _ _)) _
      _ ≤ _ := le_max_of_le_left (le_max_left _ _)
  have h_integral_adjoin : w (u 3 * (D c / c)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * derivative_ratio_valuation_dichotomy_main D c)) := le_max_right _ _
  have d_pow_ineq : ∀ g, w g ≤ 1 → w ((δ (-g) + δ g) / 2) ≤ 1 := fun g hg =>
    main_theorem_holds.valuation_quotient_bound_wronskian_quotient_and_derivation_identities w h2 (le_trans (hμ g)
      (by rw [mul_one]; exact mul_le_mul_right hg _ |>.trans (le_of_eq (mul_one _))))
  have mu_factor : ∀ g, g ≠ 0 → w ((δ (-g) + δ g) / 2 / g) ≤ 1 := fun g hg =>
    main_theorem_holds.valuation_quotient_bound_wronskian_quotient_and_derivation_identities w hg (by rw [mul_one]; exact main_theorem_holds.valuation_quotient_bound_wronskian_quotient_and_derivation_identities w h2 (hμ g))
  refine ⟨?_, ?_⟩
  ·
    have product_le_c_m_sq_both_le_m : u 3 * b * delta_symbol_half D δ b c + u 3 * a * delta_symbol_half D δ a c =
        u 3 * derivative_ratio_valuation_dichotomy_main D c * ((δ a + δ b + δ c) / 2) := by
      rw [main_theorem_holds.equals_wronskian_quotient_and_derivation_identities_3, main_theorem_holds.equals_wronskian_quotient_and_derivation_identities_3, mul_assoc, mul_assoc, ← mul_add,
        main_theorem_holds.derivation_sum_identity_wronskian_quotient_and_derivation_identities δ D a b c h2 ha hb hc h_sum_sieve]
      simp only [derivative_ratio_valuation_dichotomy_main]; ring
    have e : δ a + δ b + δ c = -(δ (a + b) - δ a - δ b) - (δ (a + b + c) - δ (a + b) - δ c) +
        δ (-1) := by rw [← habc]; ring
    have hS : w ((δ a + δ b + δ c) / 2) ≤ 1 := by
      refine main_theorem_holds.valuation_quotient_bound_wronskian_quotient_and_derivation_identities w h2 ?_
      rw [mul_one, e]
      refine w.map_add_le (w.map_sub_le ?_ (h_kahler_additive _ _ (w.map_add_le hwa hwb) hwc)) h_triple_bound
      rw [Valuation.map_neg]; exact h_kahler_additive _ _ hwa hwb
    rw [product_le_c_m_sq_both_le_m, map_mul]
    calc w (u 3 * derivative_ratio_valuation_dichotomy_main D c) * w ((δ a + δ b + δ c) / 2) ≤ w (u 3 * derivative_ratio_valuation_dichotomy_main D c) * 1 :=
        mul_le_mul_right hS _
      _ = w (u 3 * derivative_ratio_valuation_dichotomy_main D c) := mul_one _
  ·
    have h_log_growth_eq : derivative_ratio_valuation_dichotomy_main D (a / b) = D a / a - D b / b := by
      simp only [derivative_ratio_valuation_dichotomy_main]; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
    have aeval_valuation_one_preserved : (u 3 * b) ^ 2 * submodule_x D δ q (-b) (-c) + (u 3 * a) ^ 2 * submodule_x D δ q (-a) (-c) -
        u 3 * a * (u 3 * b) * derivative_ratio_valuation_dichotomy_main D c * (derivative_ratio_valuation_dichotomy_main D (a / b) + derivative_ratio_valuation_dichotomy_main D c) =
        u 3 ^ 2 * ((-a) ^ 2 * main_theorem_holds.teichmuller_rep_eval δ q D (-a) (-c) +
          (-b) ^ 2 * main_theorem_holds.teichmuller_rep_eval δ q D (-b) (-c) -
          -a * -b * (D (-c) / -c) * ((D (-a) / -a - D (-b) / -b) + D (-c) / -c)) := by
      rw [main_theorem_holds.p_map_decomposition, main_theorem_holds.p_map_decomposition, h_log_growth_eq]; simp only [derivative_ratio_valuation_dichotomy_main, h_clearable_product, neg_div_neg_eq]; ring
    have hs' : -a + -b + -c = 1 := by linear_combination -habc
    have norm_nonneg_z : -a + -b + -c + -1 = 0 := by linear_combination -habc
    rw [aeval_valuation_one_preserved, main_theorem_holds.main_sum_residue_identity δ q D (-a) (-b) (-c) h2 (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb)
      (neg_ne_zero.mpr hc) hs' (by rw [h_clearable_product, h_clearable_product, h_clearable_product, h_sum_sieve]; ring) h_sum_le_height (by rw [norm_nonneg_z, zero_character_bounded_denominator])
      (by rw [norm_nonneg_z, h_delta_nonneg])]
    have hωc : D (-c) / -c = D c / c := by rw [h_clearable_product, neg_div_neg_eq]
    refine main_theorem_holds.exists_perm_reducing w (u 3) (D (-c) / -c) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by rw [hωc]; exact h_integral_adjoin) ?_ ?_ ?_ ?_ ?_ (he _ _ (hwn a hwa) (hwn b hwb))
      (he _ _ (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc))
      (he _ _ (w.map_add_le (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc)) hw1) ?_
      (hwn a hwa) (hwn b hwb) (hwn c hwc) (hFa _ _ (hwn a hwa) (hwn b hwb))
      (hFa _ _ (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc))
      (hFa _ _ (w.map_add_le (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc)) hw1)
      (hL2 (-c) (neg_ne_zero.mpr hc))
    · rw [main_theorem_holds.conv δ D (u 3) a c h2 ha hc (h_clearable_product a) (h_clearable_product c), Valuation.map_neg]
      exact w.map_add_le (w.map_sub_le h_main_apply (main_theorem_holds.le_one_pow w (d_pow_ineq a hwa) h_integral_adjoin))
        (main_theorem_holds.le_one_pow w (mu_factor c hc) h_w_bound)
    · rw [main_theorem_holds.conv δ D (u 3) b c h2 hb hc (h_clearable_product b) (h_clearable_product c), Valuation.map_neg]
      exact w.map_add_le (w.map_sub_le hRb (main_theorem_holds.le_one_pow w (d_pow_ineq b hwb) h_integral_adjoin))
        (main_theorem_holds.le_one_pow w (mu_factor c hc) w_ub_max_prod)
    · rw [main_theorem_holds.derivation_unit_negation δ D (u 3) c h2 hc h_sum_le_height (h_clearable_product c)]
      exact main_theorem_holds.le_one_pow w (main_theorem_holds.valuation_quotient_bound_wronskian_quotient_and_derivation_identities w h2 (by rw [mul_one]; exact h_triple_bound)) h_integral_adjoin
    · have e : u 3 * D (-a) = -(u 3 * a * (D a / a)) := by rw [h_clearable_product]; field_simp
      rw [e, Valuation.map_neg]; exact h_w_bound
    · have e : u 3 * D (-b) = -(u 3 * b * (D b / b)) := by rw [h_clearable_product]; field_simp
      rw [e, Valuation.map_neg]; exact w_ub_max_prod
    · exact main_theorem_holds.valuation_quotient_bound_wronskian_quotient_and_derivation_identities w (pow_ne_zero 2 (neg_ne_zero.mpr hc))
        (by rw [mul_one, map_pow]; exact hF.bound (-c))

end bounded_height_framework.valuation_dichotomy_main
