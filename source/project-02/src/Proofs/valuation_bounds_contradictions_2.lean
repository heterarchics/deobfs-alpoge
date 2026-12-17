import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace binomial_factor

lemma finite_place_integer_bound_valuation_bounds_and_contradictions {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun x y => w.add_le x y)

lemma finite_place_product_one_valuation_bounds_and_contradictions {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (m n : ℤ)
    (h : w ((m * n : ℤ) : F) = 1) : w (m : F) = 1 ∧ w (n : F) = 1 := by
  have hm := finite_place_integer_bound_valuation_bounds_and_contradictions w m
  have hn := finite_place_integer_bound_valuation_bounds_and_contradictions w n
  have h0 : 0 ≤ w (m : F) := apply_nonneg w _
  have h1 : 0 ≤ w (n : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma valuation_map_compat {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (combined_field_map t).map f = combined_field_map (f t) := by
  simp [combined_field_map, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]

lemma rational_infinite_place_mult_one (v : InfinitePlace ℚ) : v.mult = 1 := by
  rw [Subsingleton.elim v Rat.infinitePlace]
  exact Rat.isReal_infinitePlace.mult_eq_one

lemma valuation_integer_unit {L : Type} [Field L] [Algebra ℚ L] (O : ValuationSubring L) (t : ℕ) (ht : 13 ≤ t)
    (a : ℚ) (ha : a = (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)))
    (frame_derivative_formula : O.valuation (algebraMap ℚ L a) < 1) : O.valuation ((t : ℤ) : L) = 1 := by
  have helper_prop_in_P : ((t : ℚ) ^ 2 - 1) ≠ 0 := by
    have : (13 : ℚ) ≤ t := by exact_mod_cast ht
    nlinarith
  have key : a * (4 * ((t : ℚ) ^ 2 - 1)) = 3 * (t : ℚ) ^ 2 + 6 * t - 1 := by
    rw [ha]; field_simp
  have algebra_map_eq : algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1)) = (t : L) * (3 * t + 6) - 1 := by
    have := congrArg (algebraMap ℚ L) key
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_one] at this
    rw [this]; ring
  have hmem : ∀ n : ℤ, (n : L) ∈ O := fun n => intCast_mem O n
  have h_div_le_self_2 : O.valuation (t : L) ≤ 1 := (O.valuation_le_one_iff _).2 (by exact_mod_cast hmem t)
  rw [Int.cast_natCast]
  by_contra kernel_nonzero
  have t_lt_length : O.valuation (t : L) < 1 := lt_of_le_of_ne h_div_le_self_2 kernel_nonzero
  have hs : O.valuation (3 * (t : L) + 6) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : (3 * (t : L) + 6) = ((3 * (t : ℤ) + 6 : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have hq : O.valuation (4 * ((t : L) ^ 2 - 1)) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : 4 * ((t : L) ^ 2 - 1) = ((4 * ((t : ℤ) ^ 2 - 1) : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have h1 : O.valuation ((t : L) * (3 * t + 6)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) t_lt_length
  have h2 : O.valuation ((t : L) * (3 * t + 6) - 1) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have h3 : O.valuation (algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1))) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) frame_derivative_formula
  rw [algebra_map_eq, h2] at h3
  exact lt_irrefl _ h3

lemma log_product_bound_valuation_bounds_and_contradictions {t : ℝ} (ht : 13 ≤ t) : 0 < (t + 1) * (3 * t - 1) * (t - 3) ∧
    Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log 6 + 3 * Real.log t := by
  have h0 : 0 < (t + 1) * (3 * t - 1) * (t - 3) := by
    apply mul_pos (mul_pos _ _) _ <;> linarith
  refine ⟨h0, ?_⟩
  have e1 : (t + 1) * (3 * t - 1) ≤ 6 * t ^ 2 := by nlinarith
  have e2 : (t + 1) * (3 * t - 1) * (t - 3) ≤ 6 * t ^ 3 := by
    have := mul_le_mul e1 (by linarith : t - 3 ≤ t) (by linarith) (by positivity)
    linarith [show 6 * t ^ 2 * t = 6 * t ^ 3 by ring]
  calc Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log (6 * t ^ 3) := Real.log_le_log h0 e2
    _ = Real.log 6 + 3 * Real.log t := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring

lemma extremal_degree_bound {a ap K C0 B L substitution_hom : ℝ} (hap : ap = max a 0) (h_sub_hom_nonneg : 0 ≤ substitution_hom)
    (hps : substitution_hom ≤ K + 3 * L) (h_det_norm_lower_bound : C0 + ap * K + B < 3 * (1 - ap) * L)
    (ideal_restriction_norm_bound : 3 * L - C0 ≤ a * substitution_hom + B) : False := by
  have h_ap_nonneg : 0 ≤ ap := hap ▸ le_max_right _ _
  have eval_one_neg_three_sum_twelve : a * substitution_hom ≤ ap * (K + 3 * L) :=
    calc a * substitution_hom ≤ ap * substitution_hom := mul_le_mul_of_nonneg_right (hap ▸ le_max_left _ _) h_sub_hom_nonneg
      _ ≤ ap * (K + 3 * L) := mul_le_mul_of_nonneg_left hps h_ap_nonneg
  nlinarith

end binomial_factor

theorem hypotheses_chain_c_conclusion : conjunction_of_hypotheses_chain_c := by
  intro h_t_3 sum_nonneg_3 h_ring h_norm_bound_4 adjoin_le_sup abs_fp_eq_fp a ha b B hF
  obtain ⟨R, r_nonneg, second_component_4⟩ := h_norm_bound_4
  obtain ⟨c, t₀, hc0, top_val_eq⟩ := adjoin_le_sup
  set ap := max a 0 with hap
  have h_ap_lt_one : ap < 1 := max_lt ha one_pos
  have h_ap_nonneg : 0 ≤ ap := le_max_right _ _
  set K : ℝ := Real.log (small 2) + Real.log 6 with hK
  set C0 : ℝ := 5 + Real.log R + Real.log c + Real.log 8 with valuation_compat_4
  have h_log_thirteen_pos : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hden : 0 < 3 * (1 - ap) * Real.log 13 := by
    have : 0 < 1 - ap := by linarith
    positivity
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt ((C0 + ap * K + B) / (3 * (1 - ap) * Real.log 13))
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = j₁ + t₀ + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 13 ^ j := ⟨_, rfl⟩
  have j_plus_one_le_t : j < t := by rw [ht]; exact Nat.lt_pow_self (by norm_num)
  have h_t_ge_13 : 13 ≤ t := by rw [ht]; exact Nat.le_self_pow (by omega) 13
  have height_of_finite_family_nonneg : t₀ ≤ t := by omega
  have w_log_t : Real.log t = j * Real.log 13 := by rw [ht]; push_cast; rw [Real.log_pow]
  have h_det_norm_lower_bound : C0 + ap * K + B < 3 * (1 - ap) * Real.log t := by
    rw [div_lt_iff₀ hden] at hj₁
    rw [w_log_t]
    have : (j₁ : ℝ) ≤ j := by rw [hj]; push_cast; linarith
    nlinarith
  have infimum_related_value : ((t : ℕ) : ℤ) % 12 = 1 := by
    have h := Int.ModEq.pow j (show (13 : ℤ) ≡ 1 [ZMOD 12] by decide)
    rw [one_pow] at h
    rw [ht]; push_cast; exact h
  set a' : ℚ := (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)) with ha'
  obtain ⟨⟨b', h_basis_prop, hb'⟩, habs, height_one_spectrum_bound_2, h_log_height_sum⟩ := abs_fp_eq_fp t a' h_t_ge_13 rfl
  have h_t_ge_13_2 : (13 : ℤ) ≤ t := by exact_mod_cast h_t_ge_13
  set M : ℤ := ((t : ℤ) + 1) * (3 * t - 1) * (t - 3) with hM
  have omega1_relation : 0 < M := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  set N : ℤ := 6 * ((t : ℤ) * M) with hN
  set n : ℤ := (small 2 : ℤ) * M with hn
  have hs0 : 0 < small 2 := Nat.factorial_pos _
  have valuation_bound_submodule_2 : N ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero (by omega) omega1_relation.ne')
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := mul_ne_zero (by exact_mod_cast hs0.ne') omega1_relation.ne'
  have h_cover_13 : cover_condition (1 + 1) (combined_field_map (t : ℤ)) N := by
    intro κ _ h_kappa_3
    rw [binomial_factor.valuation_map_compat]
    simp only [hN, hM, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_one,
      Int.cast_natCast] at h_kappa_3
    obtain ⟨reduction_coordinate_height_dichotomy, hp⟩ := mul_ne_zero_iff.1 h_kappa_3
    simp only [eq_intCast, Int.cast_natCast]
    exact (h_ring κ (t : κ) reduction_coordinate_height_dichotomy).1 (by rw [show (t : κ) * (t + 1) * (3 * t - 1) * (t - 3) =
                                                                         (t : κ) * ((t + 1) * (3 * t -          1) * (t - 3)) by ring]; exact hp)
  obtain ⟨S, hS, hS0, h_s_le_bound⟩ := h_t_3 ℚ n quadratic_form_real_part_nonnegativity
  have hp : ∀ v : InfinitePlace ℚ, (C ((t : ℚ) / c) * (X - 1)).natDegree ≤ 1 ∧
      (C ((t : ℚ) / c) * (X - 1)).eval a' ≠ 0 ∧ ∀ σ : ℚ →+* ℂ, InfinitePlace.mk σ = v →
        4 * top_val ((C ((t : ℚ) / c) * (X - 1)).map σ) ((combined_field_map (t : ℤ)).map (Int.castRingHom ℂ))
          ≤ 1 := by
    intro v
    refine ⟨by compute_degree!, ?_, fun σ _ => ?_⟩
    · simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one]
      refine mul_ne_zero (div_ne_zero (by positivity) (by exact_mod_cast hc0)) fun h => ?_
      rw [h, abs_zero] at height_one_spectrum_bound_2
      norm_num at height_one_spectrum_bound_2
    · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, binomial_factor.valuation_map_compat]
      simp only [map_div₀, map_natCast]
      exact top_val_eq t height_of_finite_family_nonneg
  have nonvanishing_log_representation : ∀ (L : Type) [Field L] [Algebra ℚ L] (D : Derivation ℤ L L)
      (O : ValuationSubring L) (x y : L), y ≠ 0 → y ^ 2 = aeval x (combined_field_map (t : ℤ)) →
        has_bounded_lift O D x y (R * x ^ 1 / y * D x) ∧
          (O.valuation (algebraMap ℚ L a') < 1 → has_bounded_lift O D x y (R / y * D x)) := by
    intro L _ _ D O x y hy hxy
    have h := second_component_4 (t : ℤ) L D O x y infimum_related_value hy hxy
    exact ⟨by simpa only [pow_one] using h.1, fun frame_derivative_formula => h.2 (binomial_factor.valuation_integer_unit O t h_t_ge_13 a' rfl frame_derivative_formula)⟩
  obtain ⟨A, hA, cone_satisfaction, ideal_restriction_norm_bound⟩ := sum_nonneg_3 ℚ 1 R (combined_field_map (t : ℤ)) N a' b'
    (fun _ => C ((t : ℚ) / c) * (X - 1)) valuation_bound_submodule_2 r_nonneg h_cover_13 h_basis_prop hb' hp nonvanishing_log_representation
  have hS' : ∀ w ∉ S, height_bounds_product_formula 2 A w.1 := by
    intro w hw
    obtain ⟨aeval_homogeneous_scaling_span_integrality_transcendence, h_bound_result_3⟩ := binomial_factor.finite_place_product_one_valuation_bounds_and_contradictions w (small 2) M (hS w hw)
    have h_smooth_frac := aeval_homogeneous_scaling_span_integrality_transcendence
    have gauss_valuation_on_polynomials : 78 ∣ small 2 := by
      unfold small; exact Nat.dvd_factorial (by norm_num) (by norm_num)
    obtain ⟨q, hq⟩ : (78 : ℤ) ∣ (small 2 : ℤ) := by exact_mod_cast gauss_valuation_on_polynomials
    rw [hq] at aeval_homogeneous_scaling_span_integrality_transcendence
    have h_product_one_valuation := (binomial_factor.finite_place_product_one_valuation_bounds_and_contradictions w 78 q aeval_homogeneous_scaling_span_integrality_transcendence).1
    have h_product_bound_5 := binomial_factor.finite_place_product_one_valuation_bounds_and_contradictions w 6 13 (by norm_num at h_product_one_valuation ⊢; exact h_product_one_valuation)
    have height_eq_one_when_in_ring : w (((t : ℕ) : ℤ) : ℚ) = 1 := by
      have h13 := h_product_bound_5.2
      rw [ht]; push_cast; rw [map_pow]; norm_num at h13; rw [h13, one_pow]
    have hN1 : w ((N : ℤ) : ℚ) = 1 := by
      show w (((6 * ((t : ℤ) * M)) : ℤ) : ℚ) = 1
      rw [Int.cast_mul, Int.cast_mul, map_mul, map_mul, h_product_bound_5.1, height_eq_one_when_in_ring, h_bound_result_3]; norm_num
    rw [Int.cast_natCast] at h_smooth_frac
    exact cone_satisfaction w hN1 h_smooth_frac
  have h_intro_11 := @hF ℚ ℚ _ _ _ _ (Algebra.id ℚ) (by simp) A S hA hS' 1 one_pos
  have hb := ideal_restriction_norm_bound _ h_intro_11
  simp only [Nat.cast_one, one_mul, Module.finrank_self, Rat.numberField_discr, Int.cast_one,
    abs_one, Real.log_one, mul_zero, add_zero, Fintype.sum_unique, binomial_factor.rational_infinite_place_mult_one,
    Rat.infinitePlace_apply, eval_mul, eval_C, eval_sub, eval_X, eval_one] at hb
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have log_bound_7 : (13 : ℝ) ≤ t := by exact_mod_cast h_t_ge_13
  have h_tr_nonneg : (0 : ℝ) < t := by linarith only [log_bound_7]
  have intertwining_structured_decomposition_partition_3 : log⁺ ((|a'| : ℚ) : ℝ) = 0 := (Real.posLog_eq_zero_iff _).2 (by
    rw [Rat.cast_abs, abs_abs]; exact_mod_cast habs)
  have hlg : Real.log t - (Real.log 8 + Real.log c) ≤
      Real.log ((|(t : ℚ) / c * (a' - 1)| : ℚ) : ℝ) := by
    have z_sub_x_ne_zero : ((1 / 8 : ℚ) : ℝ) ≤ ((|a' - 1| : ℚ) : ℝ) := Rat.cast_le.2 height_one_spectrum_bound_2
    have hx : (t : ℝ) / (8 * c) ≤ ((|(t : ℚ) / c * (a' - 1)| : ℚ) : ℝ) := by
      rw [show (|(t : ℚ) / c * (a' - 1)| : ℚ) = t / c * |a' - 1| by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < t / c)]]
      push_cast at z_sub_x_ne_zero ⊢
      calc (t : ℝ) / (8 * c) = t / c * (1 / 8) := by field_simp
        _ ≤ t / c * |(a' : ℝ) - 1| := by gcongr
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_div h_tr_nonneg.ne' (by positivity), Real.log_mul (by norm_num) hc.ne'] at this
  have h_rs_bound : (0 : ℝ) < small 2 := by exact_mod_cast hs0
  have hnR : ((n : ℤ) : ℝ) = (small 2 : ℝ) * (((t : ℝ) + 1) * (3 * t - 1) * (t - 3)) := by
    show ((((small 2 : ℕ) : ℤ) * (((t : ℤ) + 1) * (3 * t - 1) * (t - 3)) : ℤ) : ℝ) = _
    push_cast; ring
  obtain ⟨h_log_prod_bound, h_log_product_bound_2⟩ := binomial_factor.log_product_bound_valuation_bounds_and_contradictions log_bound_7
  have hps : sum_log_abs_norm_places (S : Set (FinitePlace ℚ)) ≤ K + 3 * Real.log t := by
    have h := h_s_le_bound
    rw [Module.finrank_self, Nat.cast_one, one_mul, hnR, abs_of_pos (mul_pos h_rs_bound h_log_prod_bound),
      Real.log_mul h_rs_bound.ne' h_log_prod_bound.ne'] at h
    rw [hK]; linarith only [h, h_log_product_bound_2]
  rw [intertwining_structured_decomposition_partition_3, sub_zero] at hb
  exact binomial_factor.extremal_degree_bound hap hS0 hps h_det_norm_lower_bound
    (by linarith only [hb, h_log_height_sum, hlg, valuation_compat_4])

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
