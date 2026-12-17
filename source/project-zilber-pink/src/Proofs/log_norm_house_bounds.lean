import Proofs.height_factorization_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3.filtration_height_bounds
open entropy_decomposition_determinant NumberField height_bound_monomial_system

namespace number_field_house_bounds

variable {F : Type} [Field F] [NumberField F]

theorem house_bound_at_least_two : 2 ≤ number_field_height_bound_filtration_height_bounds F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F :=
    div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp hr
  unfold number_field_height_bound_filtration_height_bounds
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem norm_nonneg_number_field_main_result (x : 𝓞 F) : 0 ≤ local_height_weight x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem norm_nonzero_for_nonzero {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')

theorem log_abs_int_norm_eq {x : 𝓞 F} (hx : x ≠ 0) :
    one_le_pow_2 (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold one_le_pow_2
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (norm_nonzero_for_nonzero hx)

theorem log_norm_multiplicative {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    local_height_weight (a * b) = local_height_weight a + local_height_weight b := by
  unfold local_height_weight
  rw [log_abs_int_norm_eq (mul_ne_zero ha hb), log_abs_int_norm_eq ha, log_abs_int_norm_eq hb, ← add_div, map_mul, Int.cast_mul,
    abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast norm_nonzero_for_nonzero ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast norm_nonzero_for_nonzero hb)

theorem norm_bounded_by_house_pow_dim (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem norm_le_sup_norm (x : 𝓞 F) : local_height_weight x ≤ log_house x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold local_height_weight one_le_pow_2 log_house
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((norm_bounded_by_house_pow_dim x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem infinitePlace_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem house_bounded_by_places {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem mahler_measure_log_bound {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : log_house x ≤ Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem log_mul_exp {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]

end number_field_house_bounds

open number_field_house_bounds in
theorem factorization_height_control_from_hypotheses (h₁ : exists_nonzero_product_with_log_bound) (h₂ : house_and_log_bound_from_predicate_filtration_height_bounds_2) : factorization_with_height_control := by
  intro F _ _ u hu
  obtain ⟨v, boolean_component_weight, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v boolean_component_weight
  have hμ : 2 ≤ number_field_height_bound_filtration_height_bounds F := house_bound_at_least_two
  have hcu : 1 ≤ Real.exp (local_height_weight u) := Real.one_le_exp (norm_nonneg_number_field_main_result u)
  have h_s_c_ne_zero : 1 ≤ Real.exp (local_height_weight v) := Real.one_le_exp (norm_nonneg_number_field_main_result v)
  obtain ⟨b_in_k0, obtain_witness_2, h_uv_bound, h_fourth_component_6⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, h_last_14, -, hypothesis_component⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < number_field_height_bound_filtration_height_bounds F := by linarith
  have h_projection : local_height_weight v ≤ Real.log (3 * number_field_height_bound_filtration_height_bounds F) := by
    have := h_fourth_component_6
    rw [log_norm_multiplicative hu boolean_component_weight, log_mul_exp (by positivity)] at this
    linarith
  have h_exp_le_height : Real.exp (local_height_weight v) ≤ 3 * number_field_height_bound_filtration_height_bounds F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * number_field_height_bound_filtration_height_bounds F)]
    exact Real.exp_le_exp.mpr h_projection
  have h_height_bound_38 : 3 * number_field_height_bound_filtration_height_bounds F * Real.exp (local_height_weight v) ≤ 9 * number_field_height_bound_filtration_height_bounds F ^ 2 := by nlinarith
  have nonvanishing_log_representation : Real.log (3 * number_field_height_bound_filtration_height_bounds F) ≤ Real.log (9 * number_field_height_bound_filtration_height_bounds F) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero boolean_component_weight hV, b_in_k0, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [log_mul_exp hμ0] at h_uv_bound
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ number_field_height_bound_filtration_height_bounds F)
    linarith
  ·
    have h := mahler_measure_log_bound (by nlinarith) obtain_witness_2
    rw [log_mul_exp (by positivity)] at h
    linarith [norm_le_sup_norm u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have place_val_bound : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * number_field_height_bound_filtration_height_bounds F * m := by
      intro w
      have h_u_first := (hU w).1
      have h_sup_w_pos_2 := (hM w).2
      have hwu : w (u : F) ≤ m := (infinitePlace_le_house w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at h_u_first h_sup_w_pos_2
      rw [map_mul] at h_u_first h_sup_w_pos_2
      have h1 : number_field_height_bound_filtration_height_bounds F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : number_field_height_bound_filtration_height_bounds F * w (V : F) ≤ number_field_height_bound_filtration_height_bounds F * (9 * number_field_height_bound_filtration_height_bounds F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := mahler_measure_log_bound (by nlinarith) (house_bounded_by_places place_val_bound)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact mahler_measure_log_bound (by nlinarith) (h_last_14.trans h_height_bound_38)
  · exact hypothesis_component.trans (Real.log_le_log (by positivity) h_height_bound_38)

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3.filtration_height_bounds
