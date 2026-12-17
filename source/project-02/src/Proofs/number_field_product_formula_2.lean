import Proofs.valuation_order_transfer

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace number_field_main_theorem

theorem subalgebra_image_eq_self {F : Type} [Field F] (A : Subalgebra F F⸨X⸩) : cast_succ_2 A F = A := by
  have h : (fun y : F⸨X⸩ => y.map (algebraMap F F)) = id := by
    funext y
    ext n
    rfl
  simp only [cast_succ_2, h, Set.image_id]
  exact Algebra.adjoin_eq A

theorem product_formula_number_field_number_field_product_formula {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v x) +
      ∑ᶠ v : FinitePlace F, Real.log (v x) = 0 := by
  have h := NumberField.prod_abs_eq_one hx
  have h1 := left_ne_zero_of_mul_eq_one h
  have h2 := right_ne_zero_of_mul_eq_one h
  have hl := congrArg Real.log h
  rw [Real.log_mul h1 h2, Real.log_one,
    Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'),
    Real.log_finprod (fun w => FinitePlace.pos_iff.mpr hx)] at hl
  simpa only [Real.log_pow] using hl

theorem finite_places_nonunit_finite_number_field_product_formula {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    {v : FinitePlace F | v x ≠ 1}.Finite :=
  FinitePlace.hasFiniteMulSupport hx

theorem log_finite_place_support_finite {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    (Function.support fun v : FinitePlace F => Real.log (v x)).Finite := by
  refine (finite_places_nonunit_finite_number_field_product_formula hx).subset fun v frame_derivative_formula => ?_
  intro h1
  have h2 := Function.mem_support.mp frame_derivative_formula
  simp only [h1, Real.log_one] at h2
  exact h2 rfl

theorem log_plus_support_finite {F : Type} [Field F] [NumberField F] (c : F) :
    (Function.support fun v : FinitePlace F => log⁺ (v c)).Finite := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine (finite_places_nonunit_finite_number_field_product_formula hc).subset fun v frame_derivative_formula => ?_
  intro h1
  have h2 := Function.mem_support.mp frame_derivative_formula
  simp only [h1, Real.posLog_one] at h2
  exact h2 rfl

end number_field_main_theorem

theorem number_field_main_theorem : alias_log_height_inequality := by
  intro _ F _ _ A η θ θ' b c R h hb hR hη hθ h_theta_2 h0 k_nonneg hint hle
  classical
  rw [number_field_main_theorem.subalgebra_image_eq_self] at hle
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have hRb : (R : F) / b ≠ 0 := div_ne_zero hR' hb
  let v_map : FinitePlace F → F⸨X⸩ := fun v => if 1 ≤ v c then θ' else θ
  have hcoeff : ∀ v, (v_map v).coeff 0 = if 1 ≤ v c then (R : F) * c / b else (R : F) / b := by
    intro v
    by_cases frame_derivative_formula : 1 ≤ v c
    · simp only [v_map, ite_eq_left frame_derivative_formula, k_nonneg]
    · simp only [v_map, ite_eq_right frame_derivative_formula, h0]
  have implies_local_solvability_and_orthogonality : ∀ v : FinitePlace F, 1 ≤ v c → c ≠ 0 := by
    intro v frame_derivative_formula hc
    rw [hc, map_zero] at frame_derivative_formula
    linarith
  have existence_special_eigenvector : ∀ v : FinitePlace F, Real.log (v ((v_map v).coeff 0)) =
      Real.log (v ((R : F) / b)) + log⁺ (v c) := by
    intro v
    rw [hcoeff v]
    by_cases frame_derivative_formula : 1 ≤ v c
    · have hc := implies_local_solvability_and_orthogonality v frame_derivative_formula
      rw [ite_eq_left frame_derivative_formula, mul_div_right_comm, map_mul,
        Real.log_mul (FinitePlace.pos_iff.mpr hRb).ne' (FinitePlace.pos_iff.mpr hc).ne',
        Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact frame_derivative_formula)]
    · rw [ite_eq_right frame_derivative_formula, (Real.posLog_eq_zero_iff _).mpr
        (by rw [abs_of_nonneg (by positivity)]; exact (not_le.mp frame_derivative_formula).le), add_zero]
  have key := hle η v_map hη ?_ ?_
  rotate_left
  · intro v
    by_cases frame_derivative_formula : 1 ≤ v c
    · refine ⟨by simpa only [v_map, ite_eq_left frame_derivative_formula] using h_theta_2, ?_,
        by simpa only [v_map, ite_eq_left frame_derivative_formula] using (hint v).2⟩
      rw [hcoeff v, ite_eq_left frame_derivative_formula]
      exact div_ne_zero (mul_ne_zero hR' (implies_local_solvability_and_orthogonality v frame_derivative_formula)) hb
    · refine ⟨by simpa only [v_map, ite_eq_right frame_derivative_formula] using hθ, ?_,
        by simpa only [v_map, ite_eq_right frame_derivative_formula] using (hint v).1 (not_le.mp frame_derivative_formula)⟩
      rw [hcoeff v, ite_eq_right frame_derivative_formula]
      exact hRb
  · rcases eq_or_ne c 0 with hc | hc
    · refine (number_field_main_theorem.finite_places_nonunit_finite_number_field_product_formula hRb).subset fun v frame_derivative_formula => ?_
      have hv' : ¬ 1 ≤ v c := by rw [hc, map_zero]; norm_num
      intro h1
      apply frame_derivative_formula
      rw [hcoeff v, ite_eq_right hv']
      exact h1
    · refine ((number_field_main_theorem.finite_places_nonunit_finite_number_field_product_formula hRb).union (number_field_main_theorem.finite_places_nonunit_finite_number_field_product_formula hc)).subset
        fun v frame_derivative_formula => ?_
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
      apply frame_derivative_formula
      rw [hcoeff v, ite_eq_left hn.2.ge, mul_div_right_comm, map_mul, hn.1, hn.2, one_mul]
  have hfin : ∑ᶠ v : FinitePlace F, Real.log (v ((v_map v).coeff 0)) =
      ∑ᶠ v : FinitePlace F, Real.log (v ((R : F) / b)) + ∑ᶠ v : FinitePlace F, log⁺ (v c) := by
    rw [finsum_congr existence_special_eigenvector, finsum_add_distrib (number_field_main_theorem.log_finite_place_support_finite hRb)
      (number_field_main_theorem.log_plus_support_finite c)]
  have hinf : ∑ v : InfinitePlace F,
      (v.mult : ℝ) * (Real.log (v ((η v).coeff 0 * b)) - log⁺ (v c)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((η v).coeff 0)) +
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v b) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v c) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr (hη v).2.1).ne'
      (InfinitePlace.pos_iff.mpr hb).ne']
    ring
  have h_sum_valuation_log : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((R : F) / b)) =
      finrank ℚ F * Real.log R - ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v b) := by
    have frame_derivative_formula : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((R : F) / b)) =
        (v.mult : ℝ) * Real.log R - (v.mult : ℝ) * Real.log (v b) := by
      intro v
      rw [map_div₀, InfinitePlace.map_natCast,
        Real.log_div (Nat.cast_ne_zero.mpr hR) (InfinitePlace.pos_iff.mpr hb).ne']
      ring
    rw [Finset.sum_congr rfl fun v _ => frame_derivative_formula v, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have approximation_growth := number_field_main_theorem.product_formula_number_field_number_field_product_formula hRb
  rw [NumberField.logHeight₁_eq c, hinf]
  linarith [key, hfin, h_sum_valuation_log, approximation_growth]

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
