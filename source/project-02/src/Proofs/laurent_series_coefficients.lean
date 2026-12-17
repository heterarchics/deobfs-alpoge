import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.laurent_series_derivative_product_coefficients

open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

variable {R : Type} [CommRing R] {g : ℕ}

private theorem laurent_series_product_low_order_coeff (y z : R⸨X⸩) (a b : ℤ) (hy : ∀ m < a, y.coeff m = 0)
    (hz : ∀ m < b, z.coeff m = 0) :
    (∀ m < a + b, (y * z).coeff m = 0) ∧ (y * z).coeff (a + b) = y.coeff a * z.coeff b := by
  have hya : ∀ m, y.coeff m ≠ 0 → a ≤ m := fun m hm => by
    by_contra h; exact hm (hy m (lt_of_not_ge h))
  have hzb : ∀ m, z.coeff m ≠ 0 → b ≤ m := fun m hm => by
    by_contra h; exact hm (hz m (lt_of_not_ge h))
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun nat_log_eval hij => ?_
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
    have h1 := hya _ hij.1
    have h2 := hzb _ hij.2.1
    omega
  · rw [HahnSeries.coeff_mul]
    by_cases hab : y.coeff a * z.coeff b = 0
    · rw [hab]
      refine Finset.sum_eq_zero fun nat_log_eval hij => ?_
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
      have h1 := hya _ hij.1
      have h2 := hzb _ hij.2.1
      have e1 : nat_log_eval.1 = a := by omega
      have e2 : nat_log_eval.2 = b := by omega
      rw [e1, e2, hab]
    · rw [Finset.sum_eq_single (a, b)]
      · intro nat_log_eval hij kernel_nonzero
        simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
        have h1 := hya _ hij.1
        have h2 := hzb _ hij.2.1
        exact absurd (Prod.ext (by omega) (by omega)) kernel_nonzero
      · intro hn
        exfalso; apply hn
        simp only [Finset.mem_antidiagonal, HahnSeries.mem_support]
        exact ⟨left_ne_zero_of_mul hab, right_ne_zero_of_mul hab, trivial⟩

private theorem laurent_derivative_coeff_laurent_series_map_coefficients (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]


private theorem f_l_vanishes_below_negative_l {C : step_function_structure_matrix_step_filtration_foundations R g} (hE : C.global_zeta_properties) (l : ℕ) {m : ℤ} (hm : m < -(l : ℤ)) :
    (C.f l).coeff m = 0 := by
  have := hE l (m + l) (by omega)
  simpa [step_function_structure_matrix_step_filtration_foundations.c] using this

private theorem top_mem_D {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (hg : 0 < g) : C.top ∈ C.cardinality_delta_norm_bounds := by
  have kernel_nonzero : C.cardinality_delta_norm_bounds.Nonempty := Finset.card_pos.mp (by rw [hC.card]; exact hg)
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup C.cardinality_delta_norm_bounds kernel_nonzero id
  rw [step_function_structure_matrix_step_filtration_foundations.top, he]
  exact hi

private theorem index_bounded_by_top {C : step_function_structure_matrix_step_filtration_foundations R g} {i : ℕ} (hi : i ∈ C.cardinality_delta_norm_bounds) : i ≤ C.top :=
  Finset.le_sup (f := id) hi

private theorem derivative_product_coefficient_formula {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (hE : C.global_zeta_properties) {h h' : ℕ} (hh : h < 2 * g) :
    (∀ m < (h : ℤ) - h' - C.top, (single (2 * g + 1 : ℤ) 1 * C.f h' *
      LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff m = 0) ∧
    (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff
      ((h : ℤ) - h' - C.top) = -(((C.top + 2 * g - h : ℕ) : ℤ) : R) * (C.f h').coeff (-(h' : ℤ)) := by
  set J := C.top + 2 * g - h with left_kernel_of_one_minus_eps
  have j_eq_inv_mul : (J : ℤ) = C.top + 2 * g - h := by rw [left_kernel_of_one_minus_eps]; push_cast [show h ≤ C.top + 2 * g by omega]; ring
  have not_in_delta_bounds : J ∉ C.cardinality_delta_norm_bounds := fun hmem => by have := index_bounded_by_top hmem; omega
  have hs : ∀ m < (2 * g + 1 : ℤ), (single (2 * g + 1 : ℤ) (1 : R)).coeff m = 0 := fun m hm => by
    simp [ne_of_lt hm]
  have hf : ∀ m < -(h' : ℤ), (C.f h').coeff m = 0 := fun m hm => f_l_vanishes_below_negative_l hE h' hm
  have hd : ∀ m < -(J : ℤ) - 1, (LaurentSeries.derivative R (C.f J)).coeff m = 0 := fun m hm => by
    rw [laurent_derivative_coeff_laurent_series_map_coefficients, f_l_vanishes_below_negative_l hE J (by omega), mul_zero]
  have moller_character_formula : (LaurentSeries.derivative R (C.f J)).coeff (-(J : ℤ) - 1) = -((J : ℤ) : R) := by
    rw [laurent_derivative_coeff_laurent_series_map_coefficients, show -(J : ℤ) - 1 + 1 = -(J : ℤ) by ring, hC.valuation_subring_span_decomposition J not_in_delta_bounds J not_in_delta_bounds]
    simp
  obtain ⟨h1, h_coeff_eq_15⟩ := laurent_series_product_low_order_coeff _ _ _ _ hs hf
  obtain ⟨h2, h2'⟩ := laurent_series_product_low_order_coeff _ _ _ _ h1 hd
  have he : (2 * g + 1 : ℤ) + -(h' : ℤ) + (-(J : ℤ) - 1) = (h : ℤ) - h' - C.top := by omega
  rw [he] at h2 h2'
  refine ⟨h2, ?_⟩
  rw [h2', h_coeff_eq_15, moller_character_formula]
  simp
  ring

private theorem coeff_derivative_single_mul_f {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (hE : C.global_zeta_properties) (hg : 0 < g) {h h' : ℕ}
    (hh : h < 2 * g) (hle : h' ≤ h) :
    C.swap_properties C.top (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))) =
      (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff
        (-(C.top : ℤ)) := by
  rw [step_function_structure_matrix_step_filtration_foundations.swap_properties, sub_eq_self]
  refine (finsum_congr fun l => ?_).trans finsum_zero
  rcases lt_trichotomy l C.top with hl | hl | hl
  · rw [f_l_vanishes_below_negative_l hE l (by omega), mul_zero]
  · rw [hl, hC.zero _ (top_mem_D hC hg)]
    simp
  · rw [(derivative_product_coefficient_formula hC hE hh).1 _ (by omega), zero_mul]

theorem is_unit_laurent_series_derivative_product_coefficients {C : step_function_structure_matrix_step_filtration_foundations R g} (hg : 0 < g) (h_j_bound_5 : IsUnit (small g : R)) (hC : C.good_hypotheses) (hE : C.global_zeta_properties) :
    IsUnit C.derivative_product := by
  rw [step_function_structure_matrix_step_filtration_foundations.derivative_product, Matrix.det_of_isUpperTriangular]
  · rw [IsUnit.prod_univ_iff]
    intro i
    rw [Matrix.of_apply, coeff_derivative_single_mul_f hC hE hg i.1.2 le_rfl]
    have h2 := (derivative_product_coefficient_formula (C := C) (h' := i.1.1) hC hE i.1.2).2
    rw [show (i.1.1 : ℤ) - i.1.1 - C.top = -(C.top : ℤ) by ring] at h2
    rw [h2, hC.valuation_subring_span_decomposition _ i.2 _ i.2]
    simp only [↓reduceIte, mul_one, Int.cast_natCast]
    refine IsUnit.neg (isUnit_of_dvd_unit ?_ h_j_bound_5)
    exact Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) (by
      have := index_bounded_by_top (top_mem_D hC hg); have := hC.range _ (top_mem_D hC hg)
      calc C.top + 2 * g - i.1.1 ≤ 4 * g + 2 := by omega
        _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _))
  · intro i j hij
    change j < i at hij
    rw [Matrix.of_apply, coeff_derivative_single_mul_f hC hE hg i.1.2 (le_of_lt hij)]
    exact (derivative_product_coefficient_formula hC hE i.1.2).1 _ (by have : (j.1.1 : ℤ) < i.1.1 := (by exact_mod_cast hij); omega)

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.laurent_series_derivative_product_coefficients
