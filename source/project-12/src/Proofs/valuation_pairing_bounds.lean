import Proofs.valuation_dichotomy_properties

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex
open Classical bounded_height_framework.valuation_derivation_framework Equiv

namespace main_result_15

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem valuation_quotient_rule_pairing_valuation_bounds {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : derivative_ratio_valuation_dichotomy_main D (a / b) = derivative_ratio_valuation_dichotomy_main D a - derivative_ratio_valuation_dichotomy_main D b := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  try ring

theorem weighted_sum_valuation_zero {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) :
    u 0 * derivative_ratio_valuation_dichotomy_main D (u 0) + u 1 * derivative_ratio_valuation_dichotomy_main D (u 1) + u 2 * derivative_ratio_valuation_dichotomy_main D (u 2) + u 3 * derivative_ratio_valuation_dichotomy_main D (u 3) = 0 := by
  have e : ∀ i, u i * derivative_ratio_valuation_dichotomy_main D (u i) = D (u i) := fun i => by
    unfold derivative_ratio_valuation_dichotomy_main
    field_simp [hu.ne i]
  simp only [e]
  have h := congrArg D hu.eq
  rw [map_sum, Fin.sum_univ_four, map_zero] at h
  exact h

theorem pairing_diagonal_zero (w : Valuation F Γ) {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold pp
  rw [valuation_quotient_rule_pairing_valuation_bounds D (hu.ne i) (hu.ne i), sub_self]
  simp

theorem pp_symmetric_valuation_dichotomy_main (w : Valuation F Γ) {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [valuation_quotient_rule_pairing_valuation_bounds D (hu.ne i) (hu.ne j), valuation_quotient_rule_pairing_valuation_bounds D (hu.ne j) (hu.ne i)]
  have : derivative_ratio_valuation_dichotomy_main D (u j) - derivative_ratio_valuation_dichotomy_main D (u i) = -(derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j)) := by ring
  rw [this]
  simp only [Valuation.map_mul, Valuation.map_pow, Valuation.map_neg]
  rw [mul_comm (w (u i)) (w (u j))]

theorem pairing_bound_implies_f_bound (w : Valuation F Γ) {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (sum_ne_zero : pp D w u 0 3 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u) (h13 : pp D w u 1 3 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u)
    (h_height_bound_7 : pp D w u 0 2 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u) (h12 : pp D w u 1 2 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
  have height_zero_one_bound : pp D w u 0 1 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := le_max_left _ _
  have h23 : pp D w u 2 3 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := le_max_right _ _
  have cubic_diophantine_bound_for_helper_fn : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key : ∀ i j, pp D w u i j ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
    intro i j
    rcases cubic_diophantine_bound_for_helper_fn i with rfl | rfl | rfl | rfl <;> rcases cubic_diophantine_bound_for_helper_fn j with rfl | rfl | rfl | rfl <;>
      first
      | assumption
      | (rw [pairing_diagonal_zero D w hu]; exact zero_le')
      | rwa [pp_symmetric_valuation_dichotomy_main D w hu]
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  exact Finset.sup_le fun c _ => key c.1 c.2

theorem combined_construction {N P Q R S X Y Z : Γ} (hN : N ≠ 0) (hP : P ≤ N) (hQ : Q ≤ N) (hR : R ≤ N)
    (hS : S ≤ N) (h : N * X ≤ max (Q * Y) (R * Z)) :
    P * S * X ^ 7 / N ^ 2 ≤ max (P * Q * Y ^ 7 / N ^ 2) (R * S * Z ^ 7 / N ^ 2) := by
  have field_extension_transfer : (0 : Γ) < N ^ 7 := pow_pos (zero_lt_iff.2 hN) 7
  have log_bound : P * S * X ^ 7 ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) := by
    rw [← mul_le_mul_iff_right₀ field_extension_transfer]
    rcases le_total (R * Z) (Q * Y) with hc | hc
    · rw [max_eq_left hc] at h
      have subharmonic_implication : S * Q ^ 6 ≤ N ^ 7 := by
        calc S * Q ^ 6 ≤ N * N ^ 6 := mul_le_mul' hS (pow_le_pow_left' hQ 6)
          _ = N ^ 7 := (pow_succ' N 6).symm
      have hA : N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := by
        rw [mul_pow]; simp only [mul_assoc, mul_left_comm]
      calc N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := hA
        _ ≤ P * S * (Q * Y) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
        _ = (P * Q * Y ^ 7) * (S * Q ^ 6) := by
          rw [mul_pow, show Q ^ 7 = Q * Q ^ 6 from pow_succ' Q 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        _ ≤ (P * Q * Y ^ 7) * N ^ 7 := mul_le_mul' le_rfl subharmonic_implication
        _ ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' (le_max_left _ _) le_rfl
        _ = N ^ 7 * max (P * Q * Y ^ 7) (R * S * Z ^ 7) := mul_comm _ _
    · rw [max_eq_right hc] at h
      have hPR : P * R ^ 6 ≤ N ^ 7 := by
        calc P * R ^ 6 ≤ N * N ^ 6 := mul_le_mul' hP (pow_le_pow_left' hR 6)
          _ = N ^ 7 := (pow_succ' N 6).symm
      have hA : N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := by
        rw [mul_pow]; simp only [mul_assoc, mul_left_comm]
      calc N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := hA
        _ ≤ P * S * (R * Z) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
        _ = (R * S * Z ^ 7) * (P * R ^ 6) := by
          rw [mul_pow, show R ^ 7 = R * R ^ 6 from pow_succ' R 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        _ ≤ (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' le_rfl hPR
        _ ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' (le_max_right _ _) le_rfl
        _ = N ^ 7 * max (P * Q * Y ^ 7) (R * S * Z ^ 7) := mul_comm _ _
  rcases le_max_iff.1 log_bound with hm | hm
  · exact le_max_of_le_left (div_le_div_of_nonneg_right hm zero_le')
  · exact le_max_of_le_right (div_le_div_of_nonneg_right hm zero_le')

end main_result_15

theorem main_result_15 : valuation_sum_and_ratio_property := by
  intro K F _ _ _ _ _ D u hu w hn
  have hx : ∀ i j, derivative_ratio_valuation_dichotomy_main D (u i / u j) = derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j) :=
    fun i j => main_result_15.valuation_quotient_rule_pairing_valuation_bounds D (hu.ne i) (hu.ne j)
  have e1 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have e2 := main_result_15.weighted_sum_valuation_zero D hu
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : norm_sup w u ≠ 0 := fun h0 =>
    (Valuation.ne_zero_iff w).2 (hu.ne 0) (le_antisymm (h0 ▸ hle 0) zero_le')
  constructor
  · by_contra hlt
    have hs : w (u 0 + u 1) = norm_sup w u :=
      le_antisymm ((Valuation.map_add w _ _).trans (max_le (hle 0) (hle 1))) (not_lt.1 hlt)
    have valuation_product_bound_quadratic_error_valuation_bounds : ∀ {x a b : F}, (u 0 + u 1) * x = a - b → norm_sup w u * w x ≤ max (w a) (w b) := by
      intro x a b h
      rw [← hs, ← Valuation.map_mul, h]
      exact Valuation.map_sub w a b
    have h_val_bound_22 := valuation_product_bound_quadratic_error_valuation_bounds (x := derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) (a := u 1 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))
      (b := u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - derivative_ratio_valuation_dichotomy_main D (u 3) * e1)
    have matrix_offdiag_left := valuation_product_bound_quadratic_error_valuation_bounds (x := derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) (a := u 0 * -derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))
      (b := u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - derivative_ratio_valuation_dichotomy_main D (u 3) * e1)
    have h_linear_comb_bound_3 := valuation_product_bound_quadratic_error_valuation_bounds (x := derivative_ratio_valuation_dichotomy_main D (u 0 / u 2)) (a := u 1 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))
      (b := u 3 * -derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - derivative_ratio_valuation_dichotomy_main D (u 2) * e1)
    have ad_grade_one_times_grade_two_is_zero := valuation_product_bound_quadratic_error_valuation_bounds (x := derivative_ratio_valuation_dichotomy_main D (u 1 / u 2)) (a := u 0 * -derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))
      (b := u 3 * -derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - derivative_ratio_valuation_dichotomy_main D (u 2) * e1)
    simp only [Valuation.map_mul, Valuation.map_neg] at h_val_bound_22 matrix_offdiag_left h_linear_comb_bound_3 ad_grade_one_times_grade_two_is_zero
    have linear_relation : pp D w u 0 3 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
      have := main_result_15.combined_construction hN (hle 0) (hle 1) (hle 2) (hle 3) h_val_bound_22
      unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have h_pp_nonneg : pp D w u 1 3 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
      have := main_result_15.combined_construction hN (hle 1) (hle 0) (hle 2) (hle 3) matrix_offdiag_left
      rw [mul_comm (w (u 1)) (w (u 0))] at this
      unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have h_pp_nonneg_2 : pp D w u 0 2 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
      have := main_result_15.combined_construction hN (hle 0) (hle 1) (hle 3) (hle 2) h_linear_comb_bound_3
      rw [mul_comm (w (u 3)) (w (u 2))] at this
      unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have intersection_preserves_invariants : pp D w u 1 2 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
      have := main_result_15.combined_construction hN (hle 1) (hle 0) (hle 3) (hle 2) ad_grade_one_times_grade_two_is_zero
      rw [mul_comm (w (u 1)) (w (u 0)), mul_comm (w (u 3)) (w (u 2))] at this
      unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    exact absurd (main_result_15.pairing_bound_implies_f_bound D w hu linear_relation h_pp_nonneg h_pp_nonneg_2 intersection_preserves_invariants) (not_le.2 hn)
  · intro cubic_diophantine_bound_for_helper_fn
    by_contra hlt
    rw [not_lt] at hlt
    have mono : ∀ i j k l, w (u i) = w (u k) → w (u j) = w (u l) →
        w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ w (derivative_ratio_valuation_dichotomy_main D (u k / u l)) → pp D w u i j ≤ pp D w u k l := by
      intro i j k l hik hjl h
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      rw [hik, hjl]
      exact div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) zero_le'
    have height_zero_one_bound : pp D w u 0 1 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := le_max_left _ _
    have h23 : pp D w u 2 3 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := le_max_right _ _
    have hw : ∀ i j, w (u i) = w (u j) := fun i j => (cubic_diophantine_bound_for_helper_fn i).trans (cubic_diophantine_bound_for_helper_fn j).symm
    have exp_3T4_C2_le_v : w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≤ w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) := by
      have : derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) = derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) - derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le hlt le_rfl)
    have h_w_max_bound : w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 2)) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) := by
      have : derivative_ratio_valuation_dichotomy_main D (u 0 / u 2) = derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) - derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le_max hlt le_rfl)
    have card_times_2l_le_v : w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2)) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) := by
      have : derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) = derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) - derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le_max exp_3T4_C2_le_v le_rfl)
    have pick : ∀ i j, w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) →
        pp D w u i j ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
      intro i j h
      rcases le_max_iff.1 h with h | h
      · exact (mono i j 0 1 (hw i 0) (hw j 1) h).trans height_zero_one_bound
      · exact (mono i j 2 3 (hw i 2) (hw j 3) h).trans h23
    exact absurd (main_result_15.pairing_bound_implies_f_bound D w hu (pick 0 3 (le_max_of_le_left hlt))
      (pick 1 3 (le_max_of_le_left exp_3T4_C2_le_v)) (pick 0 2 h_w_max_bound) (pick 1 2 card_times_2l_le_v)) (not_le.2 hn)

end bounded_height_framework.valuation_dichotomy_main
