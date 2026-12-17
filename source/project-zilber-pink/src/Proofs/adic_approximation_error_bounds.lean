import Mathlib
import Proofs.weierstrass_curve_points
import Proofs.elliptic_curve_torsion_frame
import Proofs.elliptic_curve_x_coord_formulas
import Proofs.weierstrass_curve_ratios

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace elliptic_torsion_conjecture.C.adic_approximation_ratios

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem norm_sq_of_nat_coe (j : ℕ) : ‖((j : ℂ)) ^ 2‖ = (j : ℝ) ^ 2 := by
  rw [norm_pow, Complex.norm_natCast]

theorem approximation_error_bound_adic_approximation_ratios (e w r : ℂ) (t R : ℝ) (hR : 2 ≤ R) (ht : 0 ≤ t) (hr : ‖r‖ ≤ R)
    (he : ‖e‖ ≤ t ^ 2) (hw : ‖w‖ ≤ 2 * t) (log_bound_12 : 15 * (t * R) ≤ 2) :
    ‖C_expression e w r - 2 * (1 + r)‖ ≤ 15 * R * t := by
  have r_nonneg : 0 ≤ R := by linarith
  have h_tr_nonneg : 0 ≤ t * R := mul_nonneg ht r_nonneg
  have hq : ‖e * r‖ ≤ t ^ 2 * R := by
    rw [norm_mul]; exact mul_le_mul he hr (norm_nonneg _) (by positivity)
  have main_hypothesis_bundle_instance : t ≤ 1 / 15 := by nlinarith
  have norm_inv_two_rat_le_one : t ^ 2 * R ≤ 2 / 225 := by nlinarith
  have hq' : ‖e * r‖ ≤ 2 / 225 := hq.trans norm_inv_two_rat_le_one
  have norm_one_minus_er : (9 / 10 : ℝ) ≤ ‖1 - e * r‖ := by
    have := norm_sub_norm_le (1 : ℂ) (e * r)
    rw [norm_one] at this; linarith
  have kernel_nonzero : 1 - e * r ≠ 0 := by
    intro h; rw [h, norm_zero] at norm_one_minus_er; norm_num at norm_one_minus_er
  have eq : C_expression e w r - 2 * (1 + r) =
      (2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r) / (1 - e * r) ^ 2 := by
    unfold C_expression; field_simp; ring
  have h_eq_q : ‖3 * (e * r) - (e * r) ^ 2‖ ≤ 4 * (t ^ 2 * R) := by
    calc ‖3 * (e * r) - (e * r) ^ 2‖ ≤ ‖3 * (e * r)‖ + ‖(e * r) ^ 2‖ := norm_sub_le _ _
      _ = 3 * ‖e * r‖ + ‖e * r‖ ^ 2 := by rw [norm_mul, norm_pow]; norm_num
      _ ≤ 4 * (t ^ 2 * R) := by nlinarith [norm_nonneg (e * r)]
  have h1r : ‖1 + r‖ ≤ 1 + R := by
    calc ‖1 + r‖ ≤ ‖(1 : ℂ)‖ + ‖r‖ := norm_add_le _ _
      _ ≤ 1 + R := by rw [norm_one]; linarith
  have hN1 : ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2)‖ ≤ 2 * (1 + R) * (4 * (t ^ 2 * R)) := by
    rw [norm_mul, norm_mul]
    have : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    apply mul_le_mul (mul_le_mul_of_nonneg_left h1r (by norm_num)) h_eq_q (norm_nonneg _)
      (by positivity)
  have hN2 : ‖4 * w * r‖ ≤ 4 * (2 * t) * R := by
    rw [norm_mul, norm_mul]
    have : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [this]
    apply mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hr (norm_nonneg _)
      (by positivity)
  have h_j_bound_2 : 2 * (1 + R) * (4 * (t ^ 2 * R)) ≤ 8 / 5 * (t * R) := by
    have h1 : t * (1 + R) ≤ 1 / 5 := by nlinarith
    nlinarith
  have hN : ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r‖ ≤ 48 / 5 * (t * R) := by
    calc _ ≤ ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2)‖ + ‖4 * w * r‖ := norm_add_le _ _
      _ ≤ 48 / 5 * (t * R) := by linarith
  rw [eq, norm_div, norm_pow]
  have hd : (81 / 100 : ℝ) ≤ ‖1 - e * r‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem inductive_step_error_and_nonvanishing (l : ℂ) (hl : l ≠ 0) (l_ne_one : l ≠ 1) (T : (augmented_label l).toAffine.Point) (hT : T ≠ 0)
    (h_prod_ne_zero : witt_index_inr_inr_inr_inl T ≠ 0) (n : ℕ) (η : ℝ) (h_cc_nonzero : 0 ≤ η) (hK : 30 * (n : ℝ) ^ 2 * η ≤ 2)
    (he : ‖l * (witt_index_inr_inr_inr_inl T)⁻¹ ^ 2‖ ≤ η ^ 2) (hw : ‖a_le_t_minus_invR_times_J_t_eq_one l * (witt_index_inr_inr_inr_inl T)⁻¹‖ ≤ 2 * η) (i : ℕ)
    (hi : i + 1 ≤ n) :
    (2 * ‖t_pow_r_eq T i - (i : ℂ) ^ 2‖ ≤ (i : ℝ) * ((i : ℝ) - 1) * (30 * (n : ℝ) ^ 2 * η) ∧
        (i • T ≠ 0 → witt_index_inr_inr_inr_inl (i • T) ≠ 0)) ∧
      (2 * ‖t_pow_r_eq T (i + 1) - ((i + 1 : ℕ) : ℂ) ^ 2‖ ≤
          ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) - 1) * (30 * (n : ℝ) ^ 2 * η) ∧
        ((i + 1) • T ≠ 0 → witt_index_inr_inr_inr_inl ((i + 1) • T) ≠ 0)) ∧
      ‖(t_pow_r_eq T (i + 1) - ((i + 1 : ℕ) : ℂ) ^ 2) - (t_pow_r_eq T i - (i : ℂ) ^ 2)‖ ≤
        (i : ℝ) * (30 * (n : ℝ) ^ 2 * η) := by
  induction i with
  | zero =>
    refine ⟨⟨?_, fun h => absurd (zero_nsmul T) h⟩, ⟨?_, fun _ => by simpa using h_prod_ne_zero⟩, ?_⟩
    · rw [weierstrass_curve_C_ratio_vanishes_at_zero]; simp
    · rw [zero_add, C_ratio_one T h_prod_ne_zero]; simp
    · rw [zero_add, C_ratio_one T h_prod_ne_zero, weierstrass_curve_C_ratio_vanishes_at_zero]; simp
  | succ k ih =>
    obtain ⟨⟨hk, -⟩, ⟨from_membership, h_membership_2⟩, hd⟩ := ih (by omega)
    have hn1 : ((k + 1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    have c1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have c2 : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [c2] at hn1
    rw [c1] at from_membership
    have hK0 : 0 ≤ 30 * (n : ℝ) ^ 2 * η := by positivity
    have hR : (2 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have hrn : ‖t_pow_r_eq T (k + 1)‖ ≤ 2 * (n : ℝ) ^ 2 := by
      have h1 : ‖t_pow_r_eq T (k + 1)‖ ≤
          ‖t_pow_r_eq T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2‖ + ‖((k + 1 : ℕ) : ℂ) ^ 2‖ := by
        calc ‖t_pow_r_eq T (k + 1)‖ = ‖(t_pow_r_eq T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) + ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
              rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      rw [norm_sq_of_nat_coe, c1] at h1
      nlinarith [norm_nonneg (t_pow_r_eq T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)]
    have kernel_nonzero : witt_index_inr_inr_inr_inl ((k + 1) • T) * witt_index_inr_inr_inr_inl T ≠ l := by
      intro h
      by_cases hx : witt_index_inr_inr_inr_inl ((k + 1) • T) = 0
      · rw [hx, zero_mul] at h; exact hl h.symm
      · have h1 : l * (witt_index_inr_inr_inr_inl T)⁻¹ ^ 2 * t_pow_r_eq T (k + 1) = 1 := by
          unfold t_pow_r_eq
          have e : l * (witt_index_inr_inr_inr_inl T)⁻¹ ^ 2 * (witt_index_inr_inr_inr_inl T * (witt_index_inr_inr_inr_inl ((k + 1) • T))⁻¹) =
              l / (witt_index_inr_inr_inr_inl ((k + 1) • T) * witt_index_inr_inr_inr_inl T) := by
            field_simp
            try ring
          rw [e, div_eq_one_iff_eq (mul_ne_zero hx h_prod_ne_zero)]
          exact h.symm
        have hlt : ‖l * (witt_index_inr_inr_inr_inl T)⁻¹ ^ 2 * t_pow_r_eq T (k + 1)‖ < 1 := by
          rw [norm_mul]
          calc _ ≤ η ^ 2 * (2 * (n : ℝ) ^ 2) := mul_le_mul he hrn (norm_nonneg _) (by positivity)
            _ < 1 := by nlinarith
        rw [h1, norm_one] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨nz, hrec⟩ := C_main_identity l hl l_ne_one ((k + 1) • T) T hT h_prod_ne_zero h_membership_2 kernel_nonzero
    have e2 : (k + 1 + 1) • T = (k + 1) • T + T := succ_nsmul T (k + 1)
    have h_nsmul_succ : k • T = (k + 1) • T - T := by rw [succ_nsmul, add_sub_cancel_right]
    have h_sc_t_pow_succ : t_pow_r_eq T (k + 1 + 1) + t_pow_r_eq T k =
        C_expression (l * (witt_index_inr_inr_inr_inl T)⁻¹ ^ 2) (a_le_t_minus_invR_times_J_t_eq_one l * (witt_index_inr_inr_inr_inl T)⁻¹) (t_pow_r_eq T (k + 1)) := by
      unfold t_pow_r_eq; rw [e2, h_nsmul_succ]; exact hrec
    have hE := approximation_error_bound_adic_approximation_ratios (l * (witt_index_inr_inr_inr_inl T)⁻¹ ^ 2) (a_le_t_minus_invR_times_J_t_eq_one l * (witt_index_inr_inr_inr_inl T)⁻¹) (t_pow_r_eq T (k + 1)) η (2 * (n : ℝ) ^ 2)
      hR h_cc_nonzero hrn he hw (by nlinarith)
    have key : (t_pow_r_eq T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) - (t_pow_r_eq T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) =
        ((t_pow_r_eq T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) - (t_pow_r_eq T k - (k : ℂ) ^ 2)) +
          (C_expression (l * (witt_index_inr_inr_inr_inl T)⁻¹ ^ 2) (a_le_t_minus_invR_times_J_t_eq_one l * (witt_index_inr_inr_inr_inl T)⁻¹) (t_pow_r_eq T (k + 1)) - 2 * (1 + t_pow_r_eq T (k + 1))) := by
      rw [← h_sc_t_pow_succ]; push_cast; ring
    have hdiff : ‖(t_pow_r_eq T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) -
        (t_pow_r_eq T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ ≤ ((k : ℝ) + 1) * (30 * (n : ℝ) ^ 2 * η) := by
      rw [key]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ (k : ℝ) * (30 * (n : ℝ) ^ 2 * η) + 15 * (2 * (n : ℝ) ^ 2) * η := add_le_add hd hE
        _ = ((k : ℝ) + 1) * (30 * (n : ℝ) ^ 2 * η) := by ring
    have distance_triangle_ineq : ‖t_pow_r_eq T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2‖ ≤
        ‖(t_pow_r_eq T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) - (t_pow_r_eq T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ +
          ‖t_pow_r_eq T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
      calc _ = ‖((t_pow_r_eq T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) -
            (t_pow_r_eq T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)) + (t_pow_r_eq T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ := by
              rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    refine ⟨⟨?_, h_membership_2⟩, ⟨?_, by rw [e2]; exact nz⟩, ?_⟩
    · rw [c1]; exact from_membership
    · rw [c2]; nlinarith
    · rw [c1]; exact hdiff

end

end elliptic_torsion_conjecture.C.adic_approximation_ratios

namespace elliptic_torsion_conjecture.C

open WeierstrassCurve.Affine

theorem trivial_implication_torsion_valuation_bounds : complex_norm_bound_torsion_points := by
  intro l hl l_ne_one T n hn norm_eq_self_2 hT
  by_cases h_prod_ne_zero : witt_index_inr_inr_inr_inl T = 0
  · rw [h_prod_ne_zero, norm_zero]; positivity
  by_contra hcon
  have phi_vanishes_on_const : 15 * (n : ℝ) ^ 2 * max 1 ‖l‖ < ‖witt_index_inr_inr_inr_inl T‖ := lt_of_not_ge hcon
  have hm1 : (1 : ℝ) ≤ max 1 ‖l‖ := le_max_left _ _
  have hml : ‖l‖ ≤ max 1 ‖l‖ := le_max_right _ _
  have hx0 : 0 < ‖witt_index_inr_inr_inr_inl T‖ := norm_pos_iff.mpr h_prod_ne_zero
  have hu : ‖(witt_index_inr_inr_inr_inl T)⁻¹‖ = ‖witt_index_inr_inr_inr_inl T‖⁻¹ := norm_inv _
  have hu0 : 0 ≤ ‖(witt_index_inr_inr_inr_inl T)⁻¹‖ := norm_nonneg _
  have h_cc_nonzero : 0 ≤ max 1 ‖l‖ * ‖(witt_index_inr_inr_inr_inl T)⁻¹‖ := by positivity
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : 30 * (n : ℝ) ^ 2 * (max 1 ‖l‖ * ‖(witt_index_inr_inr_inr_inl T)⁻¹‖) ≤ 2 := by
    have e : 30 * (n : ℝ) ^ 2 * (max 1 ‖l‖ * ‖(witt_index_inr_inr_inr_inl T)⁻¹‖) = (30 * (n : ℝ) ^ 2 * max 1 ‖l‖) / ‖witt_index_inr_inr_inr_inl T‖ := by
      rw [hu]; field_simp
    rw [e, div_le_iff₀ hx0]
    nlinarith
  have he : ‖l * (witt_index_inr_inr_inr_inl T)⁻¹ ^ 2‖ ≤ (max 1 ‖l‖ * ‖(witt_index_inr_inr_inr_inl T)⁻¹‖) ^ 2 := by
    rw [norm_mul, norm_pow, mul_pow]
    have h1 : ‖l‖ ≤ max 1 ‖l‖ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hw : ‖a_le_t_minus_invR_times_J_t_eq_one l * (witt_index_inr_inr_inr_inl T)⁻¹‖ ≤ 2 * (max 1 ‖l‖ * ‖(witt_index_inr_inr_inr_inl T)⁻¹‖) := by
    rw [norm_mul, a_le_t_minus_invR_times_J_t_eq_one, norm_neg]
    have h1 : ‖1 + l‖ ≤ 2 * max 1 ‖l‖ := by
      calc ‖1 + l‖ ≤ ‖(1 : ℂ)‖ + ‖l‖ := norm_add_le _ _
        _ ≤ 2 * max 1 ‖l‖ := by rw [norm_one]; linarith
    calc ‖1 + l‖ * ‖(witt_index_inr_inr_inr_inl T)⁻¹‖ ≤ 2 * max 1 ‖l‖ * ‖(witt_index_inr_inr_inr_inl T)⁻¹‖ := mul_le_mul_of_nonneg_right h1 hu0
      _ = _ := by ring
  obtain ⟨-, ⟨h, -⟩, -⟩ := adic_approximation_ratios.inductive_step_error_and_nonvanishing l hl l_ne_one T hT h_prod_ne_zero n _ h_cc_nonzero hK he hw (n - 1) (by omega)
  rw [Nat.sub_add_cancel hn, adic_approximation_ratios.C_ratio_torsion T n norm_eq_self_2, zero_sub, norm_neg,
    adic_approximation_ratios.norm_sq_of_nat_coe] at h
  have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left hK hnn
  nlinarith

end elliptic_torsion_conjecture.C
