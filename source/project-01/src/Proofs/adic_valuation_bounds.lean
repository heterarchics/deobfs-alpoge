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

variable {product_finite_type : Type} [Field product_finite_type] [DecidableEq product_finite_type]
variable {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]

theorem valuation_of_nat_le_one_adic_approximation_ratios (v : Valuation product_finite_type Γ₀) (n : ℕ) : v (n : product_finite_type) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ]; exact v.map_add_le ih (le_of_eq v.map_one)

theorem valuation_quadratic_expression_bound_adic_approximation_ratios (v : Valuation product_finite_type Γ₀) (e w r : product_finite_type) (η : Γ₀) (hη : η < 1) (he : v e ≤ η)
    (hw : v w ≤ η) (hr : v r ≤ 1) : v (C_expression e w r - 2 * (1 + r)) ≤ η := by
  have v_eval_le_eta : v (e * r) ≤ η := by
    rw [v.map_mul]
    calc v e * v r ≤ η * 1 := mul_le_mul' he hr
      _ = η := mul_one η
  have positive_definite_lattice_reduction_holds : v (e * r) < 1 := lt_of_le_of_lt v_eval_le_eta hη
  have h1 : v (1 - e * r) = 1 := v.map_one_sub_of_lt positive_definite_lattice_reduction_holds
  have kernel_nonzero : 1 - e * r ≠ 0 := by
    intro h; rw [h, v.map_zero] at h1; exact zero_ne_one h1
  have eq : C_expression e w r - 2 * (1 + r) =
      (2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r) / (1 - e * r) ^ 2 := by
    unfold C_expression; field_simp; ring
  rw [eq, map_div₀, map_pow, h1, one_pow, div_one]
  have h1r : v (1 + r) ≤ 1 := v.map_add_le (le_of_eq v.map_one) hr
  have h2 : v (2 : product_finite_type) ≤ 1 := by exact_mod_cast valuation_of_nat_le_one_adic_approximation_ratios v 2
  have h3 : v (3 : product_finite_type) ≤ 1 := by exact_mod_cast valuation_of_nat_le_one_adic_approximation_ratios v 3
  have h4 : v (4 : product_finite_type) ≤ 1 := by exact_mod_cast valuation_of_nat_le_one_adic_approximation_ratios v 4
  have hq : v (3 * (e * r) - (e * r) ^ 2) ≤ η := by
    apply v.map_sub_le
    · rw [v.map_mul]
      calc v 3 * v (e * r) ≤ 1 * η := mul_le_mul' h3 v_eval_le_eta
        _ = η := one_mul η
    · rw [map_pow, sq]
      calc v (e * r) * v (e * r) ≤ 1 * η := mul_le_mul' positive_definite_lattice_reduction_holds.le v_eval_le_eta
        _ = η := one_mul η
  apply v.map_add_le
  · rw [v.map_mul, v.map_mul]
    calc v 2 * v (1 + r) * v (3 * (e * r) - (e * r) ^ 2) ≤ 1 * 1 * η :=
          mul_le_mul' (mul_le_mul' h2 h1r) hq
      _ = η := by rw [one_mul, one_mul]
  · rw [v.map_mul, v.map_mul]
    calc v 4 * v w * v r ≤ 1 * η * 1 := mul_le_mul' (mul_le_mul' h4 hw) hr
      _ = η := by rw [one_mul, mul_one]

theorem valuation_point_scalar_multiplication [CharZero product_finite_type] (v : Valuation product_finite_type Γ₀) (l : product_finite_type) (hl : l ≠ 0) (l_ne_one : l ≠ 1)
    (T : (augmented_label l).toAffine.Point) (hT : T ≠ 0) (h_prod_ne_zero : witt_index_inr_inr_inr_inl T ≠ 0) (η : Γ₀) (hη : η < 1)
    (he : v (l * (witt_index_inr_inr_inr_inl T)⁻¹ ^ 2) ≤ η) (hw : v (a_le_t_minus_invR_times_J_t_eq_one l * (witt_index_inr_inr_inr_inl T)⁻¹) ≤ η) (i : ℕ) :
    (v (sq_2 T i - (i : product_finite_type) ^ 2) ≤ η ∧ (i • T ≠ 0 → witt_index_inr_inr_inr_inl (i • T) ≠ 0)) ∧
      (v (sq_2 T (i + 1) - ((i + 1 : ℕ) : product_finite_type) ^ 2) ≤ η ∧
        ((i + 1) • T ≠ 0 → witt_index_inr_inr_inr_inl ((i + 1) • T) ≠ 0)) := by
  have h2 : v (2 : product_finite_type) ≤ 1 := by exact_mod_cast valuation_of_nat_le_one_adic_approximation_ratios v 2
  induction i with
  | zero =>
    refine ⟨⟨?_, fun h => absurd (zero_nsmul T) h⟩, ⟨?_, fun _ => by simpa using h_prod_ne_zero⟩⟩
    · rw [ultrafilter_map_kernel_char]; simp
    · rw [zero_add, C_ratio_one T h_prod_ne_zero]; simp
  | succ k ih =>
    obtain ⟨⟨hk, -⟩, ⟨from_membership, h_membership_3⟩⟩ := ih
    refine ⟨⟨from_membership, h_membership_3⟩, ?_⟩
    have hr1 : v (sq_2 T (k + 1)) ≤ 1 := by
      have : sq_2 T (k + 1) = (sq_2 T (k + 1) - ((k + 1 : ℕ) : product_finite_type) ^ 2) + ((k + 1 : ℕ) : product_finite_type) ^ 2 := by
        ring
      rw [this]
      exact v.map_add_le (from_membership.trans hη.le) (by rw [map_pow]; exact pow_le_one' (valuation_of_nat_le_one_adic_approximation_ratios v _) 2)
    have kernel_nonzero : witt_index_inr_inr_inr_inl ((k + 1) • T) * witt_index_inr_inr_inr_inl T ≠ l := by
      intro h
      by_cases hx : witt_index_inr_inr_inr_inl ((k + 1) • T) = 0
      · rw [hx, zero_mul] at h; exact hl h.symm
      · have h1 : l * (witt_index_inr_inr_inr_inl T)⁻¹ ^ 2 * sq_2 T (k + 1) = 1 := by
          unfold sq_2
          have e : l * (witt_index_inr_inr_inr_inl T)⁻¹ ^ 2 * (witt_index_inr_inr_inr_inl T * (witt_index_inr_inr_inr_inl ((k + 1) • T))⁻¹) =
              l / (witt_index_inr_inr_inr_inl ((k + 1) • T) * witt_index_inr_inr_inr_inl T) := by
            field_simp
            try ring
          rw [e, div_eq_one_iff_eq (mul_ne_zero hx h_prod_ne_zero)]
          exact h.symm
        have hlt : v (l * (witt_index_inr_inr_inr_inl T)⁻¹ ^ 2 * sq_2 T (k + 1)) < 1 := by
          rw [v.map_mul]
          calc _ ≤ η * 1 := mul_le_mul' he hr1
            _ < 1 := by rwa [mul_one]
        rw [h1, v.map_one] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨nz, hrec⟩ := C_main_identity l hl l_ne_one ((k + 1) • T) T hT h_prod_ne_zero h_membership_3 kernel_nonzero
    have e2 : (k + 1 + 1) • T = (k + 1) • T + T := succ_nsmul T (k + 1)
    have h_nsmul_succ : k • T = (k + 1) • T - T := by rw [succ_nsmul, add_sub_cancel_right]
    have h_sc_t_pow_succ : sq_2 T (k + 1 + 1) + sq_2 T k =
        C_expression (l * (witt_index_inr_inr_inr_inl T)⁻¹ ^ 2) (a_le_t_minus_invR_times_J_t_eq_one l * (witt_index_inr_inr_inr_inl T)⁻¹) (sq_2 T (k + 1)) := by
      unfold sq_2; rw [e2, h_nsmul_succ]; exact hrec
    refine ⟨?_, by rw [e2]; exact nz⟩
    have hE := valuation_quadratic_expression_bound_adic_approximation_ratios v _ _ _ η hη he hw hr1
    have key : sq_2 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : product_finite_type) ^ 2 =
        (C_expression (l * (witt_index_inr_inr_inr_inl T)⁻¹ ^ 2) (a_le_t_minus_invR_times_J_t_eq_one l * (witt_index_inr_inr_inr_inl T)⁻¹) (sq_2 T (k + 1)) - 2 * (1 + sq_2 T (k + 1))) +
          (2 * (sq_2 T (k + 1) - ((k + 1 : ℕ) : product_finite_type) ^ 2) - (sq_2 T k - (k : product_finite_type) ^ 2)) := by
      rw [← h_sc_t_pow_succ]; push_cast; ring
    rw [key]
    apply v.map_add_le hE
    apply v.map_sub_le _ hk
    rw [v.map_mul]
    calc v 2 * _ ≤ 1 * η := mul_le_mul' h2 from_membership
      _ = η := one_mul η

end

end elliptic_torsion_conjecture.C.adic_approximation_ratios

namespace elliptic_torsion_conjecture.C

open WeierstrassCurve.Affine

theorem main_result_38 : valuation_bound_torsion_points := by
  intro product_finite_type _ _ _ Γ₀ _ v l hl l_ne_one T n hn norm_eq_self hT
  by_cases h_prod_ne_zero : witt_index_inr_inr_inr_inl T = 0
  · rw [h_prod_ne_zero, v.map_zero, zero_mul]; exact zero_le'
  have hvx : v (witt_index_inr_inr_inr_inl T) ≠ 0 := (Valuation.ne_zero_iff v).mpr h_prod_ne_zero
  have hinv : v (witt_index_inr_inr_inr_inl T)⁻¹ = (v (witt_index_inr_inr_inr_inl T))⁻¹ := map_inv₀ v _
  have hm1 : (1 : Γ₀) ≤ max 1 (v l) := le_max_left _ _
  by_cases hη : max 1 (v l) * v (witt_index_inr_inr_inr_inl T)⁻¹ < 1
  · have hu : v (witt_index_inr_inr_inr_inl T)⁻¹ ≤ max 1 (v l) * v (witt_index_inr_inr_inr_inl T)⁻¹ := le_mul_of_one_le_left' hm1
    have hu1 : v (witt_index_inr_inr_inr_inl T)⁻¹ ≤ 1 := hu.trans hη.le
    have he : v (l * (witt_index_inr_inr_inr_inl T)⁻¹ ^ 2) ≤ max 1 (v l) * v (witt_index_inr_inr_inr_inl T)⁻¹ := by
      rw [v.map_mul, map_pow, sq, ← mul_assoc]
      calc v l * v (witt_index_inr_inr_inr_inl T)⁻¹ * v (witt_index_inr_inr_inr_inl T)⁻¹ ≤ max 1 (v l) * v (witt_index_inr_inr_inr_inl T)⁻¹ * 1 :=
            mul_le_mul' (mul_le_mul' (le_max_right _ _) le_rfl) hu1
        _ = _ := mul_one _
    have hw : v (a_le_t_minus_invR_times_J_t_eq_one l * (witt_index_inr_inr_inr_inl T)⁻¹) ≤ max 1 (v l) * v (witt_index_inr_inr_inr_inl T)⁻¹ := by
      rw [v.map_mul]
      apply mul_le_mul' _ le_rfl
      rw [a_le_t_minus_invR_times_J_t_eq_one, v.map_neg]
      exact v.map_add _ _ |>.trans (by rw [v.map_one])
    obtain ⟨⟨h, -⟩, -⟩ := adic_approximation_ratios.valuation_point_scalar_multiplication v l hl l_ne_one T hT h_prod_ne_zero _ hη he hw n
    rw [adic_approximation_ratios.C_ratio_torsion T n norm_eq_self, zero_sub, v.map_neg, map_pow] at h
    calc v (witt_index_inr_inr_inr_inl T) * v (n : product_finite_type) ^ 2 ≤ v (witt_index_inr_inr_inr_inl T) * (max 1 (v l) * v (witt_index_inr_inr_inr_inl T)⁻¹) := mul_le_mul' le_rfl h
      _ = max 1 (v l) := by rw [hinv, mul_comm (max 1 (v l)), ← mul_assoc, mul_inv_cancel₀ hvx, one_mul]
  · push Not at hη
    have hx : v (witt_index_inr_inr_inr_inl T) ≤ max 1 (v l) := by
      calc v (witt_index_inr_inr_inr_inl T) = v (witt_index_inr_inr_inr_inl T) * 1 := (mul_one _).symm
        _ ≤ v (witt_index_inr_inr_inr_inl T) * (max 1 (v l) * v (witt_index_inr_inr_inr_inl T)⁻¹) := mul_le_mul' le_rfl hη
        _ = max 1 (v l) := by rw [hinv, mul_comm (max 1 (v l)), ← mul_assoc, mul_inv_cancel₀ hvx, one_mul]
    calc v (witt_index_inr_inr_inr_inl T) * v (n : product_finite_type) ^ 2 ≤ max 1 (v l) * 1 :=
          mul_le_mul' hx (pow_le_one' (adic_approximation_ratios.valuation_of_nat_le_one_adic_approximation_ratios v n) 2)
      _ = max 1 (v l) := mul_one _

end elliptic_torsion_conjecture.C
