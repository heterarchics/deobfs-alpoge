import Proofs.height_bound_nonnegativity
import Proofs.bounded_approximation_positive
import Proofs.height_log_norm_identity

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem house_degree_at_least_two : 2 ≤ approximation_constant F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp (house_degree_nonneg F)
  have modular_difference_expression_derivative : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  unfold approximation_constant
  nlinarith

theorem exp_two_lower_bound : (6 : ℝ) ≤ Real.exp 2 := by
  have h1 := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith

theorem discriminant_exp_inequality : 3 * approximation_constant F ≤ Real.exp (2 * height_bound_constant_def F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_nonneg hd
  have hr := house_degree_nonneg F
  have hx : Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ Real.exp (2 * normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.exp_le_exp.2 (by linarith)
  have modular_difference_expression_derivative : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * Real.log (finrank ℚ F)) := by
    rw [show (2 : ℝ) * Real.log (finrank ℚ F) = ((2 : ℕ) : ℝ) * Real.log (finrank ℚ F) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by linarith)]
  calc 3 * approximation_constant F = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
        unfold approximation_constant; ring
    _ ≤ Real.exp 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
        gcongr
        exact exp_two_lower_bound
    _ = Real.exp (2 + 2 * Real.log (finrank ℚ F) + 2 * normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
        rw [Real.exp_add, Real.exp_add, modular_difference_expression_derivative]
    _ ≤ Real.exp (2 * height_bound_constant_def F) := Real.exp_le_exp.2 (by unfold height_bound_constant_def; nlinarith)

theorem bounded_element_integral_approximation_algebraic_number_theory_minkowski (t : F) (ht : ∀ w : InfinitePlace F, w t ≤ 2) :
    ∃ x z : 𝓞 F, x ≠ 0 ∧ (z : F) = t * x ∧
      (∀ w : InfinitePlace F, approximation_constant F * Real.exp (diophantine_approximation_height_bounds.ht t) ≤ 2 * w (x : F) ∧
        w (x : F) ≤ 3 * approximation_constant F * Real.exp (diophantine_approximation_height_bounds.ht t)) ∧
      diophantine_approximation_height_bounds.ht t - Real.log 2 ≤ local_height_weight x ∧
      (Ideal.absNorm (Ideal.span {z, x}) : ℝ) ≤ (3 * approximation_constant F) ^ finrank ℚ F := by
  classical
  have finrank_pos_3 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < approximation_constant F := lt_of_lt_of_le two_pos house_degree_at_least_two
  obtain ⟨a', c', h_division_eq, log_height_division_bound⟩ := IsFractionRing.div_surjective (A := 𝓞 F) t
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero h_division_eq
  have matrix_entry_decomp : (a' : F) / (c' : F) = t := log_height_division_bound
  have c_ne_zero_x : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have hypotheses_imply_all_satisfying : (a' : F) = t * c' := by rw [← matrix_entry_decomp]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := (Ideal.dvd_iff_le).2 hle
  have h_span_ne_bot : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have j_nonzero : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at left_kernel_of_one_minus_eps; exact h_span_ne_bot left_kernel_of_one_minus_eps
  have h_d_nonempty : Ideal.span {a', c'} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at left_kernel_of_one_minus_eps; exact h_span_ne_bot left_kernel_of_one_minus_eps
  have eta_bound_2 : ∀ y ∈ J, ∃ z : 𝓞 F, (z : F) = t * y := by
    intro y hy
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [left_kernel_of_one_minus_eps]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨z, ?_⟩
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast hz
    apply mul_right_cancel₀ c_ne_zero_x
    rw [hz', hypotheses_imply_all_satisfying]; ring
  have abs_norm_pos_3 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => j_nonzero (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_abs_norm_pos_3 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => h_d_nonempty (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hnorm : bounded_height_framework.F.local_height_weight c' =
      Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + Real.log (Ideal.absNorm J : ℝ) := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [left_kernel_of_one_minus_eps, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold bounded_height_framework.F.local_height_weight
    rw [← Real.log_mul h_abs_norm_pos_3.ne' abs_norm_pos_3.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  set h := diophantine_approximation_height_bounds.ht t with h_sum_eq_8
  set S := ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hS2 : S ≤ finrank ℚ F * Real.log 2 := by
    calc S ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log 2 := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le one_le_two (ht w))
      _ = finrank ℚ F * Real.log 2 := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have spectrum_map_composition_2 := bounded_height_framework.F.height_log_norm_identity_main F a' c' hc0
  rw [matrix_entry_decomp, hnorm] at spectrum_map_composition_2
  have h_approx_bound_12 : (finrank ℚ F : ℝ) * h = Real.log (Ideal.absNorm J : ℝ) + S := by linarith
  set padic_definable_families : InfinitePlace F → ℝ := fun w => Real.exp (h - Real.log (max 1 (w t))) with h_beta_nat_multiple
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * (h - Real.log (max 1 (w t))) = finrank ℚ F * h - S := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have H_product_rule : ∏ w, padic_definable_families w ^ w.mult = Real.exp (finrank ℚ F * h - S) := by
    rw [← hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.exp_nat_mul]
  have h_log_bound_39 : ∀ w, padic_definable_families w ≤ Real.exp h := fun w =>
    Real.exp_le_exp.2 (by have := Real.log_nonneg (le_max_left 1 (w t)); linarith)
  have exp_padic_bound : ∀ w, Real.exp h ≤ 2 * padic_definable_families w := by
    intro w
    have hm : 0 < max 1 (w t) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have e : padic_definable_families w = Real.exp h / max 1 (w t) := by
      simp only [h_beta_nat_multiple]; rw [Real.exp_sub, Real.exp_log hm]
    rw [e, mul_div_assoc', le_div_iff₀ hm]
    have := max_le one_le_two (ht w)
    have := Real.exp_pos h
    nlinarith
  have h_gen_membership : (J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact j_nonzero
  obtain ⟨u, hu, h_u_exists_4⟩ := bounded_approximation_secondary_result F (J : FractionalIdeal (𝓞 F)⁰ F) padic_definable_families h_gen_membership (fun w => Real.exp_pos _) (by
    rw [FractionalIdeal.coeIdeal_absNorm, H_product_rule, show (finrank ℚ F : ℝ) * h - S = Real.log (Ideal.absNorm J : ℝ) by
      linarith, Real.exp_log abs_norm_pos_3]
    push_cast; exact le_rfl)
  obtain ⟨x, hxJ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  obtain ⟨z, hz⟩ := eta_bound_2 x hxJ
  have hxw : ∀ w : InfinitePlace F, approximation_constant F * Real.exp h ≤ 2 * w (x : F) ∧
      w (x : F) ≤ 3 * approximation_constant F * Real.exp h := by
    intro w
    obtain ⟨h1, h2⟩ := h_u_exists_4 w
    have a1 := mul_le_mul_of_nonneg_left (exp_padic_bound w) hμ.le
    have a2 := mul_le_mul_of_nonneg_left (h_log_bound_39 w) (by positivity : (0 : ℝ) ≤ 3 * approximation_constant F)
    exact ⟨by nlinarith, by nlinarith⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have := (hxw (Classical.arbitrary _)).1
    rw [h0] at this
    simp at this
    have := Real.exp_pos h
    nlinarith
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx0
  have hzx : (z : F) / (x : F) = t := by rw [hz, mul_div_assoc, div_self hxF, mul_one]
  have zmod_two_2 := bounded_height_framework.F.height_log_norm_identity_main F z x hx0
  rw [hzx] at zmod_two_2
  have hI0 : Ideal.span {z, x} ≠ ⊥ := by
    intro h0; rw [Ideal.span_eq_bot] at h0; exact hx0 (h0 x (by simp))
  have h_abs_norm_pos_4 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {z, x}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {z, x}) ≠ 0 := fun h => hI0 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have abs_norm_ge_one : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {z, x}) : ℝ) := by
    apply Real.log_nonneg
    have : Ideal.absNorm (Ideal.span {z, x}) ≠ 0 := fun h => hI0 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have h_norm_pos_3 : 0 < |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hx0)
  have h_norm_product : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast; rfl
  refine ⟨x, z, hx0, hz, hxw, ?_, ?_⟩
  ·
    have ideal_restriction_norm_bound : (finrank ℚ F : ℝ) * (h - Real.log 2) ≤ bounded_height_framework.F.local_height_weight x := by nlinarith
    unfold local_height_weight bounded_height_framework.negation_vector
    rw [le_div_iff₀ finrank_pos_3]
    refine le_trans ?_ (Real.log_le_log h_norm_pos_3 (le_max_right _ _))
    unfold bounded_height_framework.F.local_height_weight at ideal_restriction_norm_bound
    linarith
  ·
    have bound_monotone_exponent : ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ (3 * approximation_constant F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) := by
      calc ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ ∏ w : InfinitePlace F, (3 * approximation_constant F * padic_definable_families w) ^ w.mult :=
            Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg _ _) _)
              (fun w _ => pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (h_u_exists_4 w).2 _)
        _ = (3 * approximation_constant F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) := by
            rw [Finset.prod_congr rfl (fun w _ => mul_pow (3 * approximation_constant F) (padic_definable_families w) w.mult), Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, H_product_rule]
    have log_abs_norm_sum : Real.log (Ideal.absNorm (Ideal.span {z, x}) : ℝ) = bounded_height_framework.F.local_height_weight x + S - finrank ℚ F * h := by
      linarith
    have e : (Ideal.absNorm (Ideal.span {z, x}) : ℝ) = |((Algebra.norm ℤ x : ℤ) : ℝ)| * Real.exp (S - finrank ℚ F * h) := by
      rw [← Real.exp_log h_abs_norm_pos_4, log_abs_norm_sum, ← Real.exp_log h_norm_pos_3]
      unfold bounded_height_framework.F.local_height_weight
      rw [← Real.exp_add]; ring_nf
    rw [e, h_norm_product]
    calc (∏ w : InfinitePlace F, w (x : F) ^ w.mult) * Real.exp (S - finrank ℚ F * h)
        ≤ (3 * approximation_constant F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) * Real.exp (S - finrank ℚ F * h) :=
          mul_le_mul_of_nonneg_right bound_monotone_exponent (Real.exp_pos _).le
      _ = (3 * approximation_constant F) ^ finrank ℚ F := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf; simp

end bounded_height_framework.algebraic_number_theory_minkowski
