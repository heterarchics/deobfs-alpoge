import Proofs.minkowski_diophantine_approx

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.matrix_step_function_data_structure
open NumberField Module bounded_height_framework.algebraic_number_theory_minkowski
open scoped nonZeroDivisors

namespace ideal_span_norm_properties

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem span_two_elements_nonzero {a b : 𝓞 F} (hb : b ≠ 0) : Ideal.span {a, b} ≠ ⊥ := by
  rw [Ne, Ideal.span_eq_bot]
  push Not
  exact ⟨b, by simp, hb⟩

theorem span_two_elements_positive_abs_norm {a b : 𝓞 F} (hb : b ≠ 0) : (0 : ℝ) < Ideal.absNorm (Ideal.span {a, b}) := by
  have h := span_two_elements_nonzero (a := a) hb
  rw [Ne, ← Ideal.absNorm_eq_zero_iff] at h
  exact_mod_cast Nat.pos_of_ne_zero h

theorem span_two_elements_fractional_nonzero {a b : 𝓞 F} (hb : b ≠ 0) :
    (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
  FractionalIdeal.coeIdeal_ne_zero.2 (span_two_elements_nonzero hb)

theorem abs_norm_inverse_eq_abs_norm_span_inv (a b : 𝓞 F) :
    ((FractionalIdeal.absNorm ((Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) : ℚ) : ℝ) =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  rfl

theorem product_formula_abs_norm_span (hP : bounded_height_framework.height_bound_framework.height_sum_formula_height_bound_framework_4) {a b : 𝓞 F} (hb : b ≠ 0) :
    ∏ w : InfinitePlace F, Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) ^ w.mult =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  have key := hP F a b hb
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      (diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) =
      -Real.log (Ideal.absNorm (Ideal.span {a, b}) : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
    linarith
  calc ∏ w : InfinitePlace F, Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) ^ w.mult
      = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) *
          (diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
        Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
    _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) *
          (diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) := (Real.exp_sum _ _).symm
    _ = _ := by rw [hsum, Real.exp_neg, Real.exp_log (span_two_elements_positive_abs_norm hb)]

theorem inverse_span_gives_integral_multiples {a b : 𝓞 F} (hb : b ≠ 0) {u : F}
    (hu : u ∈ (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) :
    (∃ a₁ : 𝓞 F, (a₁ : F) = u * a) ∧ ∃ b₁ : 𝓞 F, (b₁ : F) = u * b := by
  rw [FractionalIdeal.mem_inv_iff (span_two_elements_fractional_nonzero hb)] at hu
  have ha := hu (a : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨a, Ideal.subset_span (by simp), rfl⟩)
  have hb' := hu (b : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, Ideal.subset_span (by simp), rfl⟩)
  obtain ⟨a₁, ha₁⟩ := (FractionalIdeal.mem_one_iff _).1 ha
  obtain ⟨b₁, hb₁⟩ := (FractionalIdeal.mem_one_iff _).1 hb'
  exact ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩

end ideal_span_norm_properties

open ideal_span_norm_properties in
theorem diophantine_approximation_main_result_diophantine_approximation_minkowski (hB : bounded_approximation_property_algebraic_number_theory_minkowski) (hP : bounded_height_framework.height_bound_framework.height_sum_formula_height_bound_framework_4) (hC : minkowski_hypotheses) :
    ideal_span_norm_properties := by
  intro F _ _ a b hb
  have hμ : 0 < approximation_constant F := by linarith [(hC F).2.1]
  have hM : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 (by exact_mod_cast hb))
  obtain ⟨u, hu, hw⟩ := hB F _ (fun w => Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))))
    (inv_ne_zero (span_two_elements_fractional_nonzero hb)) (fun w => Real.exp_pos _)
    (by rw [abs_norm_inverse_eq_abs_norm_span_inv, product_formula_abs_norm_span hP hb])
  obtain ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩ := inverse_span_gives_integral_multiples hb hu
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    exact absurd this (not_le.2 (mul_pos hμ (Real.exp_pos _)))
  have b_one_ne_zero : b₁ ≠ 0 := by
    intro h0
    have : (b₁ : F) = 0 := by rw [h0]; rfl
    rw [hb₁] at this
    exact mul_ne_zero hu0 (by exact_mod_cast hb) this
  have hmax : ∀ w : InfinitePlace F, max (w (a₁ : F)) (w (b₁ : F)) = w u * max (w (a : F)) (w (b : F)) := by
    intro w
    rw [ha₁, hb₁, map_mul, map_mul, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have homogeneous_scaling_identity : ∀ w : InfinitePlace F, Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) *
      max (w (a : F)) (w (b : F)) = Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b)) := by
    intro w
    rw [Real.exp_sub, Real.exp_log (hM w), div_mul_cancel₀ _ (hM w).ne']
  have hbounds : ∀ w : InfinitePlace F,
      approximation_constant F * Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * approximation_constant F * Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b)) := by
    intro w
    rw [hmax w, ← homogeneous_scaling_identity w, ← mul_assoc, ← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (hM w).le, mul_le_mul_of_nonneg_right (hw w).2 (hM w).le⟩
  have eval_homogeneous_division_equivalence : (a₁ : F) / b₁ = (a : F) / b := by
    rw [ha₁, hb₁, mul_div_mul_left _ _ hu0]
  refine ⟨a₁, b₁, b_one_ne_zero, ?_, hbounds, ?_⟩
  · exact_mod_cast (show (a₁ : F) * b = b₁ * a by rw [ha₁, hb₁]; ring)
  · have key := hP F a₁ b₁ b_one_ne_zero
    rw [eval_homogeneous_division_equivalence] at key
    have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        minkowski_log_constant F + diophantine_approximation_height_bounds.ht ((a : F) / b) := by
      intro w
      have hpos : 0 < approximation_constant F * Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b)) := mul_pos hμ (Real.exp_pos _)
      calc Real.log (max (w (a₁ : F)) (w (b₁ : F)))
          ≤ Real.log (3 * approximation_constant F * Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b))) :=
            Real.log_le_log (lt_of_lt_of_le hpos (hbounds w).1) (hbounds w).2
        _ = minkowski_log_constant F + diophantine_approximation_height_bounds.ht ((a : F) / b) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, minkowski_log_constant]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        finrank ℚ F * (minkowski_log_constant F + diophantine_approximation_height_bounds.ht ((a : F) / b)) := by
      rw [← hm, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (Nat.cast_nonneg _)
    nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.matrix_step_function_data_structure
