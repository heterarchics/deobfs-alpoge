import Proofs.height_bound_substitution

noncomputable section
namespace bounded_height_framework.height_bound_framework
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F

section
variable {F : Type} [Field F] [NumberField F]

private lemma abs_norm_principal_ideal_height_bound_framework_4 (x : 𝓞 F) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
  simp [Nat.cast_natAbs, Int.cast_abs]

private lemma abs_norm_positive_height_bound_framework_4 (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : 0 < (Ideal.absNorm I : ℝ) := by
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.pos_of_ne_zero this

private lemma prod_exp_mult_equals_exp_degree (s : ℝ) :
    ∏ w : InfinitePlace F, Real.exp s ^ w.mult = Real.exp (finrank ℚ F * s) := by
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]

private lemma sum_mult_equals_degree (c : ℝ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * c = finrank ℚ F * c := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

private lemma prime_product_exp_log (f : InfinitePlace F → ℝ) (hf : ∀ w, 0 < f w) :
    ∏ w : InfinitePlace F, f w ^ w.mult =
      Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (f w)) := by
  rw [← Real.exp_log (Finset.prod_pos fun w _ => pow_pos (hf w) _),
    Real.log_prod fun w _ => (pow_pos (hf w) _).ne']
  simp_rw [Real.log_pow]

end

theorem minkowski_height_implies_approximation_existence : prop_implication_b_height_bound_framework_4 := by
  unfold prop_implication_b_height_bound_framework_4 auxiliary_approximation_existence_height_bound_framework_4
  intro h_finite_order_id h_intro_24 F _ _ a b hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hwb : ∀ w : InfinitePlace F, 0 < w (b : F) := fun w => InfinitePlace.pos_iff.2 hbF
  have m_pos_x : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) :=
    fun w => lt_of_lt_of_le (hwb w) (le_max_right _ _)
  obtain ⟨I, hI⟩ := (Ideal.dvd_iff_le).2
    (Ideal.span_mono (by simp) : Ideal.span {b} ≤ Ideal.span {a, b})
  have b_ne_zero_x : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_card_bound_10 : I ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hI; exact b_ne_zero_x hI
  have j_nonzero : Ideal.span {a, b} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at hI; exact b_ne_zero_x hI
  have h_deriv_intbl : ∀ y ∈ I, ∃ z : 𝓞 F, z * b = y * a := by
    intro y hy
    have hmem : a * y ∈ Ideal.span {b} := by
      rw [hI]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    exact ⟨z, by rw [hz, mul_comm]⟩
  have abs_norm_pos_3 := abs_norm_positive_height_bound_framework_4 _ j_nonzero
  have hnorm : (Ideal.absNorm I : ℝ) * Ideal.absNorm (Ideal.span {a, b}) =
      ∏ w : InfinitePlace F, w (b : F) ^ w.mult := by
    rw [← abs_norm_principal_ideal_height_bound_framework_4, hI, map_mul, Nat.cast_mul, mul_comm]
  have hP := h_intro_24 F a b hb
  have matrix_product_formula : ∏ w : InfinitePlace F, max (w (a : F)) (w (b : F)) ^ w.mult =
      Real.exp (finrank ℚ F * diophantine_approximation_height_bounds.ht ((a : F) / b)) * Ideal.absNorm (Ideal.span {a, b}) := by
    rw [prime_product_exp_log _ m_pos_x, ← hP, Real.exp_add, Real.exp_log abs_norm_pos_3]
  set t : InfinitePlace F → ℝ := fun w =>
    w (b : F) * Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b)) / max (w (a : F)) (w (b : F)) with ht
  have h_t_pos : ∀ w, 0 < t w := fun w => div_pos (mul_pos (hwb w) (Real.exp_pos _)) (m_pos_x w)
  have H_product_rule : (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult := by
    apply le_of_eq
    simp only [ht, div_pow, mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [prod_exp_mult_equals_exp_degree, matrix_product_formula, ← hnorm]
    have := (Real.exp_pos (finrank ℚ F * diophantine_approximation_height_bounds.ht ((a : F) / b))).ne'
    field_simp
  obtain ⟨μ, h_mu_plus_i_ne_zero, hμ0, h_weight_lt⟩ := h_finite_order_id F I h_card_bound_10 t h_t_pos H_product_rule
  obtain ⟨a₁, ha₁⟩ := h_deriv_intbl μ h_mu_plus_i_ne_zero
  have mu_nonzero : (μ : F) ≠ 0 := by exact_mod_cast hμ0
  have h_mu_positive : ∀ w : InfinitePlace F, 0 < w (μ : F) := fun w => InfinitePlace.pos_iff.2 mu_nonzero
  have pos_log_bound : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (μ : F))) ≤
      diophantine_approximation_height_bounds.ht ((a : F) / b) + discr_log_bound_height_bound_monomial_system F := by
    intro w
    have hmul : w (a₁ : F) * w (b : F) = w (μ : F) * w (a : F) := by
      have := congrArg (fun x : 𝓞 F => w (x : F)) ha₁
      simpa using this
    have h_max_or_pair : max (w (a₁ : F)) (w (μ : F)) * w (b : F) =
        w (μ : F) * max (w (a : F)) (w (b : F)) := by
      rw [max_mul_of_nonneg _ _ (hwb w).le, mul_max_of_nonneg _ _ (h_mu_positive w).le, hmul]
    have key : max (w (a₁ : F)) (w (μ : F)) * w (b : F) ≤
        Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b) + discr_log_bound_height_bound_monomial_system F) * w (b : F) := by
      rw [h_max_or_pair]
      calc w (μ : F) * max (w (a : F)) (w (b : F))
          ≤ Real.exp (discr_log_bound_height_bound_monomial_system F) * t w * max (w (a : F)) (w (b : F)) :=
            mul_le_mul_of_nonneg_right (h_weight_lt w) (m_pos_x w).le
        _ = Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b) + discr_log_bound_height_bound_monomial_system F) * w (b : F) := by
            have := (m_pos_x w).ne'
            simp only [ht, Real.exp_add]
            field_simp
    have hle := le_of_mul_le_mul_right key (hwb w)
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le (h_mu_positive w) (le_max_right _ _))]
    exact hle
  refine ⟨a₁, μ, hμ0, ha₁, pos_log_bound, ?_⟩
  have hq : (a₁ : F) / μ = (a : F) / b := by
    rw [div_eq_div_iff mu_nonzero hbF]
    have : (a₁ : F) * b = μ * a := by exact_mod_cast ha₁
    rw [this, mul_comm]
  have hP2 := h_intro_24 F a₁ μ hμ0
  rw [hq] at hP2
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (μ : F))) ≤
      finrank ℚ F * (diophantine_approximation_height_bounds.ht ((a : F) / b) + discr_log_bound_height_bound_monomial_system F) := by
    rw [← sum_mult_equals_degree]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (pos_log_bound w) (Nat.cast_nonneg _)
  linarith

end bounded_height_framework.height_bound_framework
