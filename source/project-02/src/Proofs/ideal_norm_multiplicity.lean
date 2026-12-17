module

public import Proofs.ideal_norm_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
open bounded_height_framework.V.number_field_p_adic_transfer NumberField Module diophantine_approximation_height_bounds
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

private lemma log_nat_abs_eq (n : ℤ) (hn : n ≠ 0) : negation_vector n = Real.log (n.natAbs : ℝ) := by
  unfold negation_vector
  have h1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
  rw [Nat.cast_natAbs, Int.cast_abs] at h1 ⊢
  rw [max_eq_right h1]

private lemma abs_norm_ge_one {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)

private lemma sum_multiplicities_eq_fincranks (F : Type) [Field F] [NumberField F] :
    ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem module_quotient_bound_holds : quotient_bound_implication := by
  intro f_is_additive theorem_b_approximate_element_in_ideal d φ _
  refine ⟨2 * d ^ 2 + 2 * d + 1, ?_⟩
  intro F _ _ hd L₀ L H l_nonneg h_divisor_exists_2 h_cover
  obtain ⟨hD1, hx⟩ := f_is_additive F
  have finrank_pos_3 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hH : 1 ≤ H := hD1.trans h_divisor_exists_2
  set gg := Ideal.span (insert L₀ (Set.range L))
  have hle : Ideal.span {L₀} ≤ gg := Ideal.span_mono (by simp)
  obtain ⟨psi_alpha, h_u_le_pow13⟩ := Ideal.dvd_iff_le.mpr hle
  have span_ne_bot_2 : Ideal.span {L₀} ≠ ⊥ := by simpa using l_nonneg
  have h_psi_ne_bot : psi_alpha ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at h_u_le_pow13; exact span_ne_bot_2 h_u_le_pow13
  have h_gg_ne_bot : gg ≠ ⊥ := by intro h; rw [h, Ideal.bot_mul] at h_u_le_pow13; exact span_ne_bot_2 h_u_le_pow13
  have quadratic_form_real_part_nonnegativity : Algebra.norm ℤ L₀ ≠ 0 := by simpa using l_nonneg
  have hsplit : negation_vector (Algebra.norm ℤ L₀) = Real.log (Ideal.absNorm gg) + Real.log (Ideal.absNorm psi_alpha) := by
    rw [log_nat_abs_eq _ quadratic_form_real_part_nonnegativity, ← Ideal.absNorm_span_singleton, h_u_le_pow13, map_mul, Nat.cast_mul,
      Real.log_mul (by linarith [abs_norm_ge_one h_gg_ne_bot]) (by linarith [abs_norm_ge_one h_psi_ne_bot])]
  have h_norm_ne_zero_5 : 0 ≤ Real.log (Ideal.absNorm gg) := Real.log_nonneg (abs_norm_ge_one h_gg_ne_bot)
  have h_psi_alpha : 0 ≤ Real.log (Ideal.absNorm psi_alpha) := Real.log_nonneg (abs_norm_ge_one h_psi_ne_bot)
  have norm_le_dh : negation_vector (Algebra.norm ℤ L₀) ≤ d * H := by
    have := (hx L₀ L₀).2.2.2.2.2.2.1
    rw [hd] at this
    nlinarith
  set t : InfinitePlace F → ℝ := fun _ => Real.log (Ideal.absNorm psi_alpha) / d
  have h_sum_eq_zero_3 : ∑ w : InfinitePlace F, (w.mult : ℝ) * t w = Real.log (Ideal.absNorm psi_alpha) := by
    simp only [t, ← Finset.sum_mul, sum_multiplicities_eq_fincranks, hd]
    field_simp
  obtain ⟨U, h_14, h_bound_49, hUt⟩ := theorem_b_approximate_element_in_ideal F psi_alpha h_psi_ne_bot t h_sum_eq_zero_3.ge
  rw [hd] at hUt
  have w_height_bound : ∀ w, t w ≤ H := fun w => by
    simp only [t]
    rw [div_le_iff₀ finrank_pos_3]
    linarith
  have u_ne_zero_2 : (U : F) ≠ 0 := by exact_mod_cast h_bound_49
  have log_house_bound_16 : log_house U ≤ (2 * d + 1) * H := by
    rw [(hx U U).2.2.2.2.2.2.2.2.1 _ (by positivity)]
    intro w
    rw [← Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr u_ne_zero_2)]
    have := (abs_le.mp (hUt w)).2
    nlinarith [w_height_bound w]
  have h_log_bound_23 : negation_vector (Algebra.norm ℤ U) = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) :=
    (hx U U).2.2.2.2.2.2.2.1 h_bound_49
  have place_exp_bound : negation_vector (Algebra.norm ℤ U) ≤ Real.log (Ideal.absNorm psi_alpha) + 2 * d ^ 2 * discr_log_bound_height_bound_monomial_system F := by
    rw [h_log_bound_23, ← h_sum_eq_zero_3]
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w + 2 * d * discr_log_bound_height_bound_monomial_system F) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hUt w)).2])
        (by positivity)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_multiplicities_eq_fincranks, hd] at this
    nlinarith
  have h_uv_bound : Real.log (Ideal.absNorm psi_alpha) ≤ negation_vector (Algebra.norm ℤ U) + 2 * d ^ 2 * discr_log_bound_height_bound_monomial_system F := by
    rw [h_log_bound_23, ← h_sum_eq_zero_3]
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - 2 * d * discr_log_bound_height_bound_monomial_system F) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hUt w)).1])
        (by positivity)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_multiplicities_eq_fincranks, hd] at this
    nlinarith
  have hUle : Ideal.span {U} ≤ psi_alpha := (Ideal.span_singleton_le_iff_mem psi_alpha).mpr h_14
  obtain ⟨mm, hmm⟩ := Ideal.dvd_iff_le.mpr hUle
  have h_span_ne_bot : Ideal.span {U} ≠ ⊥ := by simpa using h_bound_49
  have h_mm_ne_bot : mm ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hmm; exact h_span_ne_bot hmm
  have nonnegativity_bound_2 : Algebra.norm ℤ U ≠ 0 := by simpa using h_bound_49
  have log_abs_norm_bound : Real.log (Ideal.absNorm mm) ≤ 2 * d ^ 2 * discr_log_bound_height_bound_monomial_system F := by
    have h_negation : negation_vector (Algebra.norm ℤ U) = Real.log (Ideal.absNorm psi_alpha) + Real.log (Ideal.absNorm mm) := by
      rw [log_nat_abs_eq _ nonnegativity_bound_2, ← Ideal.absNorm_span_singleton, hmm, map_mul, Nat.cast_mul,
        Real.log_mul (by linarith [abs_norm_ge_one h_psi_ne_bot]) (by linarith [abs_norm_ge_one h_mm_ne_bot])]
    linarith
  set M : 𝓞 F := ((Ideal.absNorm mm : ℤ) : 𝓞 F)
  have h_lc_bound : M ∈ mm := by simp only [M, Int.cast_natCast]; exact Ideal.absNorm_mem mm
  have omega1_relation : M ≠ 0 := by
    simp only [M, Int.cast_natCast, ne_eq, Nat.cast_eq_zero]
    exact Ideal.absNorm_eq_zero_iff.not.mpr h_mm_ne_bot
  have h_log_house_eq_2 : log_house M = Real.log (Ideal.absNorm mm) := by
    rw [(hx M M).2.2.2.2.2.2.2.2.2, log_nat_abs_eq _ (by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr h_mm_ne_bot)]
    simp
  have hmul : M * L₀ ∈ Ideal.span {U} * gg := by
    have heq : mm * Ideal.span {L₀} = Ideal.span {U} * gg := by rw [h_u_le_pow13, hmm]; ring
    rw [← heq]
    exact Ideal.mul_mem_mul h_lc_bound (Ideal.mem_span_singleton_self L₀)
  obtain ⟨x, h_mem_span_5, hUx⟩ := Ideal.mem_span_singleton_mul.mp hmul
  have h_discr_nonneg : 0 ≤ discr_log_bound_height_bound_monomial_system F := by linarith
  refine ⟨U, M, x, h_bound_49, omega1_relation, ?_, ?_, h_mem_span_5, hUx.symm, ?_⟩
  · nlinarith
  · rw [h_log_house_eq_2]; nlinarith
  · rw [hsplit]; nlinarith

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
