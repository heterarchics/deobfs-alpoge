import Proofs.weil_height_norm_bounds
import Proofs.product_formula_weil_height
import Proofs.valuation_height_bounds_2
import Proofs.ideal_archimedean_bound
import Proofs.index_type_convenience

section

noncomputable section

namespace multivariate_polynomial_homogeneous.weil_height_bounds_2

open _root_.NumberField Module

private theorem nonzero_ideal_log_norm_nonneg {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)}
    (hI : I ≠ ⊥) : 0 ≤ Real.log (Ideal.absNorm I : ℝ) :=
  Real.log_nonneg <| by exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 hI)

theorem bounded_element_integral_approximation_weil_height_bounds {F : Type} [Field F] [NumberField F] (X : F) (B : ℝ) (hB : 0 ≤ B)
    (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp B) :
    ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧ bounded_height_framework.height_bound_monomial_system.log_house c ≤ diophantine_approximation_height_bounds.ht X + bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ∧
      bounded_height_framework.height_bound_monomial_system.log_house a ≤ diophantine_approximation_height_bounds.ht X + bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + B ∧ bounded_height_framework.height_bound_monomial_system.log_house (c - a) ≤ diophantine_approximation_height_bounds.ht X +
          bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + B + 1 ∧
      finrank ℚ F * (diophantine_approximation_height_bounds.ht X - B) ≤ log_abs_norm_weil_height_bounds c ∧
      Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h_log_d_le_e : 0 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    unfold bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system
    linarith
  obtain ⟨a', c', hc', h_div⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hc'
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ :=
    Ideal.dvd_iff_le.2 (Ideal.span_mono (show ({c'} : Set (𝓞 F)) ⊆ {a', c'} by simp))
  have h_deriv_sum_bound : Ideal.span {a', c'} * J ≠ ⊥ := by rw [← left_kernel_of_one_minus_eps]; simpa using hc0
  have hD : Ideal.span {a', c'} ≠ ⊥ := fun h ↦ h_deriv_sum_bound (by rw [h, Ideal.bot_mul])
  have j_squared_eq_neg_one : J ≠ ⊥ := fun h ↦ h_deriv_sum_bound (by rw [h, Ideal.mul_bot])
  have abs_norm_pos : (0 : ℝ) < Ideal.absNorm J := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 j_squared_eq_neg_one)
  obtain ⟨L, hL⟩ : ∃ L, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have l_pos : 0 ≤ L := hL ▸ nonzero_ideal_log_norm_nonneg j_squared_eq_neg_one
  have d_l_nonneg : (finrank ℚ F : ℝ) * (L / finrank ℚ F) = L := mul_div_cancel₀ _ hd.ne'
  have hs : 0 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + L / finrank ℚ F := add_nonneg h_log_d_le_e (div_nonneg l_pos hd.le)
  have hnorm : log_abs_norm_weil_height_bounds c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    rw [weil_height_eq_abs_norm, left_kernel_of_one_minus_eps, map_mul, Nat.cast_mul, Real.log_mul _ abs_norm_pos.ne', hL]
    exact_mod_cast mt Ideal.absNorm_eq_zero_iff.1 hD
  obtain ⟨S, hS⟩ : ∃ S, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ finrank ℚ F * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = finrank ℚ F * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have h_approx_bound_7 := product_formula_number_field_weil_height_bounds F a' c' hc0
  rw [h_div, hnorm, hS] at h_approx_bound_7
  obtain ⟨c, h_extra_2, hc, h_aeval_eq_submodule⟩ := ideal_element_archimedean_bound J j_squared_eq_neg_one
    (fun _ ↦ Real.exp (L / finrank ℚ F)) (fun _ ↦ Real.exp_pos _) <| le_of_eq <| by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, d_l_nonneg,
        ← hL, Real.exp_log abs_norm_pos]
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, (a : F) = X * c := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 <| left_kernel_of_one_minus_eps ▸
      Ideal.mul_mem_mul (Ideal.subset_span (by simp) : a' ∈ Ideal.span {a', c'}) h_extra_2
    refine ⟨a, ?_⟩
    rw [← h_div, div_mul_eq_mul_div,
      eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc')]
    exact_mod_cast ha
  have house_log_bound : bounded_height_framework.height_bound_monomial_system.log_house c ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + L / finrank ℚ F :=
    height_bound_from_places_weil_height_bounds c hs fun w ↦ by
      rw [Real.exp_add]; exact h_aeval_eq_submodule w
  have house_log_bound_2 : bounded_height_framework.height_bound_monomial_system.log_house a ≤ B + (bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + L / finrank ℚ F) :=
    height_bound_from_places_weil_height_bounds a (add_nonneg hB hs) fun w ↦ by
      rw [ha, map_mul, Real.exp_add, Real.exp_add]
      exact mul_le_mul (hX w) (h_aeval_eq_submodule w) (by positivity) (by positivity)
  have hac : (a : F) / c = X := by rw [ha, mul_div_cancel_right₀ _ (by exact_mod_cast hc)]
  have h_last_component_7 := product_formula_number_field_weil_height_bounds F a c hc
  rw [hac, hS] at h_last_component_7
  have absnorm_log_nonneg := nonzero_ideal_log_norm_nonneg (I := Ideal.span {a, c}) fun h ↦
    hc (Ideal.span_eq_bot.1 h c (by simp))
  have h_n_ne_zero := (weil_height_bounds c hc).2
  have hdc := mul_le_mul_of_nonneg_left house_log_bound hd.le
  rw [mul_add, d_l_nonneg] at hdc
  have hsub := valuation_add_ultrametric c (-a)
  rw [valuation_neg_symmetric_weil_height_bounds, ← sub_eq_add_neg] at hsub
  generalize L / finrank ℚ F = ℓ at *
  have h_theta_3 : ℓ ≤ diophantine_approximation_height_bounds.ht X := le_of_mul_le_mul_left (by linarith) hd
  have hmax : max (bounded_height_framework.height_bound_monomial_system.log_house c) (bounded_height_framework.height_bound_monomial_system.log_house a) ≤ diophantine_approximation_height_bounds.ht X + bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + B := max_le
      (by linarith) (by linarith)
  exact ⟨a, c, hc, ha, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end multivariate_polynomial_homogeneous.weil_height_bounds_2
