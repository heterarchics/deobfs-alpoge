import Proofs.viscosity_solution_equiv

open Matrix

namespace bounded_height_framework.main_multivariable_approximation

private theorem dual_inequality_positive_product {n : ℕ} (μ : Fin n → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ s : Fin n → ℝ, (∀ j, 0 < s j) → 1 < c * ∏ j, s j → (n : ℝ) ≤ ∑ j, s j * μ j) :
    (∀ j, 0 < μ j) ∧ (0 < n → c ≤ ∏ j, μ j) := by
  have hpos : ∀ k, 0 < μ k := by
    intro k
    by_contra hk
    push Not at hk
    have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos k
    set S := ∑ j, |μ j| with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
    set ε : ℝ := n / (2 * (S + 1)) with hε
    have hε0 : 0 < ε := by positivity
    set R : ℝ := 2 / (c * ε ^ (n - 1)) with hR
    have r_nonneg : 0 < R := by positivity
    set s : Fin n → ℝ := fun j => if j = k then R else ε with hs
    have h_sqrt_pos_2 : ∀ j, 0 < s j := fun j => by
      simp only [hs]; split_ifs
      · exact r_nonneg
      · exact hε0
    have H_product_rule : ∏ j, s j = R * ε ^ (n - 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have : ∏ j ∈ Finset.univ.erase k, s j = ∏ _j ∈ Finset.univ.erase k, ε :=
        Finset.prod_congr rfl fun j hj => by simp [hs, Finset.ne_of_mem_erase hj]
      rw [this, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin]
      simp [hs]
    have h1 : 1 < c * ∏ j, s j := by
      rw [H_product_rule, hR, div_mul_eq_mul_div, mul_div_assoc', lt_div_iff₀ (by positivity)]
      have : 0 < c * ε ^ (n - 1) := by positivity
      nlinarith
    have hsum : ∑ j, s j * μ j ≤ ε * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j = k
      · subst hj
        have : s j * μ j ≤ 0 := by
          simp only [hs, ↓reduceIte]; exact mul_nonpos_of_nonneg_of_nonpos r_nonneg.le hk
        exact this.trans (mul_nonneg hε0.le (abs_nonneg _))
      · simp only [hs, hj, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) hε0.le
    have hlt : ε * S < n := by
      rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith [h s h_sqrt_pos_2 h1]
  refine ⟨hpos, fun hn => ?_⟩
  by_contra hP
  push Not at hP
  set P := ∏ j, μ j with h_p_def_2
  have hP0 : 0 < P := Finset.prod_pos fun j _ => hpos j
  have corollary_Q : 0 ≤ (P + c) / (2 * c) := by positivity
  have hb1 : (P + c) / (2 * c) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  set a : ℝ := ((P + c) / (2 * c)) ^ ((n : ℝ)⁻¹) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have imaginary_part_inequality : a < 1 := Real.rpow_lt_one corollary_Q hb1 (by positivity)
  have han : a ^ n = (P + c) / (2 * c) := Real.rpow_inv_natCast_pow corollary_Q hn.ne'
  have h_nilpotent_2 : 1 < c * ∏ j, a / μ j := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, han, ← h_p_def_2]
    rw [show c * ((P + c) / (2 * c) / P) = (P + c) / (2 * P) by field_simp]
    rw [one_lt_div (by positivity)]; linarith
  have hsum : ∑ j, a / μ j * μ j = n * a := by
    rw [Finset.sum_congr rfl fun j _ => div_mul_cancel₀ a (hpos j).ne', Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := h (fun j => a / μ j) (fun j => div_pos ha0 (hpos j)) h_nilpotent_2
  rw [hsum] at this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

private theorem individual_lower_bound_from_product {n : ℕ} (μ : Fin n → ℝ) {c Λ : ℝ} (hμ : ∀ j, 0 < μ j)
    (H_product_rule : c ≤ ∏ j, μ j) (hsum : ∑ j, μ j ≤ Λ) (i : Fin n) : c / Λ ^ (n - 1) ≤ μ i := by
  have hle : ∀ j, μ j ≤ Λ := fun j =>
    (Finset.single_le_sum (fun k _ => (hμ k).le) (Finset.mem_univ j)).trans hsum
  have hΛ : 0 < Λ := (hμ i).trans_le (hle i)
  have h_prod_bound : ∏ j ∈ Finset.univ.erase i, μ j ≤ Λ ^ (n - 1) := by
    calc ∏ j ∈ Finset.univ.erase i, μ j ≤ ∏ _j ∈ Finset.univ.erase i, Λ :=
          Finset.prod_le_prod₀ (fun j _ => (hμ j).le) (fun j _ => hle j)
      _ = Λ ^ (n - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin]
  rw [div_le_iff₀ (pow_pos hΛ _)]
  calc c ≤ ∏ j, μ j := H_product_rule
    _ = μ i * ∏ j ∈ Finset.univ.erase i, μ j := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    _ ≤ μ i * Λ ^ (n - 1) := mul_le_mul_of_nonneg_left h_prod_bound (hμ i).le

private theorem hermitian_quadratic_form_eigenvalue_expansion {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (v : complex_vector_main_multivariable_approximation n) : (star v ⬝ᵥ H *ᵥ v).re =
      ∑ i, hH.eigenvalues i * ‖(star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) i‖ ^ 2 := by
  set U : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  have hw : star v ᵥ* U = star (star U *ᵥ v) := by
    rw [star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [← hU, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hw]
  simp only [dotProduct, mulVec_diagonal, Function.comp_apply, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.ofReal_eq_complex_ofReal, Complex.star_def, mul_left_comm,
    Complex.conj_mul', Complex.re_ofReal_mul]
  norm_cast

private theorem unitary_preserves_norm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (v : complex_vector_main_multivariable_approximation n) :
    squared_norm_sum_main_multivariable_approximation (star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) = squared_norm_sum_main_multivariable_approximation v := by
  have key : ∀ x : complex_vector_main_multivariable_approximation n, squared_norm_sum_main_multivariable_approximation x = (star x ⬝ᵥ x).re := fun x => by
    simp only [squared_norm_sum_main_multivariable_approximation, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    norm_cast
  set U : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  have hw : star v ᵥ* U = star (star U *ᵥ v) := by
    rw [star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [key, key, ← hw, ← dotProduct_mulVec, mulVec_mulVec, hU,
    mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2, one_mulVec]

private theorem trace_equals_sum_eigenvalues {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    ∑ j, (star (standard_basis_vector_main_multivariable_approximation j) ⬝ᵥ H *ᵥ standard_basis_vector_main_multivariable_approximation j).re = ∑ i, hH.eigenvalues i := by
  have h : ∀ j, star (standard_basis_vector_main_multivariable_approximation j) ⬝ᵥ H *ᵥ standard_basis_vector_main_multivariable_approximation j = H j j := fun j => by
    simp [standard_basis_vector_main_multivariable_approximation]
  have pred_trace : ∑ j, (H j j).re = (trace H).re := by simp [trace, Complex.re_sum]
  simp_rw [h]
  rw [pred_trace, hH.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp

private theorem eigenvalue_inequality_from_matrix_bound {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    {c : ℝ} (det_bound_divisibility : ∀ M : Matrix (Fin n) (Fin n) ℂ, 1 < c * ‖M.det‖ ^ 2 →
      (n : ℝ) ≤ ∑ j, (star (M j) ⬝ᵥ H *ᵥ M j).re)
    (s : Fin n → ℝ) (hs : ∀ j, 0 < s j) (hcs : 1 < c * ∏ j, s j) :
    (n : ℝ) ≤ ∑ j, s j * hH.eigenvalues j := by
  set U : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  set M : Matrix (Fin n) (Fin n) ℂ := diagonal (fun j => ((Real.sqrt (s j) : ℝ) : ℂ)) * Uᵀ with hM
  have height_bound_bilinear : ∀ j, M j = ((Real.sqrt (s j) : ℝ) : ℂ) • ⇑(hH.eigenvectorBasis j) := fun j => by
    ext k
    simp [hM, hU, diagonal_mul]
  have det_norm_eq_one : ‖U.det‖ = 1 :=
    CStarRing.norm_of_mem_unitary (det_of_mem_unitary hH.eigenvectorUnitary.2)
  have hMdet : ‖M.det‖ ^ 2 = ∏ j, s j := by
    rw [hM, det_mul, det_diagonal, det_transpose, norm_mul, det_norm_eq_one, mul_one, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hs j).le]
  have log_height_bound : ∀ j, (star (M j) ⬝ᵥ H *ᵥ M j).re = s j * hH.eigenvalues j := fun j => by
    rw [height_bound_bilinear, hH.eigenvalues_eq j, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hs j).le, Complex.re_ofReal_mul]
    rfl
  simpa only [log_height_bound] using det_bound_divisibility M (by rw [hMdet]; exact hcs)

theorem main_result_27 : second_deriv_axioms_imply_hessian_eigenvalue_bounds := by
  intro h_closed_bound n f y c hc hf det_bound_divisibility
  obtain ⟨H, hH, h_main_hypothesis⟩ := h_closed_bound.1 n f y hf
  have hdet' : ∀ M : Matrix (Fin n) (Fin n) ℂ, 1 < c * ‖M.det‖ ^ 2 →
      (n : ℝ) ≤ ∑ j, (star (M j) ⬝ᵥ H *ᵥ M j).re := by
    intro M hM
    simpa only [h_main_hypothesis] using det_bound_divisibility M hM
  obtain ⟨hpos, H_product_rule⟩ := dual_inequality_positive_product hH.eigenvalues hc
    (eigenvalue_inequality_from_matrix_bound hH hdet')
  have htrace : directional_second_deriv_sum f y = ∑ i, hH.eigenvalues i := by
    simp only [directional_second_deriv_sum, h_main_hypothesis]
    exact trace_equals_sum_eigenvalues hH
  set U : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  have group_convolution_form : ∀ v, complex_hessian_quadratic_form_main_multivariable_approximation f y v = ∑ i, hH.eigenvalues i * ‖(star U *ᵥ v) i‖ ^ 2 := fun v => by
    rw [h_main_hypothesis]; exact hermitian_quadratic_form_eigenvalue_expansion hH v
  have analytic_at_squared_norm : ∀ v, squared_norm_sum_main_multivariable_approximation v = ∑ i, ‖(star U *ᵥ v) i‖ ^ 2 := fun v => by
    rw [← unitary_preserves_norm hH v]; rfl
  refine ⟨fun v => ⟨?_, ?_⟩, fun Λ hΛ v => ?_⟩
  · rw [group_convolution_form]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hpos i).le (sq_nonneg _)
  · rw [group_convolution_form, analytic_at_squared_norm, htrace, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => (hpos j).le) (Finset.mem_univ i)) (sq_nonneg _)
  · rw [group_convolution_form, analytic_at_squared_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact individual_lower_bound_from_product _ hpos (H_product_rule (Fin.pos i)) (htrace ▸ hΛ) i

end bounded_height_framework.main_multivariable_approximation
