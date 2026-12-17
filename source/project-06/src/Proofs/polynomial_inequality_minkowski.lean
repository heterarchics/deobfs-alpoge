import Proofs.degree_bound_computation
import Proofs.homogeneous_poly_derivative

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial entropy_decomposition_determinant bounded_height_framework.D height_bound_monomial_system

private theorem polynomial_inequality_bound_algebraic_number_theory_minkowski_3 (a N : ℕ) :
    1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * ((N + 1) * (N + 2) * (a * N + 1) ^ 2 + N)) ≤ (a + N + 2) ^ 16 := by
  obtain ⟨M, hM⟩ : ∃ M, M = a + N + 2 := ⟨_, rfl⟩
  rw [← hM]
  have h2 : 2 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hNM : N ≤ M := by omega
  have hN1 : N + 1 ≤ M := by omega
  have hN2 : N + 2 ≤ M := by omega
  have haM : a ≤ M := by omega
  have haN : a * N + 1 ≤ M * M := by nlinarith
  have hQ : (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ M * M * (M * M) ^ 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul hN1 hN2) (Nat.pow_le_pow_left haN 2)
  have hP : N * (N + 2) ≤ M * M := Nat.mul_le_mul hNM hN2
  have mul_le_mul_bound : a * N ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul haM (Nat.pow_le_pow_left hNM 2)
  have z_sub_x_ne_zero : 2 ^ 8 ≤ M ^ 8 := Nat.pow_le_pow_left h2 8
  have implication_chain_3 : M ^ 3 ≤ M ^ 8 := Nat.pow_le_pow_right hM1 (by norm_num)
  calc 1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * ((N + 1) * (N + 2) * (a * N + 1) ^ 2 + N))
      ≤ 1 + 2 * (M * M ^ 2) + 2 * (M * M * (M * M * (M * M) ^ 2 + M)) := by
        have h1 := Nat.mul_le_mul hP (Nat.add_le_add hQ hNM)
        have h2 := Nat.mul_le_mul_left 2 h1
        have h3 := Nat.mul_le_mul_left 2 mul_le_mul_bound
        linarith
    _ = 1 + 4 * M ^ 3 + 2 * M ^ 8 := by ring
    _ ≤ 7 * M ^ 8 := by
        have h1 : 1 ≤ M ^ 8 := Nat.one_le_pow _ _ hM1
        linarith
    _ ≤ M ^ 8 * M ^ 8 := Nat.mul_le_mul_right _ (by linarith)
    _ = M ^ 16 := by ring

private theorem linear_bound_estimation {a N D Q K Λ h x m e1 e2 E : ℝ} (hΛ : 0 ≤ Λ) (h_h_plus_lambda : 0 ≤ h + Λ) (hD0 : 0 ≤ D)
    (h_obtain_mid : D ≤ a * N ^ 2) (valuation_bound_submodule_2 : 0 ≤ N) (h_q_plus_one_bound : 1 ≤ Q) (hK : 1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * (Q + N)) ≤ K)
    (hx : x ≤ h + Λ) (hm : m ≤ Λ) (he1 : e1 ≤ Real.log (D + 1) + N * (N + 2) * (Q + (Λ + N)) + D * 0)
    (e2_intertwining : e2 ≤ Real.log (D + 1) + N * (N + 2) * (Q + (Λ + N)) + D * (h + Λ)) (hE : E ≤ x + m + e1 + e2) :
    E ≤ K * (1 + Λ) + 2 * (a * N ^ 2 + 1) * (h + Λ) := by
  have h_log_nonneg_12 : Real.log (D + 1) ≤ D := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < D + 1 by linarith)
    linarith
  have h_derivative_extension : D * (h + Λ) ≤ a * N ^ 2 * (h + Λ) := mul_le_mul_of_nonneg_right h_obtain_mid h_h_plus_lambda
  have hNN : 0 ≤ N * (N + 2) := by positivity
  have h_sign_map : N * (N + 2) ≤ N * (N + 2) * (Q + N) := le_mul_of_one_le_right hNN (by linarith)
  have haN : 0 ≤ a * N ^ 2 := hD0.trans h_obtain_mid
  have h_compact : (1 + 2 * (N * (N + 2))) * Λ ≤ K * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ
  have hBe : N * (N + 2) * (Q + (Λ + N)) = N * (N + 2) * (Q + N) + N * (N + 2) * Λ := by ring
  have H_product_rule : 0 ≤ a * N ^ 2 * (h + Λ) := mul_nonneg haN h_h_plus_lambda
  rw [hBe] at he1 e2_intertwining
  linarith

theorem opaque_main_result_applies : main_reduction_existence poly_bound_pow16 := by
  intro a N F _ _ G Λ h m₀ z hG hP
  have hΛ : 0 ≤ Λ := hG.nonneg
  have hs : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hG.size
  set D := N * (a * (N - 1)) with hD
  set R := resultant_norm_root_height_bounds_3 G (derivative G) with hR
  have hRh : R.IsHomogeneous D := resultant_derivative_is_homogeneous hG.form
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤ N * (N + 2) * (Q + (Λ + N)) :=
    house_resultant_derivative_bound hΛ hG.form hs
  have lift_zmod_deriv_eq_map : project_x (lift_to_field G) (derivative (lift_to_field G)) = MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (resultant_map_commutes_root_height_bounds_3 _ _ _ G _ hG.form.monic).symm
  set r1 := MvPolynomial.eval ![0, 1] R with hr1
  set r2 := MvPolynomial.eval ![z 0, z 2] R with norm_inv_two_real_le_one
  have h_r1_ne_zero : r1 ≠ 0 := by
    intro h0
    apply hG.lead
    rw [lift_zmod_deriv_eq_map]
    have := eval_commutes_with_ring_hom_algebraic_number_theory_minkowski (algebraMap (𝓞 F) F) R 0 1
    rw [← hr1, h0, map_zero, map_one] at this
    exact this.symm
  have r2_ne_zero : r2 ≠ 0 := by
    intro h0
    apply hP.off
    rw [lift_zmod_deriv_eq_map]
    have := eval_commutes_with_ring_hom_algebraic_number_theory_minkowski (algebraMap (𝓞 F) F) R (z 0) (z 2)
    rw [← norm_inv_two_real_le_one, h0, map_zero] at this
    exact this.symm
  refine ⟨z 0 * m₀ * r1 * r2, mul_ne_zero (mul_ne_zero (mul_ne_zero hP.ne.2 hP.ne.1) h_r1_ne_zero) r2_ne_zero, ?_, ?_⟩
  ·
    have norm_nonneg_z : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ h + Λ := by
      have := hP.size 0
      rw [show wt a 0 = 1 from rfl, one_mul] at this
      exact this
    have hz2 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ h + Λ := by
      have := hP.size 2
      rw [show wt a 2 = 1 from rfl, one_mul] at this
      exact this
    have hm : Real.log (max 1 (house ((m₀ : 𝓞 F) : F))) ≤ Λ := hP.from_good
    have h_h_plus_lambda : 0 ≤ h + Λ := (Real.log_nonneg (le_max_left _ _)).trans norm_nonneg_z
    have height_zero_one_bound : ∀ i, Real.log (max 1 (house (((![0, 1] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ 0 := by
      intro i
      fin_cases i
      · show Real.log (max 1 (house ((0 : 𝓞 F) : F))) ≤ 0
        rw [house_zero_root_height_bounds_3_3, max_eq_left zero_le_one, Real.log_one]
      · show Real.log (max 1 (house ((1 : 𝓞 F) : F))) ≤ 0
        rw [max_eq_left house_one_le_one_root_height_bounds_3, Real.log_one]
    have hxz : ∀ i, Real.log (max 1 (house (((![z 0, z 2] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ h + Λ := by
      intro i
      fin_cases i
      · exact norm_nonneg_z
      · exact hz2
    have f1 : Real.log (max 1 (house ((r1 : 𝓞 F) : F))) ≤ _ := house_eval_homogeneous_bound_algebraic_number_theory_minkowski hRh hB ![0, 1] height_zero_one_bound
    have f2 : Real.log (max 1 (house ((r2 : 𝓞 F) : F))) ≤ _ :=
      house_eval_homogeneous_bound_algebraic_number_theory_minkowski hRh hB ![z 0, z 2] hxz
    have ceiling_quotient_formula := house_mul_subadditive_algebraic_number_theory_minkowski (z 0 * m₀ * r1) r2
    have degree_formula_local_embedding_approximation := house_mul_subadditive_algebraic_number_theory_minkowski (z 0 * m₀) r1
    have unit_shift_lemma := house_mul_subadditive_algebraic_number_theory_minkowski (z 0) m₀
    have h_obtain_mid : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        rw [hD]
        calc N * (a * (N - 1)) ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have hK : (1 : ℝ) + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * (Q + N)) ≤ (poly_bound_pow16 a N : ℝ) := by
      have := polynomial_inequality_bound_algebraic_number_theory_minkowski_3 a N
      rw [hQ, show poly_bound_pow16 a N = (a + N + 2) ^ 16 from rfl]
      exact_mod_cast this
    have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by
      rw [hQ]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    show Real.log (max 1 (house ((z 0 * m₀ * r1 * r2 : 𝓞 F) : F))) ≤ _
    exact linear_bound_estimation hΛ h_h_plus_lambda (Nat.cast_nonneg D) h_obtain_mid (Nat.cast_nonneg N) h_q_plus_one_bound hK norm_nonneg_z hm f1 f2
      (by linarith)
  · intro p _ σ hu
    have : Nontrivial (witt_vector_over_Zp p) := (witt_vector_constant_coeff : witt_vector_over_Zp p →+* probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p).domain_nontrivial
    rw [map_mul, map_mul, map_mul] at hu
    have u4 := isUnit_of_mul_isUnit_right hu
    have witt_vector_generator_root_height_bounds_3_2 := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
    have primrec_snd_unpair := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
    have u1 := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
    have kernel_nonzero : ∀ u : 𝓞 F, IsUnit (σ u) → witt_vector_constant_coeff (σ u) ≠ 0 := fun u hu' => (hu'.map witt_vector_constant_coeff).ne_zero
    have h_main_bound_3 : project_x (reduce_mod_p_witt σ G) (derivative (reduce_mod_p_witt σ G)) = MvPolynomial.map (witt_vector_constant_coeff.comp σ) R := by
      have he : reduce_mod_p_witt σ G = G.map (MvPolynomial.map (witt_vector_constant_coeff.comp σ)) := by
        rw [reduce_mod_p_witt, Polynomial.map_map]
        congr 1
        ext <;> simp
      rw [he, Polynomial.derivative_map]
      exact (resultant_map_commutes_root_height_bounds_3 _ _ _ G _ hG.form.monic).symm
    refine ⟨monic_preserved_under_ring_hom_map hG.form σ, ?_, ?_, kernel_nonzero _ u1, kernel_nonzero _ primrec_snd_unpair⟩
    · rw [h_main_bound_3]
      have := eval_commutes_with_ring_hom_algebraic_number_theory_minkowski (witt_vector_constant_coeff.comp σ) R 0 1
      rw [map_zero, map_one] at this
      rw [← this]
      exact kernel_nonzero r1 witt_vector_generator_root_height_bounds_3_2
    · rw [h_main_bound_3]
      intro h0
      exact kernel_nonzero r2 u4 ((eval_commutes_with_ring_hom_algebraic_number_theory_minkowski (witt_vector_constant_coeff.comp σ) R (z 0) (z 2)).trans h0)

end bounded_height_framework.algebraic_number_theory_minkowski
