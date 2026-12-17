import Proofs.height_bound_substitution

noncomputable section
namespace bounded_height_framework_2.height_bound_framework
open Polynomial NumberField bounded_height_framework_2.number_field_data

private def absolute_value_from_complex_embedding {K : Type} [Field K] (σ : K →+* ℂ) : AbsoluteValue K ℝ where
  toFun x := ‖σ x‖
  map_mul' x y := by simp
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (σ x) (σ y)

private theorem sylvester_coefficient_bound_height_bound_framework_4_2 {K : Type} [Field K] (abv : AbsoluteValue K ℝ) (f g : K[X]) (m n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hf : ∀ k, abv (f.coeff k) ≤ x) (hg : ∀ k, abv (g.coeff k) ≤ x) (i j : Fin (m + n)) :
    abv (sylvester f g m n i j) ≤ x := by
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp [hf, hg, hx]

private theorem house_bounded_by_places {K : Type} [Field K] [NumberField K] (α : K) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ σ : K →+* ℂ, ‖σ α‖ ≤ r) : house α ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 fun σ => h σ

private theorem factorial_exp_upper_bound_height_bound_framework_4 (q : ℕ) (B' : ℝ) (hq : 1 ≤ q) (hB : 0 ≤ B') :
    ((q + (q - 1)).factorial : ℝ) * (q * Real.exp B') ^ (q + (q - 1)) ≤
      Real.exp (8 * q ^ 2 * (B' + 1)) := by
  set N := q + (q - 1)
  have hN2 : (N : ℝ) ≤ 2 * q := by
    have : N ≤ 2 * q := by omega
    exact_mod_cast this
  have q_ne_zero_x : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hfac : (N.factorial : ℝ) ≤ (2 * q : ℝ) ^ N := by
    calc (N.factorial : ℝ) ≤ ((N ^ N : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow N
      _ = (N : ℝ) ^ N := by push_cast; ring
      _ ≤ (2 * q : ℝ) ^ N := by gcongr
  have h_two_q_le_exp : (2 * q : ℝ) ≤ Real.exp (2 * q) := by linarith [Real.add_one_le_exp (2 * q : ℝ)]
  have hq' : (q : ℝ) ≤ Real.exp q := by linarith [Real.add_one_le_exp (q : ℝ)]
  calc ((N.factorial : ℕ) : ℝ) * (q * Real.exp B') ^ N
      ≤ (2 * q : ℝ) ^ N * (q * Real.exp B') ^ N := by gcongr
    _ = (2 * q * q * Real.exp B') ^ N := by rw [← mul_pow]; ring
    _ ≤ (Real.exp (2 * q) * Real.exp q * Real.exp B') ^ N := by gcongr
    _ = Real.exp (N * (3 * q + B')) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (8 * q ^ 2 * (B' + 1)) := by
        apply Real.exp_le_exp.2
        have h3 : 0 ≤ 3 * (q : ℝ) + B' := by positivity
        calc (N : ℝ) * (3 * q + B') ≤ 2 * q * (3 * q + B') := by gcongr
          _ ≤ 8 * q ^ 2 * (B' + 1) := by
            nlinarith [mul_nonneg (mul_nonneg hB (by positivity : (0 : ℝ) ≤ q)) (by linarith : (0 : ℝ) ≤ 4 * q - 1)]

theorem bezout_identity_for_separable_polynomial_holds : bezout_identity_for_separable_polynomial := by
  intro F _ _ q f B' hq total_coeff_degree hsep hB h_deg
  set φ := algebraMap (𝓞 F) F
  have hφ : Function.Injective φ := RingOfIntegers.coe_injective
  set main_upper_bound_expression := f.map φ with in_tsch_eval
  have nat_degree_bound_3 : main_upper_bound_expression.natDegree = q := by rw [in_tsch_eval, natDegree_map_eq_of_injective hφ, total_coeff_degree]
  have finrank_pos_4 : (derivative main_upper_bound_expression).natDegree = q - 1 := by rw [natDegree_derivative, nat_degree_bound_3]
  obtain ⟨u, w, -, -, fiber_product_construction⟩ := exists_mul_add_mul_eq_C_resultant (m := q) (n := q - 1) f (derivative f)
    total_coeff_degree.le ((natDegree_derivative_le f).trans (by rw [total_coeff_degree])) (Or.inl (by omega))
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : φ (resultant f (derivative f) q (q - 1)) = resultant main_upper_bound_expression (derivative main_upper_bound_expression) q (q - 1) := by
    rw [in_tsch_eval, derivative_map, resultant_map_map]
  refine ⟨resultant f (derivative f) q (q - 1), u, w, ?_, ?_, ?_⟩
  · intro h0
    have kernel_nonzero := resultant_ne_zero main_upper_bound_expression (derivative main_upper_bound_expression) hsep
    rw [nat_degree_bound_3, finrank_pos_4, ← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, h0, map_zero] at kernel_nonzero
    exact kernel_nonzero rfl
  · rw [← fiber_product_construction]; ring
  ·
    have hc : ∀ k, house (φ (f.coeff k)) ≤ Real.exp B' := by
      intro k
      have h1 := h_deg k
      rw [log_house, Real.log_le_iff_le_exp (by positivity)] at h1
      exact (le_max_right _ _).trans h1
    set x : ℝ := q * Real.exp B' with hx
    have q_ne_zero_x : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le q_ne_zero_x (Real.one_le_exp hB)
    have hcf : ∀ k, house (main_upper_bound_expression.coeff k) ≤ x := by
      intro k
      rw [in_tsch_eval, coeff_map]
      calc house (φ (f.coeff k)) ≤ 1 * Real.exp B' := by rw [one_mul]; exact hc k
        _ ≤ x := mul_le_mul_of_nonneg_right q_ne_zero_x (Real.exp_pos _).le
    have hcd : ∀ k, house ((derivative main_upper_bound_expression).coeff k) ≤ x := by
      intro k
      rw [coeff_derivative]
      by_cases hk : k + 1 ≤ q
      · have hcast : ((k : F) + 1) = ((k + 1 : ℕ) : F) := by push_cast; ring
        rw [hcast, mul_comm, house_nat_mul]
        have hk' : ((k + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hk
        calc ((k + 1 : ℕ) : ℝ) * house (main_upper_bound_expression.coeff (k + 1)) ≤ q * Real.exp B' :=
              mul_le_mul hk' (by rw [in_tsch_eval, coeff_map]; exact hc (k + 1)) (house_nonneg _) (by positivity)
          _ = x := rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        simp only [house, map_zero, norm_zero]
        linarith
    have h_coeff_bound_3 : house (φ (resultant f (derivative f) q (q - 1))) ≤
        ((q + (q - 1)).factorial : ℝ) * x ^ (q + (q - 1)) := by
      rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
      refine house_bounded_by_places _ (by positivity) fun σ => ?_
      have det_bound_divisibility := Matrix.det_le (abv := absolute_value_from_complex_embedding σ) (A := sylvester main_upper_bound_expression (derivative main_upper_bound_expression) q (q - 1)) (x := x)
        (sylvester_coefficient_bound_height_bound_framework_4_2 _ _ _ _ _ (by positivity)
          (fun k => (norm_embedding_le_house _ σ).trans (hcf k))
          (fun k => (norm_embedding_le_house _ σ).trans (hcd k)))
      simpa [absolute_value_from_complex_embedding, resultant, nsmul_eq_mul] using det_bound_divisibility
    have hpos : 0 < max 1 (house (φ (resultant f (derivative f) q (q - 1)))) := by positivity
    show Real.log (max 1 (house (φ _))) ≤ _
    rw [Real.log_le_iff_le_exp hpos]
    refine max_le ?_ ?_
    · exact Real.one_le_exp (by positivity)
    · exact h_coeff_bound_3.trans (factorial_exp_upper_bound_height_bound_framework_4 q B' hq hB)

end bounded_height_framework_2.height_bound_framework
