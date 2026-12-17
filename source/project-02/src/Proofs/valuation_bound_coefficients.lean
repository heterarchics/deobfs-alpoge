import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

variable {E : Type} [Field E] {v : AbsoluteValue E ℝ} {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations E g}

private lemma coefficient_one_at_valid_index {j : ℕ} (h : leading_term_at_k j (C.f j)) : C.c j 0 = 1 := by
  simpa [step_function_structure_matrix_step_filtration_foundations.c] using h.1

private lemma valuation_bound_even_index_coefficients (hN : C.sub_equiv_mapped_inductive) (w : ℕ) : v (C.c (2 * g) w) ≤ 1 := by
  simp only [step_function_structure_matrix_step_filtration_foundations.c, hN.1, HahnSeries.coeff_single]
  split_ifs <;> simp

private lemma valuation_bound_range_coefficients (height_product_bound_height_invariance_and_dependence : ∀ p ∈ tail_index_range g, v (C.c p.1 p.2) ≤ 1) {j : ℕ}
    (hj : j ∈ Set.Icc (2 * g) (4 * g + 1)) (hm : leading_term_at_k j (C.f j)) {w : ℕ}
    (hw : w ≤ (4 * g + 2) ^ 2) : v (C.c j w) ≤ 1 := by
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · rw [Nat.cast_zero, coefficient_one_at_valid_index hm, map_one]
  · apply height_product_bound_height_invariance_and_dependence (j, (w : ℤ))
    simp only [tail_index_range, Finset.mem_product, Finset.mem_Icc]
    exact ⟨hj, by exact_mod_cast hw0, by exact_mod_cast hw⟩

variable [CharZero E]

private lemma inductive_valuation_step (h_phi_3 : ring_span_characterization) (polynomial_evaluation_main_result : integral_degree_bound) (h_intro_42 : coefficient_growth_bound_integral_covering_and_lifting) (hg : 0 < g)
    (hC : C.good_hypotheses) (height_product_bound_height_invariance_and_dependence : ∀ p ∈ tail_index_range g, v (C.c p.1 p.2) ≤ 1) {k : ℕ}
    (hk : 2 * g + k + 1 ≤ 4 * g + 1) {B : ℝ} (hB : 1 ≤ B)
    (hy : ∀ w : ℕ, v (C.c (2 * g + k) w) ≤ B ^ w) (w : ℕ) :
    (1 ≤ v ((2 * g + k : ℕ) : E) → v (C.c (2 * g + k + 1) w) ≤
        (B * 2 ^ 2 ^ ((2 * g + k) * (2 * g + k + 1) + 5)) ^ w) ∧
      (IsNonarchimedean v → v (C.c (2 * g + k + 1) w) * v ((2 * g + k : ℕ) : E) ^ (2 * w) ≤ B ^ w) := by
  have hmono := (h_phi_3 E g C hC).2.1
  have monomial_degree_lt : leading_term_at_k (2 * g + k) (C.f (2 * g + k)) := hmono _ (by omega)
  have h_convolution_2 : leading_term_at_k (2 * g + k + 1) (C.f (2 * g + k + 1)) := hmono _ (by omega)
  have hmem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hcop : (2 * g + k).Coprime (2 * g + k + 1) := by simp
  obtain ⟨F, hF⟩ := (polynomial_evaluation_main_result E _ _ _ _ (by omega) (by omega) hcop monomial_degree_lt h_convolution_2).2.2.2 g C inferInstance hC
    (hmem _) (hmem _)
  have hab : (2 * g + k) * (2 * g + k + 1) ≤ (4 * g + 2) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  exact h_intro_42 E v _ _ _ _ F B (by omega) (by omega) hcop monomial_degree_lt h_convolution_2 hF (by linarith) hy
    (fun w hw => (valuation_bound_range_coefficients height_product_bound_height_invariance_and_dependence ⟨by omega, by omega⟩ h_convolution_2 (hw.trans hab)).trans (one_le_pow₀ hB)) w

private lemma uniform_valuation_bound_jacobian_chart_compatibility_lifting (h_phi_3 : ring_span_characterization) (polynomial_evaluation_main_result : integral_degree_bound) (h_intro_42 : coefficient_growth_bound_integral_covering_and_lifting) (hg : 0 < g)
    (hC : C.good_hypotheses) (hN : C.sub_equiv_mapped_inductive) (height_product_bound_height_invariance_and_dependence : ∀ p ∈ tail_index_range g, v (C.c p.1 p.2) ≤ 1)
    (gauss_theta_result : ∀ a : ℕ, 0 < a → 1 ≤ v a) (k : ℕ) (hk : k ≤ 2 * g + 1) (w : ℕ) :
    v (C.c (2 * g + k) w) ≤ (((2 : ℝ) ^ 2 ^ (4 * g * (4 * g + 1) + 5)) ^ k) ^ w := by
  induction k generalizing w with
  | zero => simpa using valuation_bound_even_index_coefficients hN w
  | succ k ih =>
    have hD : (1 : ℝ) ≤ 2 ^ 2 ^ (4 * g * (4 * g + 1) + 5) := one_le_pow₀ (by norm_num)
    have h := (inductive_valuation_step h_phi_3 polynomial_evaluation_main_result h_intro_42 hg hC height_product_bound_height_invariance_and_dependence (by omega) (one_le_pow₀ hD)
      (ih (by omega)) w).1 (gauss_theta_result _ (by omega))
    refine h.trans (pow_le_pow_left₀ (by positivity) ?_ w)
    have hab : (2 * g + k) * (2 * g + k + 1) ≤ 4 * g * (4 * g + 1) := Nat.mul_le_mul (by omega) (by omega)
    rw [pow_succ _ k]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))) (by positivity)

private def partial_product_from_2g (g k : ℕ) : ℕ := ∏ i ∈ Finset.Ico (2 * g) (2 * g + k), i

private lemma partial_product_nonzero (hg : 0 < g) (k : ℕ) : partial_product_from_2g g k ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  simp only [Finset.mem_Ico] at hi
  omega

private lemma partial_product_divides_small (hg : 0 < g) {k : ℕ} (hk : k ≤ 2 * g + 1) : partial_product_from_2g g k ∣ small g := by
  have h1 : partial_product_from_2g g k ∣ (2 * g + k).factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun i hi => ?_
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  refine h1.trans (Nat.factorial_dvd_factorial ?_)
  calc 2 * g + k ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

private lemma valuation_coefficient_decay_bound (h_phi_3 : ring_span_characterization) (polynomial_evaluation_main_result : integral_degree_bound) (h_intro_42 : coefficient_growth_bound_integral_covering_and_lifting) (hg : 0 < g)
    (hC : C.good_hypotheses) (hN : C.sub_equiv_mapped_inductive) (height_product_bound_height_invariance_and_dependence : ∀ p ∈ tail_index_range g, v (C.c p.1 p.2) ≤ 1)
    (hna : IsNonarchimedean v) (k : ℕ) (hk : k ≤ 2 * g + 1) (w : ℕ) :
    v (C.c (2 * g + k) w) ≤ ((v (partial_product_from_2g g k : E) ^ 2)⁻¹) ^ w := by
  have hle : ∀ n : ℕ, v (n : E) ≤ 1 := fun n =>
    IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have hpos : ∀ n : ℕ, n ≠ 0 → 0 < v (n : E) := fun n hn => v.pos (Nat.cast_ne_zero.mpr hn)
  induction k generalizing w with
  | zero => simpa [partial_product_from_2g] using valuation_bound_even_index_coefficients hN w
  | succ k ih =>
    have hP := hpos _ (partial_product_nonzero hg k)
    have hB : (1 : ℝ) ≤ (v (partial_product_from_2g g k : E) ^ 2)⁻¹ :=
      one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ (v.nonneg _) (hle _))
    have h := (inductive_valuation_step h_phi_3 polynomial_evaluation_main_result h_intro_42 hg hC height_product_bound_height_invariance_and_dependence (by omega) hB (ih (by omega)) w).2 hna
    have ha := hpos (2 * g + k) (by omega)
    have hsucc : partial_product_from_2g g (k + 1) = partial_product_from_2g g k * (2 * g + k) := by
      rw [partial_product_from_2g, ← add_assoc, Finset.prod_Ico_succ_top (by omega)]; rfl
    have key : (v (partial_product_from_2g g (k + 1) : E) ^ 2)⁻¹ ^ w =
        (v (partial_product_from_2g g k : E) ^ 2)⁻¹ ^ w * (v ((2 * g + k : ℕ) : E) ^ (2 * w))⁻¹ := by
      rw [hsucc, Nat.cast_mul, map_mul, pow_mul]
      ring
    rw [← add_assoc, key, le_mul_inv_iff₀ (by positivity)]
    exact h

theorem interpolation_coefficient_bound_implication : chart_ring_interpolation_growth_implies_coefficient_bound := by
  intro h_phi_3 polynomial_evaluation_main_result h_intro_42 E _ _ v g C hg hC hN height_product_bound_height_invariance_and_dependence j hj w
  obtain ⟨k, rfl⟩ : ∃ k, j = 2 * g + k := ⟨j - 2 * g, by have := hj.1; omega⟩
  have hk : k ≤ 2 * g + 1 := by have := hj.2; omega
  refine ⟨fun gauss_theta_result => ?_, fun hna => ?_⟩
  · refine (uniform_valuation_bound_jacobian_chart_compatibility_lifting h_phi_3 polynomial_evaluation_main_result h_intro_42 hg hC hN height_product_bound_height_invariance_and_dependence gauss_theta_result k hk w).trans
      (pow_le_pow_left₀ (by positivity) ?_ w)
    have hN2 : 2 ^ (4 * g * (4 * g + 1) + 5) * k ≤ 2 ^ (4 * g + 4) ^ 2 :=
      calc 2 ^ (4 * g * (4 * g + 1) + 5) * k ≤ 2 ^ (4 * g * (4 * g + 1) + 5) * 2 ^ (2 * g + 1) :=
            Nat.mul_le_mul_left _ (hk.trans Nat.lt_two_pow_self.le)
        _ = 2 ^ (4 * g * (4 * g + 1) + 5 + (2 * g + 1)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (4 * g + 4) ^ 2 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hN2
  · have h := valuation_coefficient_decay_bound h_phi_3 polynomial_evaluation_main_result h_intro_42 hg hC hN height_product_bound_height_invariance_and_dependence hna k hk w
    have hP := v.pos (Nat.cast_ne_zero.mpr (partial_product_nonzero hg k) : (partial_product_from_2g g k : E) ≠ 0)
    have h_j_bound_5 : v (small g : E) ≤ v (partial_product_from_2g g k : E) := by
      obtain ⟨m, hm⟩ := partial_product_divides_small hg hk
      rw [hm, Nat.cast_mul, map_mul]
      exact mul_le_of_le_one_right (v.nonneg _)
        (IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna)
    rw [inv_pow, ← pow_mul] at h
    calc v (C.c (2 * g + k) w) * v (small g : E) ^ (2 * w)
        ≤ (v (partial_product_from_2g g k : E) ^ (2 * w))⁻¹ * v (partial_product_from_2g g k : E) ^ (2 * w) :=
          mul_le_mul h (pow_le_pow_left₀ (v.nonneg _) h_j_bound_5 _) (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
