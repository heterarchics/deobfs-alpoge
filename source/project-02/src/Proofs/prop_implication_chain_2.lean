import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem prop_implication_chain_secondary_result : implication_chain_a_lattice_reduction_valuation_main_results := by
  intro hm hS hE hV hR hP L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ h1 hd a a' i ha ha' s hs c y hc hgm hy
  have hl := (hm.chains L Ω F t ht hg X b S M hM hB β hβ).1
  obtain ⟨res, red⟩ := hR L Ω F t ht hg X b S M hM
  obtain ⟨l1, main_result_composition_height_quotient_p_adic_specialization, nat_cast_ne_zero_char_zero, existence_of_lift_from_unit, lift_from_unit⟩ := red a β.1
  obtain ⟨q_times_H1_times_exp_le_H1_pi, -, -, lift_compatibility_with_morphism, linear_combination_smooth_order_3⟩ := red a' β.1
  obtain ⟨-, main_result_281, -⟩ := red (a + a' + i) β.1
  have hbc : b.1 c ≠ 0 := by simpa using hc
  have complex_sign_to_zmod2 : M.minimal_bound_implies_main X (a + a' + i) β.1 (iterated_derivation_tensor_map X.D i s) = b.1 c := by rw [hgm, main_result_281, hy, mul_one]
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hbc (by simpa [reduction_problem_data.minimal_bound_implies_main] using complex_sign_to_zmod2.symm)
  obtain ⟨r, r', f, f', γ, c₀, hf, hf', on, h_valid_index, hc₀, hsum, hγ, ⟨l₀, h_l0_bound, h₀⟩, h_det_norm_lower_bound⟩ :=
    hS Ω F F b.1 _ _ _ _ _ _ (existence_of_lift_from_unit (by omega)).1 l1 (lift_compatibility_with_morphism (by omega)).1 q_times_H1_times_exp_le_H1_pi (existence_of_lift_from_unit (by omega)).2 (lift_compatibility_with_morphism (by omega)).2
      s hs.1 hs0
  have hμ : b.1 c₀ ≠ 0 := by simpa using hc₀
  rw [← Fintype.sum_prod_type' (f := fun l l' => (γ l l' • f l) ⊗ₜ[Ω] f' l')] at hsum
  have h_homogeneous_in_set : ∑ p : Fin r × Fin r', (γ p.1 p.2 • f p.1) ⊗ₜ[Ω] f' p.2 ∈ kernel_intersection_below_degree X.D i :=
    (Submodule.smul_mem_iff _ hc₀).1 (hsum ▸ hs.2)
  have choice_I2_lower_bound : ∀ p : Fin r × Fin r', M.minimal_bound_implies_main X a β.1 (γ p.1 p.2 • f p.1) ≤ 1 := fun p => (valuation_scaled_basis_eq_bound on _ _).le.trans (hγ _ _)
  have choice_alpha_exponential_bound : ∀ p : Fin r × Fin r', M.minimal_bound_implies_main X a' β.1 (f' p.2) ≤ 1 := fun p => (valuation_basis_eq_one h_valid_index _).le
  obtain ⟨v1, v2⟩ := hV L Ω F t ht hg X b S M hM a a' i β.1
  have up : b.1 c ≤ b.1 c₀ := by
    rw [← complex_sign_to_zmod2, hsum, map_smul, main_result_281]
    exact mul_le_of_le_one_right' (v1 _ (sum_mem fun p _ => pure_tensor_in_span_box (choice_I2_lower_bound p) (choice_alpha_exponential_bound p)) h_homogeneous_in_set)
  obtain ⟨E, fourier_parity, implies_euclidean_plane⟩ := hP L Ω F t ht hg X b S M hM hB β hβ h1 hd a (b.1 c₀) (by omega) hμ
  obtain ⟨E', hj_bound, hj_component⟩ := hP L Ω F t ht hg X b S M hM hB β hβ h1 hd a' (b.1 c₀) (by omega) hμ
  choose g hg' using fun p : Fin r × Fin r' => res _ (hγ p.1 p.2)
  have hrf : ∀ p : Fin r × Fin r', M.scaled_reduction X a (γ p.1 p.2 • f p.1) β.1 = g p • M.scaled_reduction X a (f p.1) β.1 := fun p => by
    simpa using (lift_from_unit 1 fun _ => f p.1).2 (fun _ => γ p.1 p.2) (fun _ => g p) (fun _ => (valuation_basis_eq_one on _).le)
      fun _ => hg' p
  have key := hE L (S.K β.1) (S.X β.1) h1 E E' i _ ⟨sum_mem fun p _ => ?_, v2 _ _ _ choice_I2_lower_bound choice_alpha_exponential_bound h_homogeneous_in_set⟩ fun h0 => ?_
  · have ceiling_quotient_formula : (4 * i : ℝ) ≤ E.degree_2 + E'.degree_2 := by exact_mod_cast key
    have degree_formula_local_embedding_approximation := is_antitone_norm_and_height_monotonicity hbc up
    have unit_shift_lemma := mul_le_mul_of_nonneg_right ceiling_quotient_formula hl.le
    nlinarith
  · by_cases h : b.1 (γ p.1 p.2) = 1
    · rw [hrf]
      exact pure_tensor_in_box_submodule (Submodule.smul_mem _ _ (implies_euclidean_plane _ (hf _) (valuation_basis_eq_one on _) (h_det_norm_lower_bound _ _ h).1))
        (hj_component _ (hf' _) (valuation_basis_eq_one h_valid_index _) (h_det_norm_lower_bound _ _ h).2)
    · have : M.scaled_reduction X a (γ p.1 p.2 • f p.1) β.1 = 0 := by
        by_contra h'
        exact h ((valuation_scaled_basis_eq_bound on _ _).symm.trans ((nat_cast_ne_zero_char_zero _ (choice_I2_lower_bound p)).1 h'))
      rw [this, zero_tmul]
      exact Submodule.zero_mem _
  · have ind := ((lift_from_unit r f).1 on).tmul_of_isDomain ((linear_combination_smooth_order_3 r' f').1 h_valid_index)
    simp only [hrf, ← smul_tmul'] at h0
    have := Fintype.linearIndependent_iff.1 ind g h0 (l₀, h_l0_bound)
    exact (nat_cast_ne_zero_char_zero _ (choice_I2_lower_bound (l₀, h_l0_bound))).2 ((valuation_scaled_basis_eq_bound on _ _).trans h₀) (by rw [hrf, this, zero_smul])

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
