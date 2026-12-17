import Proofs.specialization_height_bounds
import Proofs.witt_vector_monotonicity_bounds

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework_2.V bounded_height_framework_2.height_bound_implications.ratio_in_submodule number_field_data
open bounded_height_framework_2.V.number_field_p_adic_transfer (specialize submodule_approximation_condition_number_field_p_adic_transfer_2 decomposition_data_divisor_weight_renamings modular_form_like_structure)
open bounded_height_framework_2.V.primcodable_structure (bounded_height_number_field_conditions)
open bounded_height_framework_2.V.primcodable_structure.matrix_word_data.witt_vector_monotonicity (ghost_component_bound_preserved_under_level_increase poly_degree_monotone_algebraic_independence_bounding)
open Fintype (card)

namespace polynomial_bound_with_size

theorem monotone_property_in_k_and_B (hL : degree_function_properties) {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' B B' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F}
    {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F} (h : solution_size_constraints den num k B ρ J c z τ M) (hk : k ≤ k')
    (hB : B' ≤ B) (left_kernel_of_one_minus_eps : 0 ≤ J) : solution_size_constraints den num k' B' ρ J c z τ M where
  lift_scale_factor := ((hL F).2 B').2.2 B hB |>.trans h.lift_scale_factor
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  positive_det_nonzero_entry := h.positive_det_nonzero_entry
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) left_kernel_of_one_minus_eps)⟩

end polynomial_bound_with_size

open polynomial_bound_with_size in
theorem polynomial_bound_with_size_composition : polynomial_bound_with_size := by
  intro hL G G' hG main_nonvanishing_estimate bound seq_elem γ α β σ _ _ _ _ den num e u n k κ g r hn hk hg hden hnum hr
  classical
  have total_coeff_degree : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have h_deriv_degree_le : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, main_approximation_existence_e7_padic_matrix_and_dense_action⟩ := main_nonvanishing_estimate n g hn
  set a : ℕ := k * (k * t + 1) with ha
  obtain ⟨E, k', desc_factor, hk'⟩ := main_approximation_existence_e7_padic_matrix_and_dense_action k κ a
  set g' : ℕ := g + 2 * a + G (n + g + k + κ + a) with hg'
  have hgg : g ≤ g' := by omega
  have hsize : n + max k k' + a + a + κ + E + card γ + card α + card β + card σ ≤ g' := by
    have : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  have hr' : 1 ≤ (g' : ℝ) * r := by
    have hr0 : 0 ≤ r := by
      by_contra hneg
      have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 hneg).le
      linarith
    exact hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgg) hr0)
  obtain ⟨ρ, hρ, log_bound⟩ := seq_elem γ α β σ den num e u n (max k k') a a κ E g' r hn hsize
    (poly_degree_monotone_algebraic_independence_bounding hden hgg) (fun l => poly_degree_monotone_algebraic_independence_bounding (hnum l) hgg) hr'
  have h_delta_bound_7 : 0 < ρ := by
    by_contra hneg
    have : (G g' : ℝ) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hneg)
    linarith
  have h_thousand_le : G g' ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have hn1 : n ≤ G^[0] g := by simp; omega
    have from_membership : k ≤ G^[0] g := by simp; omega
    have h_kappa_ge_one : κ ≤ G^[0] g := by simp; omega
    have hng : n + g ≤ G^[1] g := hG.1.norm_add_le_of_le_padic_norm_bounds_and_embeddings hn1 h0
    have height_of_pair_u_one : t ≤ G^[2] g := ht.trans (hG.1.iterate_bound_apply_g hng)
    have theorem_implies : k * t ≤ G^[3] g := hG.1.valuation_mul_mono (hG.1.up from_membership (by norm_num)) height_of_pair_u_one
    have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ G^[3] g := hG.1.up (i := 0) (show 1 ≤ g by omega) (by norm_num)
    have iterate_lower_bound : k * t + 1 ≤ G^[4] g := hG.1.norm_add_le_of_le_padic_norm_bounds_and_embeddings theorem_implies house_one_le_one_house_function_and_theta_polynomials
    have h_entropy_bound_13 : a ≤ G^[5] g := hG.1.valuation_mul_mono (hG.1.up from_membership (by norm_num)) iterate_lower_bound
    have h_sum_bound_23 : n + g + k ≤ G^[2] g := hG.1.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.1.up hng (by norm_num)) (hG.1.up from_membership (by norm_num))
    have h_sum_eq_2 : n + g + k + κ ≤ G^[3] g := hG.1.norm_add_le_of_le_padic_norm_bounds_and_embeddings h_sum_bound_23 (hG.1.up h_kappa_ge_one (by norm_num))
    have h_sum_le_iterate : n + g + k + κ + a ≤ G^[6] g := hG.1.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.1.up h_sum_eq_2 (by norm_num)) h_entropy_bound_13
    have h_q_6 : G (n + g + k + κ + a) ≤ G^[7] g := hG.1.iterate_bound_apply_g h_sum_le_iterate
    have htwo : 2 ≤ G^[5] g :=
      hG.1.up (i := 1) (show 2 ≤ G g by have := hG.1.g_lower_bound_linear g; omega) (by norm_num)
    have h_abs_bound_3 : 2 * a ≤ G^[6] g := hG.1.valuation_mul_mono htwo h_entropy_bound_13
    have h_g_plus_bound : g + 2 * a ≤ G^[7] g := hG.1.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.1.up h0 (by norm_num)) h_abs_bound_3
    have iterate_bound_3 : g' ≤ G^[8] g := hG.1.norm_add_le_of_le_padic_norm_bounds_and_embeddings h_g_plus_bound h_q_6
    exact hG.le (hG.1.iterate_bound_apply_g iterate_bound_3) (by norm_num)
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_thousand_le) h_delta_bound_7.le),
    fun F _ _ J γ' c z τ M hP hγ hnorm weighted_monomial_function => ?_⟩
  have left_kernel_of_one_minus_eps : 0 < J := pos_of_mul_pos_right
    (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.lift_scale_factor)) h_delta_bound_7.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (height_nonneg_height_bounds_and_polynomial_evaluation (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have transition_matrix_existence : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine log_bound F J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (monotone_property_in_k_and_B hL hP (le_max_left _ _) h_thousand_le left_kernel_of_one_minus_eps.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (a : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp h_mem_filter_snd den_le_n
    exact ghost_component_bound_preserved_under_level_increase (hk' p (probabilistic_independence_bounds.alg_closure p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (total_coeff_degree _ _) (fun l => h_deriv_degree_le l _ _) den_le_n hτ
      (weighted_monomial_function p s (lt_of_le_of_lt (le_max_left _ _) hp) h_mem_filter_snd)) (le_max_right _ _)

end bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure
