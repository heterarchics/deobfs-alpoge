import Proofs.inductive_framework_bounds
import Proofs.monotone_polynomial_bound

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.height_bound_implications.shift_invariance_bounds height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework.V.number_field_p_adic_transfer (specialize submodule_approximation_condition_number_field_p_adic_transfer_2 decomposition_data_divisor_weight_renamings homogeneous_polynomial_vanishing_number_field_p_adic_transfer)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent)
open Fintype (card)

namespace step_rational_variant

theorem lower_bound_quartic_growth {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

theorem lower_bound_linear_growth {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := lower_bound_quartic_growth hG x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

theorem quartic_bound_product_inequality {k t y : ℕ} (hk : k ≤ y) (ht : t ≤ y) : k * (k * t + 1) ≤ (y + 2) ^ 4 := by
  have h1 : k * t ≤ y * y := Nat.mul_le_mul hk ht
  have h2 : k * (k * t + 1) ≤ y * (y * y + 1) := Nat.mul_le_mul hk (by omega)
  refine h2.trans ?_
  nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]

end step_rational_variant

open step_rational_variant bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.witt_vector_monotonicity in
theorem main_growth_property_exists : step_rational_variant := by
  intro hL a G G' reduce_polynomial_identity_to_S main_nonvanishing_estimate bound seq_elem γ α β σ _ _ _ _ den num e u n k κ g Q r hσ hn hk hg hden hnum hr
  classical
  have hG := reduce_polynomial_identity_to_S.1
  have hmono := hG.1
  have total_coeff_degree : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have h_deriv_degree_le : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, h_forall_b_y⟩ := main_nonvanishing_estimate n g hn
  set A : ℕ := k * (k * t + 1) with hA
  obtain ⟨E, k', desc_factor, hk'⟩ := h_forall_b_y k κ A
  set log2_color_count : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + A + A + κ + E + card γ + card α + card β + card σ ≤ log2_color_count := by omega
  obtain ⟨ρ, hρ, log_bound⟩ := seq_elem γ α β σ den num e u n (max k k') A A κ E log2_color_count Q r hσ hn hsize
    (integrality_degree_monotone_polynomial_homogenization_lift hden (by omega)) (fun l => integrality_degree_monotone_polynomial_homogenization_lift (hnum l) (by omega)) hr
  have h1 := lower_bound_linear_growth hG g
  have h2 := lower_bound_linear_growth hG (G g)
  have h3 := lower_bound_linear_growth hG (G (G g))
  have h4 := lower_bound_linear_growth hG (G (G (G g)))
  have h5 := lower_bound_linear_growth hG (G (G (G (G g))))
  have reduction_coordinate_height_dichotomy := lower_bound_linear_growth hG (G (G (G (G (G g)))))
  have h7 := lower_bound_linear_growth hG (G (G (G (G (G (G g))))))
  have z_sub_x_ne_zero := lower_bound_linear_growth hG (G (G (G (G (G (G (G g)))))))
  have h_sub_ne_zero := lower_bound_linear_growth hG (G (G (G (G (G (G (G (G g))))))))
  have height_of_pair_u_one : t ≤ G (G g) := ht.trans (hmono (by omega))
  have coeff_map_2 : A ≤ G (G (G g)) := (quartic_bound_product_inequality (by omega) height_of_pair_u_one).trans (lower_bound_quartic_growth hG _)
  have hsum : n + g + k + κ + A ≤ G (G (G (G g))) := by omega
  have w_iterated_growth : E + k' ≤ G (G (G (G (G g)))) := desc_factor.trans (hmono hsum)
  have h_iterated_bound : log2_color_count ≤ G (G (G (G (G (G g))))) := by omega
  have h_derivation_bounds : G log2_color_count ≤ G' g := by
    refine (hmono h_iterated_bound).trans (le_trans ?_ (reduce_polynomial_identity_to_S.2 g))
    have bilinear_vanishing_main_implication : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [bilinear_vanishing_main_implication]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G log2_color_count := by positivity
  have h_delta_bound_4 : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) h_derivation_bounds) h_delta_bound_4.le), ?_⟩
  intro F _ _ J γ' c z τ M hP hγ hnorm weighted_monomial_function
  have left_kernel_of_one_minus_eps : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.lift_scale_factor)) h_delta_bound_4.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (height_bound_monomial_system.height_nonneg_height_bounds_and_polynomial_evaluation (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have transition_matrix_existence : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine log_bound F J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main.polynomial_bound_with_size.monotone_property_in_k_and_B hL hP (le_max_left _ _) h_derivation_bounds left_kernel_of_one_minus_eps.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (A : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp h_mem_filter_snd den_le_n
    exact ghost_component_bound_preserved_under_level_increase (hk' p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (total_coeff_degree _ _) (fun l => h_deriv_degree_le l _ _) den_le_n hτ
      (weighted_monomial_function p s (lt_of_le_of_lt (le_max_left _ _) hp) h_mem_filter_snd)) (le_max_right _ _)

end bounded_height_framework.field_jacobian_criterion_main
