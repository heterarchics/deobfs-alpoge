module
public import Proofs.teichmuller_lift_construction
public import Proofs.fast_growing_iterate_bounds
public import Proofs.witt_vector_degree_scaling

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.height_bound_assembly bounded_height_framework.V.graded_valuation_witt_vectors
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)

namespace iterate_growth_lower_bounds

theorem bounded_by_m_plus_one {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g s n : ℕ} (hs : s ≤ g) :
    g + n + 2 * (s + 1) * n ≤ G^[3] (g + n) := by
  have h₂ : 2 * (s + 1) ≤ G^[1] (g + n) := by
    have hb := hG.2 (g + n)
    have h2 : 2 * (s + 1) ≤ (g + n + 2) ^ (g + n + 2) :=
      calc 2 * (s + 1) ≤ (g + n + 2) ^ 2 := by rw [sq]; nlinarith [Nat.zero_le (g + n), Nat.zero_le s]
        _ ≤ (g + n + 2) ^ (g + n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using h2.trans hb
  have hn : n ≤ G^[1] (g + n) := (by omega : n ≤ g + n).trans (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 _)
  have h₁ : 2 * (s + 1) * n ≤ G^[2] (g + n) := hG.entropy_subadditive h₂ hn
  exact hG.c_plus_8_le_C (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 2 _) h₁

theorem sum_of_counting_terms_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g n k a D' : ℕ} (hD : D' ≤ G^[4] (g + n)) :
    a * k + D' ≤ G^[5] (g + n + k + a) := by
  have hak : a * k ≤ G^[4] (g + n + k + a) :=
    hG.up (hG.entropy_subadditive (i := 0) (by simp only [Function.iterate_zero, id_eq]; omega) (by simp only [Function.iterate_zero, id_eq]; omega)) (by norm_num)
  have hD' : D' ≤ G^[4] (g + n + k + a) := hD.trans (hG.iterate_monotone_in_exponent_height_bounds_transfer le_rfl (by omega))
  exact hG.c_plus_8_le_C hak hD'

theorem iterate_growth_lower_bound_quadratic {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g s n k a : ℕ} (hs : s ≤ g) :
    s + n + a * k ≤ G^[2] (g + n + k + a) := by
  have h₀ : s + n ≤ G^[1] (g + n + k + a) := (by omega : s + n ≤ g + n + k + a).trans (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 _)
  have h₁ : a * k ≤ G^[1] (g + n + k + a) := hG.entropy_subadditive (i := 0) (by simp only [Function.iterate_zero, id_eq]; omega) (by simp only [Function.iterate_zero, id_eq]; omega)
  exact hG.c_plus_8_le_C h₀ h₁

end iterate_growth_lower_bounds

open iterate_growth_lower_bounds in
theorem iterate_growth_combined : iterate_growth_lower_bounds := by
  intro G G' hL taylor elim γ Φ B _ _ _ s 𝓜 I g hM hC hB n hn
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  have hs : s ≤ g := by have := hB.1; omega
  obtain ⟨D', h_stalk_bound, hD'⟩ := taylor γ Φ B s 𝓜 I g hM hC hB n (2 * (s + 1) * n) hn
  have h_proximity_bound : D' ≤ G^[4] (g + n) := by
    have := hG.iterate_bound_apply_g (bounded_by_m_plus_one hG (n := n) hs)
    exact h_stalk_bound.trans (by simpa [Function.iterate_succ_apply'] using this)
  refine ⟨D', hL.le h_proximity_bound (by norm_num), fun k a => ?_⟩
  obtain ⟨e₀, elim_result, he₀⟩ := elim s n (a * k) hn
  have h_e0_le_iterate : e₀ ≤ G^[3] (g + n + k + a) := by
    have := hG.iterate_bound_apply_g (iterate_growth_lower_bound_quadratic hG (n := n) (k := k) (a := a) hs)
    exact elim_result.trans (by simpa [Function.iterate_succ_apply'] using this)
  refine ⟨max e₀ (a * k + D'), hL.le (max_le (hG.up h_e0_le_iterate (by norm_num)) (sum_of_counting_terms_bound hG h_proximity_bound)) (by norm_num),
    fun p _ hp c hc Q₀ prod_monic hk => ?_⟩
  obtain ⟨m, J, A, h, hh, total_coeff_degree, scaled_eval_bound_2, comap_eq_p⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (Q₀ ^ a) (pow_ne_zero a prod_monic) (norm_ball_power hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, total_coeff_degree.trans (le_max_left _ _), scaled_eval_bound_2, fun i =>
    ⟨ball_radius_monotone (comap_eq_p i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a) (R₀ ^ a)
    (norm_ball_power hR₀ a) (eval_poly_pow_linear 𝓜 κ hF a) (J i) (comap_eq_p i).1
  exact ⟨R', ball_radius_monotone hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
