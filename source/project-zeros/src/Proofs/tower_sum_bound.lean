module
public import Proofs.box_character_product
public import Proofs.multidimensional_sieve_approximation
import Proofs.rational_approximation_bounds_5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.approximation_bounds_3

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem tower_sum_and_bound (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {Γ Γ' : Type} (V : product_finite_type → Γ) (V' : product_finite_type → Γ') (hV : Loc V) (hV' : Loc V')
    (hind : Indep V V') {T G : ℝ} (hT : 100 ≤ T) (hG : T ^ 30 ≤ G) (hH : H V ≤ T ^ 2) (h_apply_3 : H V' ≤ T ^ 2)
    (lam : ℝ≥0) (is_homogeneous : (lam : ℝ) ≤ G ^ 3) :
    lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V ⊞₂ lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V' = lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair V V') ∧
      w.approximation_sequence (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair V V')) (G / 2) (G ^ 20) (G ^ 4)⁻¹ := by
  have hP := indep_pair_map_add_and_orthogonal (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hind
  refine ⟨?_, ?_⟩
  · rw [hP.1, smul_dist_add]
  · have valuation_subring_integral : (0 : ℝ) < T := by linarith
    have one_minus_s_sq : (100 : ℝ) ^ 14 ≤ T ^ 14 := pow_le_pow_left₀ (by norm_num) hT 14
    have sc_threshold_lower : (100 : ℝ) ^ 14 * T ≤ T ^ 15 := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right one_minus_s_sq valuation_subring_integral.le
    have h_t_pow_le_sqrt_g : T ^ 15 ≤ √G := by
      have h1 : √(T ^ 30) ≤ √G :=     Real.sqrt_le_sqrt hG
      have h2 : √(T ^ 30) = T ^ 15    := by
        rw [show T ^ 30 = (T ^ 15)    ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
      rw [h2] at h1; exact h1
    set s := √G with hs
    have hs0 : 0 < s := by nlinarith
    have h_min_spec : 0 < G := by
      have := pow_pos valuation_subring_integral 30; linarith
    have pfaffian_as_determinant_of_submatrix : s ^ 2 = G := Real.sq_sqrt h_min_spec.le
    have hTs : (100 : ℝ) ^ 14 * T     ≤ s := sc_threshold_lower.trans h_t_pow_le_sqrt_g
    have h_ideal_gen_prop : 2 * T ≤ G := by nlinarith
    have hL : Loc (shifted_pair V V') := Loc.shifted_pair hV hV'
    have hHp : H (shifted_pair V V') ≤ (2  * T) ^ 2 := by
      have := entropy_pair_subadditivity hV hV'; nlinarith
    have h_delta_nonneg_3 : (0 : ℝ) < (G ^ 4)⁻¹ := by positivity
    have hδ1 : (G ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith))
    obtain ⟨y, hy, hd, -⟩ := rational_approximation_of_family  w.f_prime_additive hL (σ := 2 * T) (δ := (G ^ 4)⁻¹) (by linarith) h_delta_nonneg_3 hδ1 hHp
    have nonvanishing_log_representation : Real.log (2 * T /  (G ^ 4)⁻¹) ≤ 10 * s := by
      rw [div_inv_eq_mul]
      have h1 : Real.log (2 * T *     G ^ 4) ≤ Real.log (G ^ 5) :=
        Real.log_le_log (by positivity) (by rw [pow_succ' G 4]; exact mul_le_mul_of_nonneg_right h_ideal_gen_prop (by positivity))
      have h2 : Real.log (G ^ 5) =    10 * Real.log s := by
        rw [← pfaffian_as_determinant_of_submatrix, ← pow_mul, Real.log_pow]; push_cast; ring
      have h3 : Real.log s ≤ s - 1    := Real.log_le_sub_one_of_pos hs0
      linarith
    have hR : 20 * (2 * T) * (1 +     Real.log (2 * T / (G ^ 4)⁻¹)) ≤ G / 2 := by
      have analytic_approx : 0 ≤ 40 * T := by linarith
      have h1 : 20 * (2 * T) * (1     + Real.log (2 * T / (G ^ 4)⁻¹)) ≤ 40 * T * (1 + 10 * s) := by
        have := mul_le_mul_of_nonneg_left (add_le_add_left nonvanishing_log_representation 1) analytic_approx
        linarith
      have hs1 : 1 ≤ s := by nlinarith
      have h2 : 40 * T * (1 + 10 *    s) ≤ s ^ 2 / 2 := by nlinarith
      linarith
    have hB : 2000 * (2 * T + 1) ≤    G ^ 20 := by
      have wronskian_valuation_bounds_2 : 1 ≤ G := by nlinarith
      have : G ≤ G ^ 20 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
      nlinarith
    exact ⟨y, hy.mono hR hB, hd⟩

end spectral_character_approximation.global_zeta_properties.approximation_bounds_3
