module
public import Proofs.sieve_data_structure
import Proofs.trivial_element_convolution
import Proofs.galois_covering_bound
import Proofs.projection_module_properties
import Proofs.norm_distance_bounds
import Proofs.vojta_integral_functional
import Proofs.cone_stabilizer_decomposition
import Proofs.prime_integral_sieve
import Proofs.cone_module_rational_approx
import Proofs.cone_module_approximation
import Proofs.weighted_prime_exception
import Proofs.approximation_radius
import Proofs.row_update_independence
import Proofs.finset_sum_pair_ops
import Proofs.ball_truncation_lattice

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

private theorem core_res_identity (W : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (matrix_block_diagonal_support : partition_block) :
    (W.core P).core_morphism_map (matrix_block_diagonal_support.neg_2 (W.core P).W') = matrix_block_diagonal_support.neg_2 (W.A.res P) := by
  unfold partition_block.neg_2 indexed_module_construction
  rw [Core.map_preserves_group_smul]
  congr 1
  exact (W.core P).F _ (top_level_finset_satisfies_property _)

private theorem cone_sum_lower_bound (W : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {ν : Type} [Fintype ν]
    [DecidableEq ν] {n : ℕ} {a : ν → ℕ → ℝ → ℝ≥0} (ha : ∀ i, decreasing_truncated_sequence_prop n (a i))
    {E : ν → saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data fun o i => E i o) (matrix_block_diagonal_support : partition_block) :
    -(∑ i, Cone.lift_sum_formula P n (a i)) ≤ fin_sum_inclusion (W.cone_module_from_family P n a E) (matrix_block_diagonal_support.neg_2 (W.A.res P)) := by
  rw [W.unfold_core P h7, ← core_res_identity W P matrix_block_diagonal_support, ((W.core P).embedding_preserves_gram_and_norm _ _).1]
  exact Cone.cone_lower_bound_cone_evaluation_decomposition_3 (W.sys P h7) ha hE matrix_block_diagonal_support

private theorem swap_preserves_independence {σ : Type} [Fintype σ] {_ : DecidableEq σ} {m : ℕ} [NeZero m]
    {E : σ → saturation_set → ZMod m} (hE : proper_analytic_action_data fun o α => E α o) {i j' : σ} (hij : i ≠ j') (s : ZMod m) :
    proper_analytic_action_data fun o α => update_add_multiple_additive_combinatorics_sieve E i j' s α o := by
  have h := entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb.independence_add_right hE hij (isUnit_one (M := ZMod m)) s
  simpa only [update_add_multiple_additive_combinatorics_sieve, one_mul] using h

private theorem valuation_agrees_on_top_and {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (matrix_block_diagonal_support : partition_block) :
    p_adic_norm_formula (matrix_block_diagonal_support.neg_2 W) = p_adic_norm_formula (matrix_block_diagonal_support.top W) := by
  have hnt : matrix_block_diagonal_support.neg_2 W ⊞₂ matrix_block_diagonal_support.top W = 0 := modular_pair_constructions.add_top_eq_zero (W := W) matrix_block_diagonal_support
  have hsq : p_adic_norm_formula (matrix_block_diagonal_support.neg_2 W) ^ 2 + p_adic_norm_formula (matrix_block_diagonal_support.top W) ^ 2 + 2 * fin_sum_inclusion (matrix_block_diagonal_support.neg_2 W) (matrix_block_diagonal_support.top W) = 0 := by
    rw [← norm_sq_expansion, hnt, norm_zero_normed_cone_structure_3]; ring
  have hip := inner_le_norm_mul_norm_normed_cone_structure_3 (matrix_block_diagonal_support.neg_2 W) (matrix_block_diagonal_support.top W)
  have independent_on_Z : -(p_adic_norm_formula (matrix_block_diagonal_support.neg_2 W) * p_adic_norm_formula (matrix_block_diagonal_support.top W)) ≤ fin_sum_inclusion (matrix_block_diagonal_support.neg_2 W) (matrix_block_diagonal_support.top W) := by
    linarith [neg_abs_le (fin_sum_inclusion (matrix_block_diagonal_support.neg_2 W) (matrix_block_diagonal_support.top W))]
  have h1 : (p_adic_norm_formula (matrix_block_diagonal_support.neg_2 W) - p_adic_norm_formula (matrix_block_diagonal_support.top W)) ^ 2 ≤ 0 := by nlinarith
  have h2 : p_adic_norm_formula (matrix_block_diagonal_support.neg_2 W) - p_adic_norm_formula (matrix_block_diagonal_support.top W) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

private theorem bound_from_real_inequality {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L}
    {y : w.W.M.F} {r : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y r) {m : ℕ} (hm : 1 ≤ m) {S : ℝ} (hS : (r : ℝ) ≤ S) :
    step_function_is_staircase y (1 / (m : ℝ)) S := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [h1 a, h1 (1 / (m : ℝ) * ⌈a / (1 / (m : ℝ))⌉)]
    congr 2
    have eval_homogeneous_division_equivalence : a / (1 / (m : ℝ)) = a * m := by field_simp
    rw [eval_homogeneous_division_equivalence]
    apply le_antisymm
    · apply Int.ceil_mono
      have h0 : a * m ≤ (⌈a * m⌉ : ℝ) := Int.le_ceil _
      rw [one_div_mul_eq_div, le_div_iff₀ hm0]
      exact h0
    · apply Int.ceil_le.2
      have hc : ⌈a * m⌉ ≤ ⌈a⌉ * (m : ℤ) := by
        apply Int.ceil_le.2
        push_cast
        exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hm0.le
      have hc' : ((⌈a * m⌉ : ℤ) : ℝ) ≤ (⌈a⌉ : ℝ) * m := by exact_mod_cast hc
      rw [one_div_mul_eq_div, div_le_iff₀ hm0]
      exact hc'
  · refine top_unique ?_
    rw [← h2]
    exact y.anti (neg_le_neg hS)
  · rw [h1 a]
    refine le_bot_iff.1 ?_
    rw [← h3]
    apply y.anti
    have ball_image_subset : (r : ℝ) < a := lt_of_le_of_lt hS ha
    have hca : (r : ℤ) < ⌈a⌉ := by
      rw [← Int.cast_lt (R := ℝ)]
      exact lt_of_lt_of_le (by exact_mod_cast ball_image_subset) (Int.le_ceil a)
    have : (r : ℤ) + 1 ≤ ⌈a⌉ := hca
    exact_mod_cast this

private theorem real_polynomial_inequality_bound_field_galois_approximation {X S B T c h_structure dyadic_divisibility m : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (hc : c ≤ T) (hc0 : 0 ≤ c) (hDz : h_structure ≤ B) (h_d_eq_eval : dyadic_divisibility ≤ c * (T + 1)) (hm1 : 1 ≤ m)
    (hm : m ≤ 17 * X) :
    h_structure + dyadic_divisibility + c * S * Real.log (2 * S / (1 / m)) ≤ 2 * 10 ^ 6 * X ^ 8 := by
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hm0 : 0 < m := by linarith only [hm1]
  have he : 2 * S / (1 / m) = 2 * S * m := by field_simp
  have nonvanishing_log_representation : Real.log (2 * S / (1 / m)) ≤ 2 * S * (17 * X) := by
    rw [he]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have : 2 * S * m ≤ 2 * S * (17 * X) := mul_le_mul_of_nonneg_left hm (by positivity)
    linarith only [this]
  have h_log_nonneg_29 : 0 ≤ Real.log (2 * S / (1 / m)) := by
    rw [he]; apply Real.log_nonneg
    have h_x_cubed_le : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hX])
    have h1 : (1 : ℝ) ≤ S := by rw [hS]; linarith only [h_x_cubed_le]
    nlinarith only [h1, hm1]
  have c_le_x : c ≤ X := hc.trans hT
  have h1 : c * S * Real.log (2 * S / (1 / m)) ≤ X * S * (2 * S * (17 * X)) := by
    have := mul_le_mul_of_nonneg_right c_le_x hS0.le
    exact mul_le_mul this nonvanishing_log_representation h_log_nonneg_29 (by positivity)
  have h2 : X * S * (2 * S * (17 * X)) = 1360000 * X ^ 8 := by rw [hS]; ring
  have valuation_subring_integral : 0 ≤ T := hc0.trans hc
  have h3 : dyadic_divisibility ≤ X * (X + 1) := h_d_eq_eval.trans (mul_le_mul c_le_x (by linarith only [hT]) (by linarith only [valuation_subring_integral]) h_log_height_nonneg_3)
  have hX2 : X * (X + 1) + X ≤ X ^ 8 := by
    have a1 : X ^ 3 ≤ X ^ 8 := pow_le_pow_right₀ (by linarith only [hX]) (by norm_num)
    have bound_iterated : 100 * X ≤ X ^ 2 := by nlinarith only [hX]
    have k_leq_R_bound : 100 * X ^ 2 ≤ X ^ 3 := by
      have := mul_le_mul_of_nonneg_left bound_iterated h_log_height_nonneg_3
      nlinarith only [this]
    nlinarith only [a1, bound_iterated, k_leq_R_bound, hX]
  linarith only [h1, h2, h3, hX2, hDz, hB, pow_nonneg h_log_height_nonneg_3 8]

private theorem ratio_bound_half {X S height_bound_condition_valuation_equivalence_asymptotics T c Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (analytic_approx_3 : 1 ≤ T)
    (hc : c ≤ T) (hc0 : 0 ≤ c) (hΛ : X ^ 90 ≤ Λ) (h_second_component_17 : height_bound_condition_valuation_equivalence_asymptotics ≤ 2 * 10 ^ 6 * X ^ 8) :
    c * height_bound_condition_valuation_equivalence_asymptotics / (T / (4 * S) * Λ) ≤ 1 / 2 := by
  have h_log_height_nonneg_3 : 0 < X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have valuation_subring_integral : 0 < T := by linarith only [analytic_approx_3]
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 2 * (T / (4 * S) * Λ) = T * Λ / (8 * S) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : c * height_bound_condition_valuation_equivalence_asymptotics ≤ T * (2 * 10 ^ 6 * X ^ 8) := by
    calc c * height_bound_condition_valuation_equivalence_asymptotics ≤ c * (2 * 10 ^ 6 * X ^ 8) := mul_le_mul_of_nonneg_left h_second_component_17 hc0
      _ ≤ T * (2 * 10 ^ 6 * X ^ 8) := mul_le_mul_of_nonneg_right hc (by positivity)
  have h2 : T * (2 * 10 ^ 6 * X ^ 8) * (8 * S) = T * (32 * 10 ^ 8 * X ^ 11) := by rw [hS]; ring
  have h3 : (32 * 10 ^ 8 : ℝ) ≤ X ^ 79 := by
    have : (100 : ℝ) ^ 79 ≤ X ^ 79 := pow_le_pow_left₀ (by norm_num) hX 79
    linarith only [this, show (32 * 10 ^ 8 : ℝ) ≤ 100 ^ 79 by norm_num]
  have h4 : 32 * 10 ^ 8 * X ^ 11 ≤ Λ := by
    have : X ^ 90 = X ^ 79 * X ^ 11 := by ring
    nlinarith only [h3, this, hΛ, pow_pos h_log_height_nonneg_3 11]
  have h5 : c * height_bound_condition_valuation_equivalence_asymptotics * (8 * S) ≤ T * (2 * 10 ^ 6 * X ^ 8) * (8 * S) := mul_le_mul_of_nonneg_right h1 (by positivity)
  nlinarith only [h5, h2, h4, valuation_subring_integral]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {n : ℕ} {T poly_bounded_at h_lo_nonneg τ tau_val ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {scaled_ker_projection : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → saturation_set → 𝓞 L}
  {cN : Fin k → ℤ} {D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k}

theorem lower_bound_on_inner_product_form (hI : sieve_data_structure_field_galois_approximation w ω n T poly_bounded_at h_lo_nonneg τ tau_val ε e₁ R B j scaled_ker_projection b k V cN D) :
    ∀ matrix_block_diagonal_support : partition_block, p_adic_norm_formula (matrix_block_diagonal_support.top w.W) ^ 2 ≤ 3 * T → ∀ v,
      -sum_additive_combinatorics_sieve_3 n b - 10 * (e₁ + 3) * T ≤ fin_sum_inclusion (D.z v) (matrix_block_diagonal_support.neg_2 w.W) := by
  let _ : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  intro matrix_block_diagonal_support htop v
  have hT := hI.hT
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith only [hT]
  have k_at_least_three : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have eps_le_tenth : ε ≤ 1 / 10 := by
    by_cases hε0 : ε ≤ 0
    · linarith only [hε0]
    · replace hε0 := not_le.1 hε0
      have h5 : (5 : ℝ) * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [k_at_least_three]) hε0.le
      linarith only [h5, hI.hε]
  have const_coeff_one : 1 ≤ poly_bounded_at := by linarith only [hI.homogeneous_approx_bound]
  have hR1 : 1 ≤ R := by linarith only [hI.approx_bound, show 0 ≤ poly_bounded_at ^ 2 * T ^ 2 by positivity]
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have h_comap_over : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero
  have card_dependent_le_n : (Fintype.card w.D : ℝ) ≤ T := by nlinarith only [hI.hcard, hD1, h_comap_over]
  have l_prime_exists : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.card_D_eq_finrank, Fintype.card_eq_nat_card]
    exact IsGalois.card_aut_eq_finrank (F := ℚ) (E := L)
  have h_card_bound_22 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod, l_prime_exists]; push_cast; linarith only [hI.hcard]
  have hnN : p_adic_norm_formula (matrix_block_diagonal_support.neg_2 w.W) = p_adic_norm_formula (matrix_block_diagonal_support.top w.W) := valuation_agrees_on_top_and _ matrix_block_diagonal_support
  have norm_nonneg_inst : 0 ≤ p_adic_norm_formula (matrix_block_diagonal_support.neg_2 w.W) := norm_nonneg_normed_cone_structure_3 _
  have norm_sq_le_t : p_adic_norm_formula (matrix_block_diagonal_support.neg_2 w.W) ^ 2 ≤ 3 * T := by rw [hnN]; exact htop
  have h_norm_le_t_2 : p_adic_norm_formula (matrix_block_diagonal_support.neg_2 w.W) ≤ T := by
    have h_bound_51 : 3 * T ≤ T ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by linarith only [hT])
    exact (pow_le_pow_iff_left₀ norm_nonneg_inst (by linarith only [hT]) two_ne_zero).1 (norm_sq_le_t.trans h_bound_51)
  have h_one_le_6 : 1 ≤ poly_bounded_at * T := by nlinarith only [const_coeff_one, analytic_approx_3]
  have approx_times_t_le_r : poly_bounded_at * T ≤ R := by
    have : poly_bounded_at * T ≤ (poly_bounded_at * T) ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith only [h_one_le_6]) h_one_le_6
    linarith only [this, hI.approx_bound, show (poly_bounded_at * T) ^ 2 = poly_bounded_at ^ 2 * T ^ 2 by ring]
  set X : ℝ := R + B + T + 100 with h_ratio_quantity_eq
  have hB0 : 0 ≤ B := le_trans (w.functional_nonneg (hI.hfin v)) (hI.hD v)
  have h_lower_bound_19 : 100 ≤ X := by linarith only [h_ratio_quantity_eq, hR1, hB0, hT]
  have h_log_height_nonneg_3 : 0 < X := by linarith only [h_lower_bound_19]
  have mul_support_subset : T ≤ X := by linarith only [h_ratio_quantity_eq, hR1, hB0]
  have hBX : B ≤ X := by linarith only [h_ratio_quantity_eq, hR1, hT]
  set e' : ℝ := 1 / (16 * X) with h_e_prime_2
  have he'0 : 0 < e' := by positivity
  have h_e_prime : e' ≤ 1 := by
    rw [h_e_prime_2, div_le_one (by positivity)]; linarith only [h_lower_bound_19]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈16 * X⌉₊ := ⟨_, rfl⟩
  have h_dvd_count : 16 * X ≤ m := hm ▸ Nat.le_ceil _
  have index_mul_le : (m : ℝ) ≤ 17 * X := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 16 * X by positivity)
    rw [← hm] at this; linarith only [this, h_lower_bound_19]
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith only [h_dvd_count, h_lower_bound_19])
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set δ : ℝ := 1 / (m : ℝ) with h_det_eq_11
  have h_delta_nonneg_3 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / (16 * X) := one_div_le_one_div_of_le (by positivity) h_dvd_count
  set S : ℝ := 200 * X ^ 3 with h_s_def_3
  have hS0 : 0 < S := by positivity
  have h_x_cubed_le : X ≤ X ^ 3 := by
    have : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ (by linarith only [h_lower_bound_19])
    nlinarith only [this, h_log_height_nonneg_3]
  have lt_max_right := bracket_predicate_bound w matrix_block_diagonal_support analytic_approx_3 he'0 h_e_prime h_norm_le_t_2
  obtain ⟨y, successor_x, monomial_degree_lt, h_d_eq_eval, hdy, -⟩ := w.exists_nearby_approximation lt_max_right h_delta_nonneg_3
  have hyS : 10 * T ^ 2 / e' + 2 * δ ≤ S := by
    have h1 : 10 * T ^ 2 / e' = 160 * X * T ^ 2 := by rw [h_e_prime_2]; field_simp; ring
    have h2 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) mul_support_subset 2
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [h_lower_bound_19])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [h_lower_bound_19])
    rw [h1, h_s_def_3]
    nlinarith only [h2, h3, h4, h_log_height_nonneg_3]
  have h_staircase_step : step_function_is_staircase y δ S := approximation_radius_monotone monomial_degree_lt hyS
  have h_convolution_2 : step_function_is_staircase (D.z v) δ S := by
    rw [h_det_eq_11]
    refine bound_from_real_inequality (D.int v) hm1 ?_
    linarith only [hI.hR v, h_ratio_quantity_eq, hB0, hT, h_x_cubed_le, h_s_def_3]
  have h_delta_le_s : δ ≤ S := by
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [h_lower_bound_19])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [h_lower_bound_19])
    linarith only [h3, h4, h_s_def_3]
  obtain ⟨-, h_det_eq_t, -⟩ := w.sum_approximation_bounds h_delta_nonneg_3 h_delta_le_s (hI.hfin v) successor_x h_convolution_2 h_staircase_step
  have hK0 : 0 < T / (4 * S) := by positivity
  have main_conjunction_third_group_holds := w.counting_bound_main hI.hω (fun q => w.local_cross_term q (D.z v) y S)
    (fun q => (norm_topology_distance.dist_bound_with_defect w q (hI.hfin v) successor_x hS0).1) h_det_eq_t hK0
  have h_second_component_17 : w.conductor_sum (D.z v) + w.conductor_sum y + w.supported_by_K_only * S * Real.log (2 * S / δ) ≤ 2 * 10 ^ 6 * X ^ 8 := by
    have spec_map_comp_eq : 0 ≤ w.supported_by_K_only := le_trans (by linarith only [hD1]) w.card_D_le_bound
    exact real_polynomial_inequality_bound_field_galois_approximation (m := (m : ℝ)) h_lower_bound_19 h_s_def_3 hBX mul_support_subset hI.supported_by_k_3 spec_map_comp_eq (hI.hD v)
      (h_d_eq_eval.trans (le_of_eq (by ring))) (by exact_mod_cast hm1) index_mul_le
  have h_log_bound_43 : X ^ 90 ≤ ω.Λ := by
    refine le_trans (pow_le_pow_left₀ h_log_height_nonneg_3.le ?_ 90) hI.hΛ
    nlinarith only [h_log_height_nonneg_3, k_at_least_three]
  have h_log_cubed_eq_3 := ratio_bound_half h_lower_bound_19 h_s_def_3 analytic_approx_3 card_dependent_le_n (by linarith only [hD1]) h_log_bound_43 h_second_component_17
  obtain ⟨P, h_weighted_homog_sum, h_prime_weight, map_vec_eq_sum⟩ :=
    prime_weight_structure.weight_exception_sum_bound.exists ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod ω (hI.almost_every v) main_conjunction_third_group_holds) (by linarith only [h_log_cubed_eq_3, eps_le_tenth])
  have h_mult_submult_2 : P ∈ w.multiplicative_submultiplicative := hI.hω (Finset.mem_coe.2 h_weighted_homog_sum)
  obtain ⟨E, hE⟩ := hI.evasion_condition P h_weighted_homog_sum
  have h7 := ω.prime_lower_bound_2 P h_weighted_homog_sum
  have hd := h_prime_weight E hE
  have h_e1_nonneg : 0 ≤ e₁ := le_trans dist_nonneg hd
  have kernel_nonzero : ((none, scaled_ker_projection) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), scaled_ker_projection) := by simp
  have hU : proper_analytic_action_data fun o i =>
      update_add_multiple_additive_combinatorics_sieve E (none, scaled_ker_projection) (some (.inr j), scaled_ker_projection) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n)) i o := by
    convert swap_preserves_independence hE.1 kernel_nonzero ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))
  obtain ⟨good_point_structure_analytic_rigidity_jet_transfer, hLc⟩ : ∃ good_point_structure_analytic_rigidity_jet_transfer : (w.A.res P).M.F, good_point_structure_analytic_rigidity_jet_transfer = w.omega_is_good.cone_module_from_family P n b
      (update_add_multiple_additive_combinatorics_sieve E (none, scaled_ker_projection) (some (.inr j), scaled_ker_projection) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))) := ⟨_, rfl⟩
  have tower_degree_lower_bound : dist (w.truncated_composition_in_kernel P (D.z v)) good_point_structure_analytic_rigidity_jet_transfer ≤ e₁ := by rw [hLc]; exact hd
  have top_val_eq : ∑ i, Cone.lift_sum_formula P n (b i) = sum_additive_combinatorics_sieve_3 n b :=
    (eq_under_support_additive_combinatorics_sieve_2 w.implies_cohomological_bound_hypotheses_3 b hI.hb (fun i m' μ h =>
      ⟨(hI.hsupp i m' μ h).1, lt_of_lt_of_le (hI.hsupp i m' μ h).2 (hI.prime_lower_bound P h_weighted_homog_sum)⟩)).2
  have h_inner_product_2 : -sum_additive_combinatorics_sieve_3 n b ≤ fin_sum_inclusion good_point_structure_analytic_rigidity_jet_transfer (matrix_block_diagonal_support.neg_2 (w.A.res P)) := by
    rw [hLc, ← top_val_eq]; exact cone_sum_lower_bound w.omega_is_good P h7 hI.hb hU matrix_block_diagonal_support
  have scaled_bound_lower : p_adic_norm_formula good_point_structure_analytic_rigidity_jet_transfer ≤ poly_bounded_at * T := by
    have hsq : Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * n * Real.log P) ≤ T := by
      have h_last_bound_4 : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have H_product_rule : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log P ≤ T * T := by
        rw [mul_assoc]
        exact mul_le_mul h_card_bound_22 (hI.hn P h_weighted_homog_sum) h_last_bound_4 (by linarith only [hT])
      calc Real.sqrt _ ≤ Real.sqrt (T * T) := Real.sqrt_le_sqrt H_product_rule
        _ = T := Real.sqrt_mul_self (by linarith only [hT])
    have hnl := w.omega_is_good.cone_norm_bound P h7 hI.hb (ϱ := poly_bounded_at.toNNReal)
      (fun i μ _ => by simpa using Real.toNNReal_le_toNNReal (hI.b_le_approximation i 0 μ)) hU
    have h_finite_set_2 : ((poly_bounded_at.toNNReal : ℝ≥0) : ℝ) = poly_bounded_at := Real.coe_toNNReal _ (by linarith only [const_coeff_one])
    rw [h_finite_set_2] at hnl
    rw [hLc]
    exact hnl.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [const_coeff_one]))
  have h_gen_generic : p_adic_norm_formula (w.truncated_composition_in_kernel P (D.z v)) = p_adic_norm_formula (D.z v) := (w.projection_preserves_norm_and_component h_mult_submult_2 (D.z v)).2
  have h_weight_eq_2 : p_adic_norm_formula (D.z v) ≤ 2 * X := by
    have h1 := dist_triangle (w.truncated_composition_in_kernel P (D.z v)) good_point_structure_analytic_rigidity_jet_transfer 0
    have e1 : p_adic_norm_formula (w.truncated_composition_in_kernel P (D.z v)) = dist (w.truncated_composition_in_kernel P (D.z v)) 0 := rfl
    have e2 : p_adic_norm_formula good_point_structure_analytic_rigidity_jet_transfer = dist good_point_structure_analytic_rigidity_jet_transfer 0 := rfl
    have b_le_approximation : poly_bounded_at ≤ poly_bounded_at * T := le_mul_of_one_le_right (by linarith only [const_coeff_one]) analytic_approx_3
    linarith only [h1, e1, e2, tower_degree_lower_bound, scaled_bound_lower, h_gen_generic, hI.he₁, approx_times_t_le_r, b_le_approximation, h_ratio_quantity_eq, hB0, hT]
  have h_transfer_negate : w.truncated_composition_in_kernel P (matrix_block_diagonal_support.neg_2 w.W) = matrix_block_diagonal_support.neg_2 (w.A.res P) := by
    unfold partition_block.neg_2
    rw [w.projection_is_module_homogeneous h_mult_submult_2, w.eval_sum_eq_sum_res h_mult_submult_2]
  have h_n_le_np : p_adic_norm_formula (matrix_block_diagonal_support.neg_2 (w.A.res P)) = p_adic_norm_formula (matrix_block_diagonal_support.neg_2 w.W) := by
    rw [← h_transfer_negate]; exact (w.projection_preserves_norm_and_component h_mult_submult_2 _).2
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := norm_topology_distance.dist_bound_with_defect w (w.prime_index_pair P h_mult_submult_2) (hI.hfin v) successor_x hS0
  have h_growth_bound_12 : dist (D.z v) y ^ 2 ≤ dist (w.truncated_composition_in_kernel P (D.z v)) (w.truncated_composition_in_kernel P y) ^ 2 +
      8 * S * w.local_cross_term (w.prime_index_pair P h_mult_submult_2) (D.z v) y S := by
    rw [w.rel_implies h_mult_submult_2, w.rel_implies h_mult_submult_2]; exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure.2.2
  have hcol : w.local_cross_term (w.prime_index_pair P h_mult_submult_2) (D.z v) y S < T / (4 * S) := map_vec_eq_sum h_mult_submult_2
  have hC : 4 * S * w.local_cross_term (w.prime_index_pair P h_mult_submult_2) (D.z v) y S < T := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * S)).1 hcol
    linarith only [this]
  have equiv_preserves_unit_coordinate := dist_sq_expansion_normed_cone_structure (D.z v) y
  have truncated_expansion := dist_sq_expansion_normed_cone_structure (w.truncated_composition_in_kernel P (D.z v)) (w.truncated_composition_in_kernel P y)
  rw [h_gen_generic, (w.projection_preserves_norm_and_component h_mult_submult_2 y).2] at truncated_expansion
  have inner_prod_bound_2 : fin_sum_inclusion (w.truncated_composition_in_kernel P (D.z v)) (w.truncated_composition_in_kernel P y) ≤ fin_sum_inclusion (D.z v) y + T := by
    linarith only [h_growth_bound_12, equiv_preserves_unit_coordinate, truncated_expansion, hC]
  have hdist : dist y (matrix_block_diagonal_support.neg_2 w.W) ≤ 3 / (16 * X) := by
    have : 3 / (16 * X) = 1 / (16 * X) + 2 * (1 / (16 * X)) := by ring
    rw [this]; linarith only [hdy, hδ1, h_e_prime_2]
  have hdr : dist (w.truncated_composition_in_kernel P y) (matrix_block_diagonal_support.neg_2 (w.A.res P)) ≤ dist y (matrix_block_diagonal_support.neg_2 w.W) := by
    rw [← h_transfer_negate]; exact w.dist_bound_via_local_conditions P _ _
  have hA : p_adic_norm_formula (D.z v) * dist y (matrix_block_diagonal_support.neg_2 w.W) ≤ 3 / 8 := by
    have := mul_le_mul h_weight_eq_2 hdist dist_nonneg (by linarith only [h_log_height_nonneg_3])
    have e : 2 * X * (3 / (16 * X)) = 3 / 8 := by field_simp; ring
    linarith only [this, e]
  have hA' : p_adic_norm_formula (w.truncated_composition_in_kernel P (D.z v)) * dist (w.truncated_composition_in_kernel P y) (matrix_block_diagonal_support.neg_2 (w.A.res P)) ≤ 3 / 8 := by
    rw [h_gen_generic]; exact (mul_le_mul_of_nonneg_left hdr (norm_nonneg_normed_cone_structure_3 _)).trans hA
  have h_a_double_prime : p_adic_norm_formula (D.z v) * dist (matrix_block_diagonal_support.neg_2 w.W) y ≤ 3 / 8 := by rw [dist_comm]; exact hA
  have hB' : p_adic_norm_formula (matrix_block_diagonal_support.neg_2 (w.A.res P)) * dist (w.truncated_composition_in_kernel P (D.z v)) good_point_structure_analytic_rigidity_jet_transfer ≤ e₁ * T := by
    rw [h_n_le_np, mul_comm]; exact mul_le_mul tower_degree_lower_bound h_norm_le_t_2 norm_nonneg_inst h_e1_nonneg
  have h2 := cross_inner_product_approx (matrix_block_diagonal_support.neg_2 (w.A.res P)) (w.truncated_composition_in_kernel P (D.z v)) good_point_structure_analytic_rigidity_jet_transfer
  rw [hermitian_trace_form_symmetric (matrix_block_diagonal_support.neg_2 (w.A.res P)) (w.truncated_composition_in_kernel P (D.z v)), hermitian_trace_form_symmetric (matrix_block_diagonal_support.neg_2 (w.A.res P)) good_point_structure_analytic_rigidity_jet_transfer] at h2
  have h4 := cross_inner_product_approx (w.truncated_composition_in_kernel P (D.z v)) (w.truncated_composition_in_kernel P y) (matrix_block_diagonal_support.neg_2 (w.A.res P))
  have h5 := cross_inner_product_approx (D.z v) (matrix_block_diagonal_support.neg_2 w.W) y
  have h2' := (abs_le.1 h2).1
  have h_a4_ne_zero := (abs_le.1 h4).1
  have h_rank_bound := (abs_le.1 h5).1
  have h_one_le_t_pow_2 : e₁ * T + T + 1 ≤ 10 * (e₁ + 3) * T := by nlinarith only [h_e1_nonneg, analytic_approx_3]
  linarith only [h_inner_product_2, h2', h_a4_ne_zero, h_rank_bound, inner_prod_bound_2, hA', h_a_double_prime, hB', h_one_le_t_pow_2]

end additive_combinatorics_sieve.Field.field_galois_approximation
