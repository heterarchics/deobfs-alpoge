module

public import Proofs.lipschitz_sieve_bounds
public import Proofs.cone_construction_error_bound
public import Proofs.upper_triangular_shear
import Proofs.cone_stabilizer_decomposition
import Proofs.approximation_radius
import Proofs.rational_approximation_predicate
import Proofs.prime_integral_sieve
import Proofs.cone_module_rational_approx
import Proofs.cone_module_approximation
import Proofs.weighted_prime_exception
import Proofs.rational_approximation
import Proofs.row_update_independence
import Proofs.ball_truncation_lattice
import Proofs.finset_sum_pair_ops

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.tower_evaluation_and_smoothed_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

private theorem eval_at_tower_level_commutes (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (matrix_block_diagonal_support : partition_block) :
    w.A.field_map P (matrix_block_diagonal_support.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) = matrix_block_diagonal_support.neg_2 (w.A.res P) := by
  unfold partition_block.neg_2 indexed_module_construction
  rw [projection_commutes_with_smul_probabilistic_independence_bounds_3, matroid_structure_entropy_decomposition_determinant_3.res_map_compatibility _ _ (top_level_finset_satisfies_property _)]

private theorem core_eval_at_tower_level (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (matrix_block_diagonal_support : partition_block) :
    (w.core P).core_morphism_map (matrix_block_diagonal_support.neg_2 (w.core P).W') = matrix_block_diagonal_support.neg_2 (w.A.res P) := by
  unfold partition_block.neg_2 indexed_module_construction
  rw [Core.map_preserves_group_smul]
  congr 1
  exact (w.core P).F _ (top_level_finset_satisfies_property _)

variable (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {n : ℕ} {T poly_bounded_at lo hi h_lo_nonneg τ tau_val ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → saturation_set → ℤ) (c : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k)

private theorem height_scaling_bound {A : matroid_structure_entropy_decomposition_determinant_3} {y : A.M.F} {r : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y r) {m : ℕ} (hm : 1 ≤ m) {S : ℝ}
    (hS : (r : ℝ) ≤ S) : step_function_is_staircase y (1 / (m : ℝ)) S := by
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

private theorem shifted_family_is_smooth {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m]
    {E : σ → saturation_set → ZMod m} (hE : proper_analytic_action_data fun o α => E α o) {i j' : σ} (hij : i ≠ j') (s : ZMod m) :
    proper_analytic_action_data fun o α => update_add_multiple_additive_combinatorics_sieve E i j' s α o := by
  have h := entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb.independence_add_right hE hij (isUnit_one (M := ZMod m)) s
  simpa only [update_add_multiple_additive_combinatorics_sieve, one_mul] using h

private theorem eval_top_equals_tower_top {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (matrix_block_diagonal_support : partition_block) :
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

private theorem split_sum_over_option_sum {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) :
    sum_additive_combinatorics_sieve_3 n b = sum_additive_combinatorics_sieve_3 n (fun b' : σ₁ => b (some (.inr b'))) + (single_weight_integral_sum n (b none) +
      sum_additive_combinatorics_sieve_3 n (fun a : σ₀ => b (some (.inl a)))) := by
  unfold sum_additive_combinatorics_sieve_3
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  ring

private theorem numeric_bound_8S_delta {X S height_bound_condition_valuation_equivalence_asymptotics T Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (analytic_approx_3 : 1 ≤ T)
    (hΛ : X ^ 80 ≤ Λ) (h_second_component_17 : height_bound_condition_valuation_equivalence_asymptotics ≤ 3 * 10 ^ 9 * X ^ 7) : 8 * S * height_bound_condition_valuation_equivalence_asymptotics ≤ T * Λ := by
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have h1 : 8 * S * height_bound_condition_valuation_equivalence_asymptotics ≤ 8 * S * (3 * 10 ^ 9 * X ^ 7) := mul_le_mul_of_nonneg_left h_second_component_17 (by positivity)
  have h2 : 8 * S * (3 * 10 ^ 9 * X ^ 7) = 48 * 10 ^ 11 * X ^ 10 := by rw [hS]; ring
  have h3 : (48 * 10 ^ 11 : ℝ) ≤ X ^ 70 := by
    have : (100 : ℝ) ^ 70 ≤ X ^ 70 := pow_le_pow_left₀ (by norm_num) hX 70
    linarith only [this, show (48 * 10 ^ 11 : ℝ) ≤ 100 ^ 70 by norm_num]
  have h4 : 48 * 10 ^ 11 * X ^ 10 ≤ X ^ 80 := by
    have : X ^ 80 = X ^ 70 * X ^ 10 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have h_norm_nonzero : 0 ≤ Λ := le_trans (by positivity) hΛ
  have h5 : Λ ≤ T * Λ := le_mul_of_one_le_left h_norm_nonzero analytic_approx_3
  linarith only [h1, h2, h4, hΛ, h5]

private theorem numeric_bound_log_sum {X S B T h_structure dyadic_divisibility m : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (hDz : h_structure ≤ B) (h_d_eq_eval : dyadic_divisibility ≤ 2000 * (T + 1)) (hm1 : 1 ≤ m) (hm : m ≤ 17 * X) :
    h_structure + dyadic_divisibility + 2000 * S * Real.log (2 * S / (1 / m)) ≤ 3 * 10 ^ 9 * X ^ 7 := by
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hm0 : 0 < m := by linarith only [hm1]
  have nonvanishing_log_representation : Real.log (2 * S / (1 / m)) ≤ 2 * S * m := by
    have : 2 * S / (1 / m) = 2 * S * m := by field_simp
    rw [this]; exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only)
  have h1 : 2000 * S * Real.log (2 * S / (1 / m)) ≤ 2000 * S * (2 * S * (17 * X)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact nonvanishing_log_representation.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have h2 : 2000 * S * (2 * S * (17 * X)) = 2720 * 10 ^ 6 * X ^ 7 := by rw [hS]; ring
  have hX1 : X ≤ X ^ 7 := by
    have : (1 : ℝ) ≤ X ^ 6 := one_le_pow₀ (by linarith only [hX])
    calc X = X * 1 := by ring
      _ ≤ X * X ^ 6 := mul_le_mul_of_nonneg_left this h_log_height_nonneg_3
      _ = X ^ 7 := by ring
  have h_iterate_le_3 : (1 : ℝ) ≤ X ^ 7 := one_le_pow₀ (by linarith only [hX])
  linarith only [h1, h2, hX1, h_iterate_le_3, hDz, h_d_eq_eval, hB, hT]

theorem main_lower_bound_theorem_tower_evaluation_and_smoothed_bounds (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, decreasing_truncated_sequence_prop n (b α))
    (homogeneous_approx_bound : 100 ≤ poly_bounded_at) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ poly_bounded_at) (he₁ : e₁ ≤ poly_bounded_at)
    (approx_bound : poly_bounded_at ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_lo_nonneg)
    (prime_lower_bound : ∀ P ∈ ω.S, h_lo_nonneg ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (sieve_nonzero_cond : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ poly_bounded_at) (hV : ∀ α, Loc (V α))
    (evasion_condition : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V)
    (hτ : 0 ≤ τ) (tau_le_bound : τ ≤ tau_val) (h_bound_11 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * tau_val ≤ 1 / 2)
    (hc : Function.Injective c) (nonvanishing_log_representation : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (injective_mod_p : ω.weight_exception_sum_bound ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = foldr_update (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.finite_step_range_condition (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (almost_every : ∀ v, ω.weight_exception_sum_bound ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V →
      dist (w.A.field_map P (D.z v)) (w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    ∀ matrix_block_diagonal_support : partition_block, p_adic_norm_formula (matrix_block_diagonal_support.top w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 ≤ 3 * T → ∀ v,
      -(sum_additive_combinatorics_sieve_3 n (fun b' : σ₁ => b (some (.inr b'))) + (single_weight_integral_sum n (b none) +
        sum_additive_combinatorics_sieve_3 n (fun a : σ₀ => b (some (.inl a))))) - 10 * (e₁ + 3) * T ≤
        fin_sum_inclusion (D.z v) (matrix_block_diagonal_support.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) := by
  intro matrix_block_diagonal_support htop v
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith only [hT]
  have k_at_least_three : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have eps_le_tenth : ε ≤ 1 / 10 := by
    by_cases hε0 : ε ≤ 0
    · linarith only [hε0]
    · replace hε0 := not_le.1 hε0
      have h5 : (5 : ℝ) * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [k_at_least_three]) hε0.le
      linarith only [h5, hε]
  have const_coeff_one : 1 ≤ poly_bounded_at := by linarith only [homogeneous_approx_bound]
  have hR1 : 1 ≤ R := by linarith only [approx_bound, show 0 ≤ poly_bounded_at ^ 2 * T ^ 2 by positivity]
  have hnN : p_adic_norm_formula (matrix_block_diagonal_support.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) = p_adic_norm_formula (matrix_block_diagonal_support.top w.A.toadmissible_structure_entropy_decomposition_determinant) := eval_top_equals_tower_top _ matrix_block_diagonal_support
  have norm_nonneg_inst : 0 ≤ p_adic_norm_formula (matrix_block_diagonal_support.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) := norm_nonneg_normed_cone_structure_3 _
  have norm_sq_le_t : p_adic_norm_formula (matrix_block_diagonal_support.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 ≤ 3 * T := by rw [hnN]; exact htop
  have h_norm_le_t_2 : p_adic_norm_formula (matrix_block_diagonal_support.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) ≤ T := by
    have h_bound_51 : 3 * T ≤ T ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by linarith only [hT])
    exact (pow_le_pow_iff_left₀ norm_nonneg_inst (by linarith only [hT]) two_ne_zero).1 (norm_sq_le_t.trans h_bound_51)
  have h_one_le_6 : 1 ≤ poly_bounded_at * T := by nlinarith only [const_coeff_one, analytic_approx_3]
  have approx_times_t_le_r : poly_bounded_at * T ≤ R := by
    have : poly_bounded_at * T ≤ (poly_bounded_at * T) ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith only [h_one_le_6]) h_one_le_6
    linarith only [this, approx_bound, show (poly_bounded_at * T) ^ 2 = poly_bounded_at ^ 2 * T ^ 2 by ring]
  have h_coord_2 : p_adic_norm_formula (D.z v) ≤ 2 * R := by
    obtain ⟨P₀, h_prime_weight_2, hP₀⟩ := prime_weight_structure.weight_exception_sum_bound.exists ω (almost_every v) (lt_of_le_of_lt eps_le_tenth (by norm_num))
    obtain ⟨E₀, h_disjoint_surj_3⟩ := evasion_condition P₀ h_prime_weight_2
    have h7 := ω.prime_lower_bound_2 P₀ h_prime_weight_2
    have hd := hP₀ E₀ h_disjoint_surj_3
    have hU := shifted_family_is_smooth h_disjoint_surj_3.1 (Option.some_ne_none (Sum.inr j)).symm ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n))
    have hnl := w.cone_norm_bound P₀ h7 hb (ϱ := poly_bounded_at.toNNReal)
      (fun α μ _ => by simpa using Real.toNNReal_le_toNNReal (b_le_approximation α 0 μ)) hU
    have hsq : Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log P₀) ≤ T := by
      have h_last_bound_4 : 0 ≤ (n : ℝ) * Real.log P₀ :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P₀.2.one_lt.le))
      have H_product_rule : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log P₀ ≤ T * T := by
        rw [mul_assoc]
        exact mul_le_mul hcard (hn P₀ h_prime_weight_2) h_last_bound_4 (by linarith only [hT])
      calc Real.sqrt _ ≤ Real.sqrt (T * T) := Real.sqrt_le_sqrt H_product_rule
        _ = T := Real.sqrt_mul_self (by linarith only [hT])
    have h_finite_set_2 : ((poly_bounded_at.toNNReal : ℝ≥0) : ℝ) = poly_bounded_at := Real.coe_toNNReal _ (by linarith only [const_coeff_one])
    rw [h_finite_set_2] at hnl
    have norm_from_origin_bound : p_adic_norm_formula (w.cone_module_from_family P₀ n b (update_add_multiple_additive_combinatorics_sieve E₀ none (some (.inr j)) ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n)))) ≤ poly_bounded_at * T :=
      hnl.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [const_coeff_one]))
    have distance_triangle_ineq : p_adic_norm_formula (w.A.field_map P₀ (D.z v)) ≤ e₁ + poly_bounded_at * T := by
      generalize w.cone_module_from_family P₀ n b (update_add_multiple_additive_combinatorics_sieve E₀ none (some (.inr j)) ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n))) = L
        at hd norm_from_origin_bound
      have h1 := dist_triangle (w.A.field_map P₀ (D.z v)) L 0
      have e1 : p_adic_norm_formula (w.A.field_map P₀ (D.z v)) = dist (w.A.field_map P₀ (D.z v)) 0 := rfl
      have e2 : p_adic_norm_formula L = dist L 0 := rfl
      rw [e1]
      linarith only [h1, hd, norm_from_origin_bound, e2]
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4] at distance_triangle_ineq
    linarith only [distance_triangle_ineq, he₁, const_coeff_one, analytic_approx_3, approx_times_t_le_r, show poly_bounded_at ≤ poly_bounded_at * T from le_mul_of_one_le_right (by linarith only [const_coeff_one]) analytic_approx_3]
  set X : ℝ := R + B + T + 100 with h_ratio_quantity_eq
  have hB0 : 0 ≤ B := le_trans (w.d.D_nonneg_witness_weighted_valuation (hfin v)) (hD v)
  have h_lower_bound_19 : 100 ≤ X := by linarith only [h_ratio_quantity_eq, hR1, hB0, hT]
  have h_log_height_nonneg_3 : 0 < X := by linarith only [h_lower_bound_19]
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
  have h_x_cubed_le : X ≤ X ^ 3 := by
    have : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ (by linarith only [h_lower_bound_19])
    nlinarith only [this, h_log_height_nonneg_3]
  have lt_max_right := bracket_predicate_bound w matrix_block_diagonal_support analytic_approx_3 he'0 h_e_prime h_norm_le_t_2
  obtain ⟨y, successor_x, monomial_degree_lt, h_d_eq_eval, hdy, -⟩ := w.exists_nearby_approximation lt_max_right h_delta_nonneg_3
  have hyS : 10 * T ^ 2 / e' + 2 * δ ≤ S := by
    have h1 : 10 * T ^ 2 / e' = 160 * X * T ^ 2 := by rw [h_e_prime_2]; field_simp; ring
    have mul_support_subset : T ≤ X := by linarith only [h_ratio_quantity_eq, hR1, hB0]
    have h2 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) mul_support_subset 2
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [h_lower_bound_19])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [h_lower_bound_19])
    rw [h1, h_s_def_3]
    nlinarith only [h2, h3, h4, h_log_height_nonneg_3]
  have h_staircase_step : step_function_is_staircase y δ S := approximation_radius_monotone monomial_degree_lt hyS
  have h_convolution_2 : step_function_is_staircase (D.z v) δ S := by
    rw [h_det_eq_11]
    refine height_scaling_bound (D.int v) hm1 ?_
    linarith only [hR v, h_ratio_quantity_eq, hB0, hT, h_x_cubed_le, h_s_def_3]
  have h_delta_le_s : δ ≤ S := by
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [h_lower_bound_19])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [h_lower_bound_19])
    linarith only [h3, h4, h_s_def_3]
  obtain ⟨-, h_det_eq_t, -⟩ := w.sum_approximation_bounds h_delta_nonneg_3 h_delta_le_s (hfin v) successor_x h_convolution_2 h_staircase_step
  set height_bound_condition_valuation_equivalence_asymptotics : ℝ := w.d.D (D.z v) + w.d.D y + 2000 * S * Real.log (2 * S / δ) with h_renamed_form
  have hK0 : 0 < T / (4 * S) := by positivity
  have main_conjunction_third_group_holds := ω.from_weighted_log_bound (fun P => w.A.vec_single_of_vanishing P (D.z v) y) (fun P => matroid_structure_entropy_decomposition_determinant_3.nonneg_three_step_matrix_construction_2 P _ _) hK0 (h_det_eq_t ω.S)
  have h_second_component_17 : height_bound_condition_valuation_equivalence_asymptotics ≤ 3 * 10 ^ 9 * X ^ 7 := by
    have mul_support_subset : T ≤ X := by linarith only [h_ratio_quantity_eq, hR1, hB0]
    have hBX : B ≤ X := by linarith only [h_ratio_quantity_eq, hR1, hT]
    have := numeric_bound_log_sum (m := (m : ℝ)) h_lower_bound_19 h_s_def_3 hBX mul_support_subset (hD v) h_d_eq_eval (by exact_mod_cast hm1) index_mul_le
    exact this
  have h_log_bound_43 : X ^ 80 ≤ ω.Λ := by
    refine le_trans (pow_le_pow_left₀ h_log_height_nonneg_3.le ?_ 80) hΛ
    nlinarith only [h_log_height_nonneg_3, k_at_least_three]
  have z_sub_x_ne_zero := numeric_bound_8S_delta h_lower_bound_19 h_s_def_3 analytic_approx_3 h_log_bound_43 h_second_component_17
  have h_log_cubed_eq_3 : height_bound_condition_valuation_equivalence_asymptotics / (T / (4 * S) * ω.Λ) ≤ 1 / 2 := by
    have h_norm_nonzero : 0 < ω.Λ := ω.h_lambda_positive
    have h_compact : 0 < T / (4 * S) * ω.Λ := by positivity
    rw [div_le_iff₀ h_compact]
    have e : 1 / 2 * (T / (4 * S) * ω.Λ) = T * ω.Λ / (8 * S) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith only [z_sub_x_ne_zero, show height_bound_condition_valuation_equivalence_asymptotics * (8 * S) = 8 * S * height_bound_condition_valuation_equivalence_asymptotics by ring]
  obtain ⟨P, h_weighted_homog_sum, h_prime_weight, map_vec_eq_sum⟩ := prime_weight_structure.weight_exception_sum_bound.exists ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod ω (almost_every v) main_conjunction_third_group_holds) (by linarith only [h_log_cubed_eq_3, eps_le_tenth])
  obtain ⟨E, hE⟩ := evasion_condition P h_weighted_homog_sum
  have h7 := ω.prime_lower_bound_2 P h_weighted_homog_sum
  have hd := h_prime_weight E hE
  have h_e1_nonneg : 0 ≤ e₁ := le_trans dist_nonneg hd
  have hU := shifted_family_is_smooth hE.1 (Option.some_ne_none (Sum.inr j)).symm ((c v : ℤ) : ZMod ((P : ℕ) ^ n))
  have hneg := Cone.cone_lower_bound_cone_evaluation_decomposition_3 (w.sys P h7) hb hU matrix_block_diagonal_support
  have top_val_eq : ∑ α, Cone.lift_sum_formula P n (b α) = sum_additive_combinatorics_sieve_3 n b := by
    have := (eq_under_support_additive_combinatorics_sieve_2 w.implies_cohomological_bound_hypotheses_3 b hb (fun α m μ h =>
      ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (prime_lower_bound P h_weighted_homog_sum)⟩)).2
    exact this
  have h_inner_product_2 : fin_sum_inclusion (w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) ((c v : ℤ) : ZMod ((P : ℕ) ^ n))))
      (matrix_block_diagonal_support.neg_2 (w.A.res P)) ≥ -sum_additive_combinatorics_sieve_3 n b := by
    rw [w.unfold_core P h7, ← core_eval_at_tower_level w P matrix_block_diagonal_support, ((w.core P).embedding_preserves_gram_and_norm _ _).1, ← top_val_eq]
    exact hneg
  generalize w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) ((c v : ℤ) : ZMod ((P : ℕ) ^ n))) = L at hd h_inner_product_2
  have h_n_le_np : p_adic_norm_formula (matrix_block_diagonal_support.neg_2 (w.A.res P)) = p_adic_norm_formula (matrix_block_diagonal_support.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) := by
    rw [← eval_at_tower_level_commutes, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
  have hnz : p_adic_norm_formula (w.A.field_map P (D.z v)) = p_adic_norm_formula (D.z v) := matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 _ _
  have h2 := cross_inner_product_approx (matrix_block_diagonal_support.neg_2 (w.A.res P)) (w.A.field_map P (D.z v)) L
  have h3 := (entropy_structure.projection_distance_and_join_bound w.d h_delta_nonneg_3 (hfin v) successor_x h_convolution_2 h_staircase_step P).2
  have h4 := cross_inner_product_approx (w.A.field_map P (D.z v)) (w.A.field_map P y) (matrix_block_diagonal_support.neg_2 (w.A.res P))
  have h5 := cross_inner_product_approx (D.z v) (matrix_block_diagonal_support.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) y
  have hdr : dist (w.A.field_map P y) (matrix_block_diagonal_support.neg_2 (w.A.res P)) ≤ dist y (matrix_block_diagonal_support.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) := by
    rw [← eval_at_tower_level_commutes]; exact w.dist_nonexpanding_under P _ _
  have hdist : dist y (matrix_block_diagonal_support.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) ≤ 3 / (16 * X) := by
    have : 3 / (16 * X) = 1 / (16 * X) + 2 * (1 / (16 * X)) := by ring
    rw [this]; linarith only [hdy, hδ1, h_e_prime_2]
  have h_weight_eq_2 : p_adic_norm_formula (D.z v) ≤ 2 * X := by linarith only [h_coord_2, h_ratio_quantity_eq, hB0, hT]
  have hA : p_adic_norm_formula (D.z v) * dist y (matrix_block_diagonal_support.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) ≤ 3 / 8 := by
    have := mul_le_mul h_weight_eq_2 hdist dist_nonneg (by linarith only [h_log_height_nonneg_3])
    have e : 2 * X * (3 / (16 * X)) = 3 / 8 := by field_simp; ring
    linarith only [this, e]
  have hB : e₁ * p_adic_norm_formula (matrix_block_diagonal_support.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) ≤ e₁ * T := mul_le_mul_of_nonneg_left h_norm_le_t_2 h_e1_nonneg
  have hC : 4 * S * w.A.vec_single_of_vanishing P (D.z v) y < T := by
    have hS0 : 0 < 4 * S := by positivity
    have := (lt_div_iff₀ hS0).1 (by simpa [mul_comm] using map_vec_eq_sum)
    linarith only [this, show w.A.vec_single_of_vanishing P (D.z v) y * (4 * S) = 4 * S * w.A.vec_single_of_vanishing P (D.z v) y by ring]
  have hD1 : dist (w.A.field_map P (D.z v)) L ≤ e₁ := hd
  have hB' : p_adic_norm_formula (matrix_block_diagonal_support.neg_2 (w.A.res P)) * dist (w.A.field_map P (D.z v)) L ≤ e₁ * p_adic_norm_formula (matrix_block_diagonal_support.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) := by
    rw [h_n_le_np, mul_comm]; exact mul_le_mul_of_nonneg_right hD1 norm_nonneg_inst
  have hA' : p_adic_norm_formula (w.A.field_map P (D.z v)) * dist (w.A.field_map P y) (matrix_block_diagonal_support.neg_2 (w.A.res P)) ≤ 3 / 8 := by
    rw [hnz]; exact (mul_le_mul_of_nonneg_left hdr (norm_nonneg_normed_cone_structure_3 _)).trans hA
  have h_a_double_prime : p_adic_norm_formula (D.z v) * dist (matrix_block_diagonal_support.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) y ≤ 3 / 8 := by rw [dist_comm]; exact hA
  rw [hermitian_trace_form_symmetric (matrix_block_diagonal_support.neg_2 (w.A.res P)) (w.A.field_map P (D.z v)), hermitian_trace_form_symmetric (matrix_block_diagonal_support.neg_2 (w.A.res P)) L] at h2
  rw [← split_sum_over_option_sum]
  have h2' := (abs_le.1 h2).1
  have h_a4_ne_zero := (abs_le.1 h4).1
  have h_rank_bound := (abs_le.1 h5).1
  have h_one_le_t_pow_2 : e₁ * T + T + 1 ≤ 10 * (e₁ + 3) * T := by nlinarith only [h_e1_nonneg, analytic_approx_3]
  linarith only [h_inner_product_2, h2', h3, h_a4_ne_zero, h_rank_bound, hA', h_a_double_prime, hB, hB', hC, h_one_le_t_pow_2]

end additive_combinatorics_sieve.tower_evaluation_and_smoothed_bounds
