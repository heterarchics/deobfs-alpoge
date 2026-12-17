module
public import Proofs.zmod_tuple_bijections
public import Proofs.sieve_weight_constructions
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.cone_construction
public import Proofs.sieve_approximation_bounds_8
public import Proofs.convexity_lemma
public import Proofs.finset_projection_bound
public import Proofs.mod_pow_injectivity
public import Proofs.entropy_log_bound
public import Proofs.filter_bound_large_c
public import Proofs.sc_nonneg_monotone_lift
public import Proofs.main_sieve_inequality
public import Proofs.sieve_auxiliary_monotone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace spectral_character_approximation.Filter.sup_norm_shift_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ : Type} [Fintype Γ]

theorem is_implies_top_eq {X : product_finite_type → Γ} {B : partition_block} (hB : B.Is X) : kernel_quotient_path_construction W X = B.top W := by
  unfold kernel_quotient_path_construction partition_block.top
  rw [show Setoid.ker X = B.block_to_move from hB]

theorem scaled_top_cancel (B : partition_block) (θ : ℝ≥0) : θ • B.top W ⊞₂ θ • B.tag_negate W = 0 := by
  rw [← smul_dist_add, op_commutativity, modular_pair_constructions.add_top_eq_zero, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]

theorem cone_parallel_smul {n n' z : W.M.F} (h : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' z) (θ : ℝ≥0) : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (θ • n) (θ • n') z := by
  unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at *
  rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, ← mul_add, h, mul_zero]

theorem relation_preserved_under_target_scaling {n n' z : W.M.F} (h : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' z) (a : ℝ≥0) : valid_params_probabilistic_independence_bounds n n' (a • z) := by
  unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at *
  rw [inner_smul_left_nnreal, inner_smul_left_nnreal, ← mul_add, h, mul_zero]

theorem monotone_in_K_filter_growth_bounds {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : modulus_growth_condition_sieve_constructions K Q) (hK' : 0 ≤ K') (hK : K' ≤ K) :
    modulus_growth_condition_sieve_constructions K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

variable [W.IsDense]

theorem double_shift_identity {X : product_finite_type → Γ} {B : partition_block} (hB : B.Is X) {y : W.M.F} (hy : stabilizer_of_coloring X y) (θ : ℝ≥0) :
    (y ⊞₂ θ • B.tag_negate W) ⊞₂ θ • kernel_quotient_path_construction W X = y := by
  have h_main_implication_2 : B.is_pull_family y := stabilizer_of_coloring.on hy (show B.block_to_move ≤ Setoid.ker X from le_of_eq (show Setoid.ker X = B.block_to_move from hB).symm)
  have h0 : θ • B.top W ⊞₂ θ • B.tag_negate W = 0 := scaled_top_cancel B θ
  have hy' : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (θ • B.top W) (θ • B.tag_negate W) y := cone_parallel_smul (modular_pair_constructions.top_apply_eq h_main_implication_2) θ
  have hn : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (θ • B.top W) (θ • B.tag_negate W) (θ • B.tag_negate W) :=
    relation_preserved_under_target_scaling (cone_parallel_smul (modular_pair_constructions.top_apply_eq (partition_block.top_tree_pullback_submodule (W := W) B).2) θ) θ
  rw [is_implies_top_eq hB, normed_smul_metric_space.valid_params_probabilistic_independence_bounds.associativity_x h0 hy' hn, ← smul_dist_add, modular_pair_constructions.add_top_eq_zero, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, normed_smul_metric_space.op_zero_right]

theorem dist_inequality_after_shift {X : product_finite_type → Γ} {B : partition_block} (hB : B.Is X) {y : W.M.F} (hy : stabilizer_of_coloring X y) (θ : ℝ≥0) :
    dist y (preserves_truncation X (y ⊞₂ θ • B.tag_negate W) ⊞₂ θ • kernel_quotient_path_construction W X) ≤
      dist (y ⊞₂ θ • B.tag_negate W) (preserves_truncation X (y ⊞₂ θ • B.tag_negate W)) := by
  calc dist y (preserves_truncation X (y ⊞₂ θ • B.tag_negate W) ⊞₂ θ • kernel_quotient_path_construction W X)
      = dist ((y ⊞₂ θ • B.tag_negate W) ⊞₂ θ • kernel_quotient_path_construction W X) (preserves_truncation X (y ⊞₂ θ • B.tag_negate W) ⊞₂ θ • kernel_quotient_path_construction W X) := by
        rw [double_shift_identity hB hy θ]
    _ ≤ dist (y ⊞₂ θ • B.tag_negate W) (preserves_truncation X (y ⊞₂ θ • B.tag_negate W)) + dist (θ • kernel_quotient_path_construction W X) (θ • kernel_quotient_path_construction W X) :=
        op_lipschitz _ _ _ _
    _ = _ := by rw [dist_self, add_zero]

theorem entropy_decay_inequality {X : product_finite_type → Γ} (hX : uniform_random_variable X) {B : partition_block} (hB : B.Is X) (y : W.M.F) (θ : ℝ≥0) :
    inner_product_form (preserves_truncation X (y ⊞₂ θ • B.tag_negate W)) (kernel_quotient_path_construction W X) ≤
      -inner_product_form y (B.tag_negate W) - θ * H X +
        Real.sqrt (H X) * dist (y ⊞₂ θ • B.tag_negate W) (preserves_truncation X (y ⊞₂ θ • B.tag_negate W)) := by
  set u := y ⊞₂ θ • B.tag_negate W with hu
  have hF : kernel_quotient_path_construction W X = B.top W := is_implies_top_eq hB
  have log_lead_exists : norm_from_origin (kernel_quotient_path_construction W X) = Real.sqrt (H X) := by
    rw [← norm_sq_W_eq_H (W := W) hX.1, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
  have e0 : B.top W ⊞₂ B.tag_negate W = 0 := by rw [op_commutativity]; exact modular_pair_constructions.add_top_eq_zero B
  have h1 : inner_product_form u (kernel_quotient_path_construction W X) + inner_product_form u (B.tag_negate W) ≤ 0 := by
    have := additive_pairing u (B.top W) (B.tag_negate W)
    rw [e0, inner_zero_right_normed_cone_structure_3, ← hF] at this
    exact this
  have p1 := modular_pair_constructions.top_apply_eq (partition_block.top_tree_pullback_submodule (W := W) B).2
  have p2 := modular_pair_constructions.top_apply_eq (partition_block.top_tree_pullback_submodule (W := W) B).1
  unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at p1 p2
  have d : inner_product_form (B.top W) (B.top W) = H X := by rw [norm_sq_eq_sq_norm, ← hF, norm_sq_W_eq_H hX.1]
  have c : inner_product_form (B.tag_negate W) (B.top W) = inner_product_form (B.top W) (B.tag_negate W) := inner_symm_normed_cone_structure _ _
  have hnn : inner_product_form (B.tag_negate W) (B.tag_negate W) = H X := by linarith
  have h2 : inner_product_form (B.tag_negate W) y + θ * H X ≤ inner_product_form (B.tag_negate W) u := by
    have := additive_pairing (B.tag_negate W) y (θ • B.tag_negate W)
    rw [inner_smul_right_normed_cone_structure, hnn] at this
    exact this
  have h3 : inner_product_form (kernel_quotient_path_construction W X) (preserves_truncation X u) - inner_product_form (kernel_quotient_path_construction W X) u ≤ norm_from_origin (kernel_quotient_path_construction W X) * dist (preserves_truncation X u) u := inner_lipschitz_in_second_arg _ _ _
  rw [inner_symm_normed_cone_structure (kernel_quotient_path_construction W X) (preserves_truncation X u), inner_symm_normed_cone_structure (kernel_quotient_path_construction W X) u, log_lead_exists, dist_comm] at h3
  rw [inner_symm_normed_cone_structure (B.tag_negate W) y, inner_symm_normed_cone_structure (B.tag_negate W) u] at h2
  linarith

end spectral_character_approximation.Filter.sup_norm_shift_bounds

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem main_existence_theorem_sieve_constructions_4 (hH : uniform_nonempty_property) (hR : local_uniqueness_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters),
    filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
      (∑ v, complement_weight v * ∑ i : Fin m,
          entropy_decomposition_determinant.gl_index_type.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              apply_transform v (lift_modular (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * entropy_decomposition_determinant.gl_index_type.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (triangular_number_shifted m : ℝ) * combined_subspace + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) →
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
      Function.Injective (lifted_eval (curried_finset_map E) N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval (curried_finset_map E) N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      matrix_word_data.corner_distance_structure (filter_construction_sieve_constructions_2 (w := w) (curried_finset_map E) N ϖ R)
          (matrix_word_data.perturbed_element_construction ((5 * m : ℕ) : ℝ≥0) id (filter_refinement (curried_finset_map E) N ϖ R)) (zmod_equidistribution_main.sieve_decay_power sc 6) ∧
        ∀ X : product_finite_type → lifted_state (curried_finset_map E) N, uniform_random_variable X →
          inner_product_form ((filter_refinement (w := w) (curried_finset_map E) N ϖ R).Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ≤
            5 * κ * (triangular_number_shifted m : ℝ) * combined_subspace + 15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) +
              zmod_equidistribution_main.sieve_decay_power sc 6 := by
  obtain ⟨box_combined_bound, tower_height_base, hB⟩ := main_sieve_lower_bound hH
  obtain ⟨CP, conditional_weight_function, hP⟩ := main_convexity_lemma hH hR
  obtain ⟨h_cone_exists, nat_seq_to_real_seq, hI⟩ := cone_construction_existence hH (tower_height_base + conditional_weight_function)
  obtain ⟨matrix_growth_condition_closure, mixed_convex_flow, hM⟩ := field_power_bound
  obtain ⟨c₀, hc₀⟩ := large_c_decay_bound.filter_bound_for_large_c CP
  refine ⟨box_combined_bound + CP + h_cone_exists + matrix_growth_condition_closure, tower_height_base + conditional_weight_function + nat_seq_to_real_seq + mixed_convex_flow + c₀ + 1, ?_⟩
  intro w sc g hE ε Θ r κ m N hN ϖ i₀ kl uniform_zero_bound hS E hreg h_sum_elim_comp hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq R hR1 valuation_compat
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_Theta]
  have h_galois_scaling : ∀ C' : ℕ, C' ≤ box_combined_bound + CP + h_cone_exists + matrix_growth_condition_closure → (ϖ : ℝ) * Θ ^ C' ≤ R :=
    fun C' h => le_trans (nnreal_power_monotone ϖ h_defect_lower_bound h) hR1
  set h_max_ord : ℝ := max pairwise_ord_bounded 1 with h_max_bound_2
  have max_bound_def : ∀ x α, |(lifted_eval (curried_finset_map E) N x α : ℝ)| ≤ h_max_ord := fun x α => le_trans (h_lifted_eval_bound x α) (le_max_left _ _)
  have log_bound_23 : Real.log h_max_ord ≤ Θ ^ 2 := by
    rcases le_total pairwise_ord_bounded 1 with h | h
    · rw [h_max_bound_2, max_eq_right h, Real.log_one]; positivity
    · rw [h_max_bound_2, max_eq_left h]; exact h_log_pow_eq
  have h_one_le_max_2 : 1 ≤ h_max_ord := le_max_right _ _
  obtain ⟨sc', g', k, h_k_exists_2, hω, hT, hG, -, -, hn', hβ', h_poly_ineq_6, h_exp_bound_9, main_result_q_submodule_and_formal_series, h_main_result_4, h_k_le_d, h_commutator_mem, h_remaining_33, bound_second, ⟨J⟩⟩ :=
    hI w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega)) h_max_ord h_one_le_max_2 log_bound_23
  have analytic_approx : (1 : ℝ) ≤ sc'.T := by linarith [sc'.sc_T_lower_bound]
  have hTs : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have one_le_exp_beta : 1 ≤ g'.β := le_trans (one_le_pow₀ analytic_approx) h_k_exists_2.beta_T_bounds.2.2.2.1
  have beta_in_t : 1 ≤ g'.β * sc'.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have house_pow_le_pow_house : ∀ a : ℕ, a ≤ tower_height_base + conditional_weight_function → (g'.β * sc'.T) ^ a ≤ (g'.β * sc'.T) ^ (tower_height_base + conditional_weight_function) :=
    fun a h => pow_le_pow_right₀ beta_in_t h
  have modulus_growth_cond : ∀ a : ℕ, a ≤ tower_height_base + conditional_weight_function → modulus_growth_condition_sieve_constructions ((g'.β * sc'.T) ^ a) (fun i => 2 ^ k i) :=
    fun a h => sup_norm_shift_bounds.monotone_in_K_filter_growth_bounds h_main_result_4 (by positivity) (house_pow_le_pow_house a h)
  have h_power_bound_15 : ∀ a : ℕ, a ≤ tower_height_base + conditional_weight_function → ∀ i, h_max_ord * (g'.β * sc'.T) ^ a ≤ (2 : ℝ) ^ k i :=
    fun a h i => le_trans (mul_le_mul_of_nonneg_left (house_pow_le_pow_house a h) (by positivity)) (h_k_le_d i)
  have poly_bound_6 : ∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (conditional_weight_function * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i := fun i =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta_in_t (Nat.mul_le_mul_right _ (by omega)))
      (pow_nonneg sc'.sc_Y_component_nonneg _)) (h_commutator_mem i)
  have hbelow := hB w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega))
    (curried_finset_map E) hinj h_max_ord max_bound_def log_bound_23 R (h_galois_scaling box_combined_bound (by omega)) valuation_compat sc' g' (h_k_exists_2.mono (by omega)) hω hT hG hβ'
    h_poly_ineq_6 h_exp_bound_9 k (modulus_growth_cond tower_height_base (by omega)) h_remaining_33 (h_power_bound_15 tower_height_base (by omega)) main_result_q_submodule_and_formal_series J
  have coeff_in_filter_shifted := hP w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega))
    (curried_finset_map E) hinj h_max_ord max_bound_def log_bound_23 R (h_galois_scaling CP (by omega)) valuation_compat sc' g' hn' (h_k_exists_2.mono (by omega)) hω hT hG hβ'
    h_poly_ineq_6 h_exp_bound_9 k (modulus_growth_cond conditional_weight_function (by omega)) h_remaining_33 (h_power_bound_15 conditional_weight_function (by omega)) main_result_q_submodule_and_formal_series poly_bound_6 bound_second J _ hbelow
  have mul_bound : 2 * h_max_ord < (2 : ℝ) ^ sc'.n := by
    have h_pow_le_pow_48 : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ hTs
    have : 2 * h_max_ord < 4 * h_max_ord * sc.T ^ 20 := by nlinarith
    exact lt_of_lt_of_le this hn'
  have hι := mod_pow_two_injectivity.injective_mod_pow_two (n := sc'.n) hinj max_bound_def mul_bound
  have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc' 5 = zmod_equidistribution_main.sieve_decay_power sc 5 := by unfold zmod_equidistribution_main.sieve_decay_power; rw [hT]
  obtain ⟨pow_add_split, h_frac_bound⟩ := hc₀ _ (by omega) sc Θ hS.hundred_le_Theta hS.theta_power_le_threshold
  have hθ : ((5 * m : ℕ) : ℝ≥0) = 5 * (m : ℝ≥0) := by push_cast; ring
  have key : ∀ X : product_finite_type → lifted_state (curried_finset_map E) N, uniform_random_variable X → ∃ B : partition_block, B.Is X ∧
      (filter_refinement (w := w) (curried_finset_map E) N ϖ R).Y X =
        preserves_truncation X ((filter_construction_sieve_constructions_2 (w := w) (curried_finset_map E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) ∧
      dist ((filter_construction_sieve_constructions_2 (w := w) (curried_finset_map E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)
        (preserves_truncation X ((filter_construction_sieve_constructions_2 (w := w) (curried_finset_map E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)) ≤
        4 * (20 * zmod_equidistribution_main.sieve_decay_power sc 5 + Θ ^ CP * sc.T ^ (-(1 / 81 : ℝ))) := by
    intro X hX
    obtain ⟨B, hBX, hd⟩ := finset_distance_bound.exists_bounding_finset (w := w) hι coeff_in_filter_shifted X hX
    rw [h_sum_bound_3] at hd
    exact ⟨B, hBX, eq_G_minus hBX ((filter_construction_sieve_constructions_2 (w := w) (curried_finset_map E) N ϖ R).fix X hX) _, hd⟩
  refine ⟨fun X hX => ?_, fun X hX => ?_⟩
  · obtain ⟨B, hBX, h_k_g_snd, hd⟩ := key X hX
    show dist ((filter_construction_sieve_constructions_2 (w := w) (curried_finset_map E) N ϖ R).Y X)
      ((filter_refinement (w := w) (curried_finset_map E) N ϖ R).Y X ⊞₂ ((5 * m : ℕ) : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ≤ zmod_equidistribution_main.sieve_decay_power sc 6
    rw [hθ, h_k_g_snd]
    exact le_trans (sup_norm_shift_bounds.dist_inequality_after_shift hBX ((filter_construction_sieve_constructions_2 (w := w) (curried_finset_map E) N ϖ R).fix X hX) _)
      (hd.trans pow_add_split)
  · obtain ⟨B, hBX, h_k_g_snd, hd⟩ := key X hX
    rw [h_k_g_snd]
    have h1 := sup_norm_shift_bounds.entropy_decay_inequality hX hBX ((filter_construction_sieve_constructions_2 (w := w) (curried_finset_map E) N ϖ R).Y X) (5 * m : ℝ≥0)
    have h2 := hM w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega)) E hreg h_sum_elim_comp
      R (h_galois_scaling matrix_growth_condition_closure (by omega)) valuation_compat X hX B hBX
    have h_alg_indep_apply : 0 ≤ H X := entropy_nonneg_of_random_variable X
    have h_continuous_on_3 : H X ≤ κ * (m + 1) * Real.log (3 * h_max_ord) := injective_evaluation_entropy_bound.entropy_log_bound_injective_evaluation_entropy_bound hinj h_one_le_max_2 max_bound_def X hX
    have h_constants_bound : Real.log (3 * h_max_ord) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hκ : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_3
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
    have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
    have log_le_log_height : 0 ≤ Real.log (3 * h_max_ord) := Real.log_nonneg (by linarith)
    have h_finite_size : H X ≤ (2 * Θ ^ 2) ^ 2 := by
      have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hκ (by linarith) (by positivity) (by positivity)
      have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * h_max_ord) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
        mul_le_mul e1 h_constants_bound log_le_log_height (by positivity)
      nlinarith
    have hsq : Real.sqrt (H X) ≤ 2 * Θ ^ 2 := by
      rw [show 2 * Θ ^ 2 = Real.sqrt ((2 * Θ ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt h_finite_size
    have h3 := h_frac_bound (Real.sqrt (H X)) (Real.sqrt_nonneg _) hsq
    have h4 := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg (H X))
    push_cast at h1
    linarith

end spectral_character_approximation.Filter
