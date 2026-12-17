module

public import Proofs.automorphism_energy
import Proofs.ratio_triangle_projection
import Proofs.rational_approx_covering

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L}

private theorem quadratic_form_approximation_error {a a' b b' D polynomial_approximation_and_separation Dc α γ M : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (h_nonneg_deriv : 0 ≤ polynomial_approximation_and_separation) (hdc_2 : 0 ≤ Dc) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hab : |a - b| ≤ α) (hab' : |a' - b'| ≤ α)
    (h1 : polynomial_approximation_and_separation ≤ D) (h2 : D ≤ polynomial_approximation_and_separation + γ) (h3 : |polynomial_approximation_and_separation - Dc| ≤ 2 * α) (hM : a ≤ M) (hM' : a' ≤ M) (norm_quotient_ge_one : polynomial_approximation_and_separation ≤ a + a') :
    |(a ^ 2 + a' ^ 2 - D ^ 2) / 2 - (b ^ 2 + b' ^ 2 - Dc ^ 2) / 2| ≤ (α + γ) * (10 * M + 10 * α + 10 * γ) := by
  obtain ⟨h_embedding_prop_2, cast_nat_mul⟩ := abs_le.mp hab
  obtain ⟨h_abs_lower, h_abs_le_6⟩ := abs_le.mp hab'
  obtain ⟨h31, h32⟩ := abs_le.mp h3
  have omega1_relation : 0 ≤ M := le_trans ha hM
  have e1 : |a ^ 2 - b ^ 2| ≤ α * (2 * M + α) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + b)]
    exact mul_le_mul hab (by linarith) (by linarith) hα
  have e2 : |a' ^ 2 - b' ^ 2| ≤ α * (2 * M + α) := by
    rw [show a' ^ 2 - b' ^ 2 = (a' - b') * (a' + b') by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ a' + b')]
    exact mul_le_mul hab' (by linarith) (by linarith) hα
  have eval_rename_sum_inr_eq_aeval_map : |D ^ 2 - Dc ^ 2| ≤ (2 * α + γ) * (4 * M + 2 * α + γ) := by
    rw [show D ^ 2 - Dc ^ 2 = (D - Dc) * (D + Dc) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ D + Dc)]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨h_block_one, h_off_diag_zero_2⟩ := abs_le.mp e1
  obtain ⟨frame_e2_minus_e1_nonzero_frame_lambda_nonzero_and_j_invariant, block_two_two_one⟩ := abs_le.mp e2
  obtain ⟨h_delta_pow_succ, h_abs_le_10⟩ := abs_le.mp eval_rename_sum_inr_eq_aeval_map
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hα omega1_relation, mul_nonneg hα hα, mul_nonneg hα hγ, mul_nonneg hγ omega1_relation,
    mul_nonneg hγ hγ]

private theorem scaled_lattice_point_properties (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (sd : sieve_parameter_context) {Δ : Type} {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hH : H Z ≤ sd.T ^ 2) {s : ℝ≥0} (hs : s ≤ 1) :
    (s • kernel_quotient_path_construction w.W Z).step_mean = 0 ∧
      w.approximation_sequence (s • kernel_quotient_path_construction w.W Z) (10 * (sd.T / sd.e)) (w.supported_by_K_only * (sd.T + 1)) (sd.e * sd.T) ∧
      norm_from_origin (s • kernel_quotient_path_construction w.W Z) ≤ sd.T := by
  have he := sd.chain_edge_lengths_positive
  have hT : 100 ≤ sd.T := sd.sc_T_lower_bound
  have h_ramification_tower : sd.e ≤ 1 / sd.T := sd.linear_log_cubic_bound
  have e_over_t_le_one : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at h_ramification_tower; linarith
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have hA := additive_combinatorics_sieve.Field.field_galois_approximation.local_field_predicate_bound w one_point_weighted_sum_probabilistic_independence_bounds (N := sd.T) (e := sd.e * sd.T) (by linarith) (mul_pos he (by linarith)) e_over_t_le_one hH
  have hR : 10 * sd.T ^ 2 / (sd.e * sd.T) = 10 * (sd.T / sd.e) := by
    have he0 : sd.e ≠ 0 := he.ne'
    have valuation_subring_integral : sd.T ≠ 0 := by linarith
    field_simp
  rw [hR] at hA
  have supported_by_k_3 : 0 ≤ w.supported_by_K_only := le_trans (Nat.cast_nonneg _) w.card_D_le_bound
  have hsA := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_sequence.smul w hA s
  have hF0 : (kernel_quotient_path_construction w.W Z).step_mean = 0 := (w.W.F_d_vanishes (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds)).1
  have hn : norm_from_origin (kernel_quotient_path_construction w.W Z) ≤ sd.T := by
    have h2 := norm_sq_W_eq_H (W := w.W) one_point_weighted_sum_probabilistic_independence_bounds
    have h0 := norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction w.W Z)
    nlinarith
  refine ⟨by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hF0, mul_zero], ?_, ?_⟩
  · refine additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w hsA ?_ ?_ ?_
    · exact mul_le_of_le_one_left (by have := div_pos (by linarith : (0 : ℝ) < sd.T) he; linarith) hs'
    · exact mul_le_of_le_one_left (mul_nonneg supported_by_k_3 (by linarith)) hs'
    · exact mul_le_of_le_one_left (mul_nonneg he.le (by linarith)) hs'
  · rw [norm_smul_nnreal]
    calc (s : ℝ) * norm_from_origin (kernel_quotient_path_construction w.W Z) ≤ 1 * sd.T := mul_le_mul hs' hn (norm_nonneg_normed_cone_structure_3 _) (by norm_num)
      _ = sd.T := one_mul _

private theorem polynomial_inequality_for_error_terms {e T N : ℝ} (he : 0 < e) (hT : 100 ≤ T) (e_over_t_le_one : e * T ≤ 1) (valuation_bound_submodule_2 : 0 ≤ N) :
    (4 * e + 2 * (e * T) + (5 * e + 4 * (e * T))) *
      (10 * (N + T) + 10 * (4 * e + 2 * (e * T)) + 10 * (5 * e + 4 * (e * T))) ≤ e * T ^ 3 * (N + 1) := by
  have h_ratio_nonneg_3 : 0 ≤ e * T := mul_nonneg he.le (by linarith)
  have hαγ : 4 * e + 2 * (e * T) + (5 * e + 4 * (e * T)) ≤ 7 * (e * T) := by
    have : 9 * e ≤ e * T := by nlinarith
    linarith
  have he1 : 100 * e ≤ 1 := by nlinarith
  have h_degree_le_n : N ≤ T * N := by nlinarith
  have t_n_nonneg : 0 ≤ T * N := mul_nonneg (by linarith) valuation_bound_submodule_2
  have hM : 10 * (N + T) + 10 * (4 * e + 2 * (e * T)) + 10 * (5 * e + 4 * (e * T)) ≤ 11 * T * (N + 1) := by
    have : 11 * T * (N + 1) = 11 * (T * N) + 11 * T := by ring
    rw [this]
    linarith
  have hq : 0 ≤ e * T ^ 2 * (N + 1) := mul_nonneg (mul_nonneg he.le (sq_nonneg _)) (by linarith)
  calc _ ≤ 7 * (e * T) * (11 * T * (N + 1)) := mul_le_mul hαγ hM (by linarith) (by linarith)
    _ = 77 * (e * T ^ 2 * (N + 1)) := by ring
    _ ≤ T * (e * T ^ 2 * (N + 1)) := mul_le_mul_of_nonneg_right (by linarith) hq
    _ = e * T ^ 3 * (N + 1) := by ring

private theorem triangle_inequality_five_steps {X : Type} [PseudoMetricSpace X] (p₁ p₂ p₃ p₄ p₅ p₆ : X) :
    dist p₁ p₆ ≤ dist p₁ p₂ + dist p₂ p₃ + dist p₃ p₄ + dist p₄ p₅ + dist p₅ p₆ := by
  have h1 := dist_triangle4 p₁ p₂ p₃ p₄
  have h2 := dist_triangle4 p₁ p₄ p₅ p₆
  linarith

private theorem reduction_approximation_existence {sd : sieve_parameter_context} (hc : w.supported_by_K_only ≤ sd.T) (opaque_X_property_from_group_data : w.tendsto_to_zero_transverse_tendsto sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → product_finite_type → 𝓞 L} {V' : ν' → product_finite_type → 𝓞 L} {x x' : w.W.M.F} (hx : w.good_reduction_element sd a V x)
    (hx' : w.good_reduction_element sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : product_finite_type → Δ} {Z' : product_finite_type → Δ'}
    (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (h_apply_3 : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) :
    ∃ P ∈ sd.ω.S,
      (∀ E : ν × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sd.n), w.evasion_condition_field_sieve_construction_2 P sd.n sd.τ E V →
        dist (w.residual_map P x) (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a i) (E i)) ≤ sd.e) ∧
      (∀ E' : ν' × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sd.n), w.evasion_condition_field_sieve_construction_2 P sd.n sd.τ E' V' →
        dist (w.residual_map P x') (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a' i) (E' i)) ≤ sd.e) ∧
      dist (w.residual_map P (x ⊞₂ s • kernel_quotient_path_construction w.W Z)) (w.residual_map P x ⊞₂ s • w.residual_map P (kernel_quotient_path_construction w.W Z)) ≤
        3 * sd.e + 2 * (sd.e * sd.T) ∧
      dist (w.residual_map P (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z')) (w.residual_map P x' ⊞₂ s' • w.residual_map P (kernel_quotient_path_construction w.W Z')) ≤
        3 * sd.e + 2 * (sd.e * sd.T) ∧
      dist (x ⊞₂ s • kernel_quotient_path_construction w.W Z) (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z') ≤
        dist (w.residual_map P (x ⊞₂ s • kernel_quotient_path_construction w.W Z)) (w.residual_map P (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z')) + 5 * sd.e + 4 * (sd.e * sd.T) := by
  obtain ⟨-, hxA, h_extra_31⟩ := hx
  obtain ⟨-, mem_sup_ideal, aeval_transfer_eq_sum⟩ := hx'
  obtain ⟨rational_in_zmultiples_implies_zero, hfA, -⟩ := scaled_lattice_point_properties w sd one_point_weighted_sum_probabilistic_independence_bounds hH hs
  obtain ⟨h_equiv_eq, h_integral_4, -⟩ := scaled_lattice_point_properties w sd hZ' h_apply_3 hs'
  have he := sd.chain_edge_lengths_positive
  have hT : 100 ≤ sd.T := sd.sc_T_lower_bound
  have h_ideal_gen_prop : sd.T ≤ sd.G := sd.t_upper_bound
  have h_ramification_tower : sd.e ≤ 1 / sd.T := sd.linear_log_cubic_bound
  have e_over_t_le_one : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at h_ramification_tower; linarith
  have supported_by_k_3 : 0 ≤ w.supported_by_K_only := le_trans (Nat.cast_nonneg _) w.card_D_le_bound
  have hR1 : 1 ≤ 10 * (sd.T / sd.e) := by
    have : 1 ≤ sd.T / sd.e := by rw [le_div_iff₀ he]; nlinarith
    linarith
  have h_mem_span_4 : 10 * (sd.T / sd.e) ≤ 10 * (sd.G / sd.e) := by
    have := (div_le_div_iff_of_pos_right he).2 h_ideal_gen_prop
    linarith
  have h_class_nonneg : 0 ≤ w.supported_by_K_only * (sd.T + 1) := mul_nonneg supported_by_k_3 (by linarith)
  have hBf : w.supported_by_K_only * (sd.T + 1) ≤ 3000 * w.supported_by_K_only * sd.G := by
    nlinarith [mul_le_mul_of_nonneg_left (show sd.T + 1 ≤ 3000 * sd.G by linarith) supported_by_k_3]
  have hB := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.ratio_triangle_projection_bounds.projection_addition_approximation w sd opaque_X_property_from_group_data hc hxA mem_sup_ideal rational_in_zmultiples_implies_zero h_equiv_eq hfA h_integral_4 hR1 h_mem_span_4 h_class_nonneg hBf
  obtain ⟨P, hP, ⟨h1, h2⟩, h3, h4, h5⟩ :=
    prime_weight_structure.weight_exception_sum_bound.exists sd.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sd.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sd.ω h_extra_31 aeval_transfer_eq_sum) hB) (by norm_num)
  refine ⟨P, hP, h1, h2, ?_, ?_, h5⟩
  · rw [← w.operator_homogeneity P s (kernel_quotient_path_construction w.W Z)]
    exact h3
  · rw [← w.operator_homogeneity P s' (kernel_quotient_path_construction w.W Z')]
    exact h4

theorem distance_bound_via_reduction {sd : sieve_parameter_context} (hc : w.supported_by_K_only ≤ sd.T) (opaque_X_property_from_group_data : w.tendsto_to_zero_transverse_tendsto sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → product_finite_type → 𝓞 L} {V' : ν' → product_finite_type → 𝓞 L} {x x' : w.W.M.F} (hx : w.good_reduction_element sd a V x)
    (hx' : w.good_reduction_element sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : product_finite_type → Δ} {Z' : product_finite_type → Δ'}
    (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (h_apply_3 : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) {η : ℝ}
    (h : ∀ P ∈ sd.ω.S, ∃ (E : ν × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sd.n))
      (E' : ν' × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sd.n)), w.evasion_condition_field_sieve_construction_2 P sd.n sd.τ E V ∧
        w.evasion_condition_field_sieve_construction_2 P sd.n sd.τ E' V' ∧
        dist ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a i) (E i)) ⊞₂ s • w.residual_map P (kernel_quotient_path_construction w.W Z))
          ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a' i) (E' i)) ⊞₂ s' • w.residual_map P (kernel_quotient_path_construction w.W Z')) ≤ η) :
    dist (x ⊞₂ s • kernel_quotient_path_construction w.W Z) (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z') ≤ η + sd.e * sd.T ^ 2 := by
  obtain ⟨P, hP, h1, h2, h3, h4, h5⟩ := reduction_approximation_existence hc opaque_X_property_from_group_data hx hx' one_point_weighted_sum_probabilistic_independence_bounds hZ' hH h_apply_3 hs hs'
  obtain ⟨E, E', hE, h_k_exists_2, hη⟩ := h P hP
  have choice_2_aI1_n1_le_k0_2T : dist (w.residual_map P x ⊞₂ s • w.residual_map P (kernel_quotient_path_construction w.W Z)) ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a i) (E i)) ⊞₂ s • w.residual_map P (kernel_quotient_path_construction w.W Z)) ≤ sd.e := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h1 E hE
  have choice_a_n1_bound : dist (w.residual_map P x' ⊞₂ s' • w.residual_map P (kernel_quotient_path_construction w.W Z')) ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a' i) (E' i)) ⊞₂ s' • w.residual_map P (kernel_quotient_path_construction w.W Z')) ≤ sd.e := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2 E' h_k_exists_2
  rw [dist_comm] at choice_a_n1_bound h4
  have t := triangle_inequality_five_steps (w.residual_map P (x ⊞₂ s • kernel_quotient_path_construction w.W Z)) (w.residual_map P x ⊞₂ s • w.residual_map P (kernel_quotient_path_construction w.W Z))
    ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a i) (E i)) ⊞₂ s • w.residual_map P (kernel_quotient_path_construction w.W Z)) ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a' i) (E' i)) ⊞₂ s' • w.residual_map P (kernel_quotient_path_construction w.W Z'))
    (w.residual_map P x' ⊞₂ s' • w.residual_map P (kernel_quotient_path_construction w.W Z')) (w.residual_map P (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z'))
  have he := sd.chain_edge_lengths_positive
  have hT : 100 ≤ sd.T := sd.sc_T_lower_bound
  have hk : 13 * sd.e + 8 * (sd.e * sd.T) ≤ sd.e * sd.T ^ 2 := by
    have : 13 + 8 * sd.T ≤ sd.T ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this he.le]
  have s1 := t.trans (add_le_add (add_le_add (add_le_add (add_le_add h3 choice_2_aI1_n1_le_k0_2T) hη) choice_a_n1_bound) h4)
  linarith

theorem pairing_bound_via_reduction {sd : sieve_parameter_context} (hc : w.supported_by_K_only ≤ sd.T) (opaque_X_property_from_group_data : w.tendsto_to_zero_transverse_tendsto sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → product_finite_type → 𝓞 L} {V' : ν' → product_finite_type → 𝓞 L} {x x' : w.W.M.F} (hx : w.good_reduction_element sd a V x)
    (hx' : w.good_reduction_element sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : product_finite_type → Δ} {Z' : product_finite_type → Δ'}
    (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (h_apply_3 : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) {N : ℝ} (hN : norm_from_origin x ≤ N) (hN' : norm_from_origin x' ≤ N) {η₁ η₂ : ℝ}
    (h : ∀ P ∈ sd.ω.S, ∃ (E : ν × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sd.n))
      (E' : ν' × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sd.n)), w.evasion_condition_field_sieve_construction_2 P sd.n sd.τ E V ∧
        w.evasion_condition_field_sieve_construction_2 P sd.n sd.τ E' V' ∧
        η₁ ≤ inner_product_form ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a i) (E i)) ⊞₂ s • w.residual_map P (kernel_quotient_path_construction w.W Z))
          ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a' i) (E' i)) ⊞₂ s' • w.residual_map P (kernel_quotient_path_construction w.W Z')) ∧
        inner_product_form ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a i) (E i)) ⊞₂ s • w.residual_map P (kernel_quotient_path_construction w.W Z))
          ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a' i) (E' i)) ⊞₂ s' • w.residual_map P (kernel_quotient_path_construction w.W Z')) ≤ η₂) :
    η₁ - sd.e * sd.T ^ 3 * (N + 1) ≤ inner_product_form (x ⊞₂ s • kernel_quotient_path_construction w.W Z) (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z') ∧
      inner_product_form (x ⊞₂ s • kernel_quotient_path_construction w.W Z) (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z') ≤ η₂ + sd.e * sd.T ^ 3 * (N + 1) := by
  obtain ⟨P, hP, h1, h2, h3, h4, h5⟩ := reduction_approximation_existence hc opaque_X_property_from_group_data hx hx' one_point_weighted_sum_probabilistic_independence_bounds hZ' hH h_apply_3 hs hs'
  obtain ⟨E, E', hE, h_k_exists_2, hη₁, hη₂⟩ := h P hP
  have hSp : P ∈ w.multiplicative_submultiplicative := opaque_X_property_from_group_data hP
  have he := sd.chain_edge_lengths_positive
  have hT : 100 ≤ sd.T := sd.sc_T_lower_bound
  have h_ramification_tower : sd.e ≤ 1 / sd.T := sd.linear_log_cubic_bound
  have e_over_t_le_one : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at h_ramification_tower; linarith
  have valuation_bound_submodule_2 : 0 ≤ N := le_trans (norm_nonneg_normed_cone_structure_3 x) hN
  have h_ratio_nonneg_3 : 0 ≤ sd.e * sd.T := mul_nonneg he.le (by linarith)
  have choice_2_aI1_n1_le_k0_2T : dist (w.residual_map P (x ⊞₂ s • kernel_quotient_path_construction w.W Z)) ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a i) (E i)) ⊞₂ s • w.residual_map P (kernel_quotient_path_construction w.W Z)) ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    have hb : dist (w.residual_map P x ⊞₂ s • w.residual_map P (kernel_quotient_path_construction w.W Z)) ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a i) (E i)) ⊞₂ s • w.residual_map P (kernel_quotient_path_construction w.W Z)) ≤ sd.e := by
      refine (op_lipschitz _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h1 E hE
    linarith [dist_triangle (w.residual_map P (x ⊞₂ s • kernel_quotient_path_construction w.W Z)) (w.residual_map P x ⊞₂ s • w.residual_map P (kernel_quotient_path_construction w.W Z)) ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a i) (E i)) ⊞₂ s • w.residual_map P (kernel_quotient_path_construction w.W Z))]
  have choice_a_n1_bound : dist (w.residual_map P (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z')) ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a' i) (E' i)) ⊞₂ s' • w.residual_map P (kernel_quotient_path_construction w.W Z')) ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    have hb : dist (w.residual_map P x' ⊞₂ s' • w.residual_map P (kernel_quotient_path_construction w.W Z')) ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a' i) (E' i)) ⊞₂ s' • w.residual_map P (kernel_quotient_path_construction w.W Z')) ≤ sd.e := by
      refine (op_lipschitz _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h2 E' h_k_exists_2
    linarith [dist_triangle (w.residual_map P (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z')) (w.residual_map P x' ⊞₂ s' • w.residual_map P (kernel_quotient_path_construction w.W Z')) ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a' i) (E' i)) ⊞₂ s' • w.residual_map P (kernel_quotient_path_construction w.W Z'))]
  have hf := (scaled_lattice_point_properties w sd one_point_weighted_sum_probabilistic_independence_bounds hH hs).2.2
  have hf' := (scaled_lattice_point_properties w sd hZ' h_apply_3 hs').2.2
  have n1 : norm_from_origin (x ⊞₂ s • kernel_quotient_path_construction w.W Z) ≤ N + sd.T := by
    have hd := op_lipschitz x (s • kernel_quotient_path_construction w.W Z) 0 0
    rw [op_zero_right] at hd
    exact hd.trans (add_le_add hN hf)
  have composite_ceil : norm_from_origin (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z') ≤ N + sd.T := by
    have hd := op_lipschitz x' (s' • kernel_quotient_path_construction w.W Z') 0 0
    rw [op_zero_right] at hd
    exact hd.trans (add_le_add hN' hf')
  have r1 := (w.projection_preserves_norm_and_component hSp (x ⊞₂ s • kernel_quotient_path_construction w.W Z)).2
  have r2 := (w.projection_preserves_norm_and_component hSp (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z')).2
  have hab : |norm_from_origin (x ⊞₂ s • kernel_quotient_path_construction w.W Z) - norm_from_origin ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a i) (E i)) ⊞₂ s • w.residual_map P (kernel_quotient_path_construction w.W Z))| ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    rw [← r1]
    exact (abs_dist_sub_le _ _ 0).trans choice_2_aI1_n1_le_k0_2T
  have hab' : |norm_from_origin (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z') - norm_from_origin ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a' i) (E' i)) ⊞₂ s' • w.residual_map P (kernel_quotient_path_construction w.W Z'))| ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    rw [← r2]
    exact (abs_dist_sub_le _ _ 0).trans choice_a_n1_bound
  have h_poly_expr : |dist (w.residual_map P (x ⊞₂ s • kernel_quotient_path_construction w.W Z)) (w.residual_map P (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z')) - dist ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a i) (E i)) ⊞₂ s • w.residual_map P (kernel_quotient_path_construction w.W Z)) ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a' i) (E' i)) ⊞₂ s' • w.residual_map P (kernel_quotient_path_construction w.W Z'))| ≤
      2 * (4 * sd.e + 2 * (sd.e * sd.T)) := by
    have iterated_deriv_eq := dist_dist_dist_le (w.residual_map P (x ⊞₂ s • kernel_quotient_path_construction w.W Z)) (w.residual_map P (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z')) ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a i) (E i)) ⊞₂ s • w.residual_map P (kernel_quotient_path_construction w.W Z)) ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a' i) (E' i)) ⊞₂ s' • w.residual_map P (kernel_quotient_path_construction w.W Z'))
    rw [Real.dist_eq] at iterated_deriv_eq
    exact iterated_deriv_eq.trans ((add_le_add choice_2_aI1_n1_le_k0_2T choice_a_n1_bound).trans (le_of_eq (by ring)))
  have norm_quotient_ge_one : dist (w.residual_map P (x ⊞₂ s • kernel_quotient_path_construction w.W Z)) (w.residual_map P (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z')) ≤
      norm_from_origin (x ⊞₂ s • kernel_quotient_path_construction w.W Z) + norm_from_origin (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z') := by
    rw [← r1, ← r2]
    have := dist_triangle (w.residual_map P (x ⊞₂ s • kernel_quotient_path_construction w.W Z)) 0 (w.residual_map P (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z'))
    rw [dist_comm (0 : (w.A.res P).M.F)] at this
    exact this
  have key := quadratic_form_approximation_error (α := 4 * sd.e + 2 * (sd.e * sd.T)) (γ := 5 * sd.e + 4 * (sd.e * sd.T))
    (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) dist_nonneg dist_nonneg
    (by linarith) (by linarith) hab hab' (w.dist_bound_via_local_conditions P _ _) (h5.trans (le_of_eq (by ring))) h_poly_expr n1 composite_ceil norm_quotient_ge_one
  change |inner_product_form (x ⊞₂ s • kernel_quotient_path_construction w.W Z) (x' ⊞₂ s' • kernel_quotient_path_construction w.W Z') - inner_product_form ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a i) (E i)) ⊞₂ s • w.residual_map P (kernel_quotient_path_construction w.W Z)) ((span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sd.n (a' i) (E' i)) ⊞₂ s' • w.residual_map P (kernel_quotient_path_construction w.W Z'))| ≤ _ at key
  have hK := polynomial_inequality_for_error_terms he hT e_over_t_le_one valuation_bound_submodule_2
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := abs_le.mp (key.trans hK)
  constructor <;> linarith

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation
