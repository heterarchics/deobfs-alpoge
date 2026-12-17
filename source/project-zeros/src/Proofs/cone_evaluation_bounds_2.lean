module
public import Proofs.cone_measure_decomposition_2
public import Proofs.measurable_cone_partition
public import Proofs.cone_operation_admissibility
public import Proofs.cone_sum_interleaving
public import Proofs.cone_membership_construction
public import Proofs.pointwise_limit_ordering
public import Proofs.p_adic_grid_measure
public import Proofs.cone_set_integrability
public import Proofs.event_probability_bounds
public import Proofs.cone_convolution_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

private theorem cone_scalar_mul_invariant {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) t.2
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

omit [W.IsDense] in
private theorem cone_function_congruence {a b : ℕ → ℝ → ℝ≥0} (h : ∀ m, ∀ μ ∈ open_interval_one_to_p p, a m μ = b m μ) (E : product_finite_type → ZMod (p ^ n)) :
    mollifier_function_construction S n a E = mollifier_function_construction S n b E := by
  unfold mollifier_function_construction
  congr 1
  funext m
  congr 1
  funext μ
  simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator]
  split_ifs with hμ
  · simp [h m μ hμ, h (m + 1) μ hμ]
  · rfl

omit [W.IsDense] in
private theorem cone_bilinear_congruence {a b c e : ℕ → ℝ → ℝ≥0} (hab : ∀ m, ∀ μ ∈ open_interval_one_to_p p, a m μ = b m μ)
    (hce : ∀ m, ∀ μ ∈ open_interval_one_to_p p, c m μ = e m μ) (v : OnePoint (ZMod p)) :
    cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v = cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ v := by
  have h1 : mollifier_function_construction S n a = mollifier_function_construction S n b := funext (cone_function_congruence S hab)
  have h2 : mollifier_function_construction S n c = mollifier_function_construction S n e := funext (cone_function_congruence S hce)
  simp only [cone_construction_cone_evaluation_decomposition_2, h1, h2]

private theorem bilinear_construction_smul {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (t : ℝ≥0) (v : OnePoint (ZMod p)) : cone_construction_cone_evaluation_decomposition_2 S n (t • a) (t • c) E₁ E₂ v = t • cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v := by
  have hl := (single_update_comb_eq (p := p) hE v).1
  simp only [cone_construction_cone_evaluation_decomposition_2, approximation_step_frobenius_approximation_convergence]
  rw [cone_construction_smul S ha t hl.fst_2, cone_construction_smul S hc t hl.snd, normed_smul_metric_space.smul_dist_add]

theorem cone_averaging_identity (hW : prime_interval_and_condition_prop) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hac : ∀ i, ∀ μ ∈ open_interval_one_to_p p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ open_interval_one_to_p p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) {Δ : Type} {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Indep (shifted_pair E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, stabilizer_of_coloring Z (y v)) (s : OnePoint (ZMod p)) :
    fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v ⊞₂ y v) s =
      (N.card : ℝ≥0) • cone_construction_cone_evaluation_decomposition_2 S n (a - cone_correction_term N.card a c) (c + cone_correction_term N.card a c) E₁ E₂ s ⊞₂ fibonacci_map_zmod_p p N y s := by
  have hw := cone_convolution_distance_bound S hW (a := fun _ => a) (c := fun _ => c) (fun _ => ha) (fun _ => hc) (fun _ => hac)
    hk hE one_point_weighted_sum_probabilistic_independence_bounds hy s
  obtain ⟨h0, hAC⟩ := cone_symmetric_case_formula (N := N) hW ha hc hac hk hd
  rw [h0] at hw
  have h2 := le_antisymm hw (sq_nonneg _)
  rw [pow_eq_zero_iff two_ne_zero, dist_eq_zero] at h2
  rw [h2]
  congr 1
  set k : ℝ≥0 := (N.card : ℝ≥0) with k_def
  have transition_matrix_existence : k ≠ 0 := by
    rw [k_def]
    exact_mod_cast (by omega : N.card ≠ 0)
  have hA := cone_upper_sum_in_cone (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have hC := cone_lower_sum_in_cone (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have eA : cone_upper_bound N (fun _ => a) (fun _ => c) = k • (k⁻¹ • cone_upper_bound N (fun _ => a) (fun _ => c)) := by
    rw [smul_smul, mul_inv_cancel₀ transition_matrix_existence, one_smul]
  have mod_qn_lift : cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) (fun _ => c) = k • (k⁻¹ • cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) (fun _ => c)) := by
    rw [smul_smul, mul_inv_cancel₀ transition_matrix_existence, one_smul]
  rw [eA, mod_qn_lift, bilinear_construction_smul S (cone_scalar_mul_invariant hA _) (cone_scalar_mul_invariant hC _) hE]
  congr 1
  refine cone_bilinear_congruence S (fun m μ hμ => ?_) (fun m μ hμ => ?_) s
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [(hAC m μ hμ).1, ← mul_assoc, inv_mul_cancel₀ transition_matrix_existence, one_mul]
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    rw [(hAC m μ hμ).2, ← mul_assoc, inv_mul_cancel₀ transition_matrix_existence, one_mul]

omit [W.IsDense] in
private theorem cone_parallelogram_law {a b c e t : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) (hc : decreasing_truncated_sequence_prop n c)
    (he : decreasing_truncated_sequence_prop n e)
    (h : ∀ i, ∀ μ ∈ open_interval_one_to_p p, ((b i μ : ℝ) - a i μ) ^ 2 + ((e i μ : ℝ) - c i μ) ^ 2 = 2 * (t i μ : ℝ) ^ 2) :
    cross_sum_p_adic p n b b + cross_sum_p_adic p n e e + (cross_sum_p_adic p n a a + cross_sum_p_adic p n c c) - 2 * (cross_sum_p_adic p n b a + cross_sum_p_adic p n e c) =
      2 * cross_sum_p_adic p n t t := by
  simp only [cross_sum_p_adic, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have valuation_nonneg_2 := rep_mul_integrable (cone_vanishing_at_index (p := p) hb i).1 (cone_vanishing_at_index (p := p) hb i).1
  have h_prob_indep_bound_8 := rep_mul_integrable (cone_vanishing_at_index (p := p) he i).1 (cone_vanishing_at_index (p := p) he i).1
  have h_nonneg_33 := rep_mul_integrable (cone_vanishing_at_index (p := p) ha i).1 (cone_vanishing_at_index (p := p) ha i).1
  have h_nonneg_34 := rep_mul_integrable (cone_vanishing_at_index (p := p) hc i).1 (cone_vanishing_at_index (p := p) hc i).1
  have quot_ring_hom := rep_mul_integrable (cone_vanishing_at_index (p := p) hb i).1 (cone_vanishing_at_index (p := p) ha i).1
  have h_nonneg_valuation := rep_mul_integrable (cone_vanishing_at_index (p := p) he i).1 (cone_vanishing_at_index (p := p) hc i).1
  simp only [inner_product_module_map_teichmuller]
  have full_sum_bounds_and_degree_inequality : Integrable (fun μ => (step_indicator_diff_orthogonal_pair_lattice_steps p (b i) μ : ℝ) * step_indicator_diff_orthogonal_pair_lattice_steps p (b i) μ + (step_indicator_diff_orthogonal_pair_lattice_steps p (e i) μ : ℝ) * step_indicator_diff_orthogonal_pair_lattice_steps p (e i) μ)
      (inverse_measure_on_Ico p) := valuation_nonneg_2.add h_prob_indep_bound_8
  have doubled_fin : Integrable (fun μ => (step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ : ℝ) * step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ + (step_indicator_diff_orthogonal_pair_lattice_steps p (c i) μ : ℝ) * step_indicator_diff_orthogonal_pair_lattice_steps p (c i) μ)
      (inverse_measure_on_Ico p) := h_nonneg_33.add h_nonneg_34
  have index_type_sum_torus_fourier_theta_series : Integrable (fun μ => (step_indicator_diff_orthogonal_pair_lattice_steps p (b i) μ : ℝ) * step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ + (step_indicator_diff_orthogonal_pair_lattice_steps p (e i) μ : ℝ) * step_indicator_diff_orthogonal_pair_lattice_steps p (c i) μ)
      (inverse_measure_on_Ico p) := quot_ring_hom.add h_nonneg_valuation
  have integrable_sum_3 : Integrable (fun μ => ((step_indicator_diff_orthogonal_pair_lattice_steps p (b i) μ : ℝ) * step_indicator_diff_orthogonal_pair_lattice_steps p (b i) μ + (step_indicator_diff_orthogonal_pair_lattice_steps p (e i) μ : ℝ) * step_indicator_diff_orthogonal_pair_lattice_steps p (e i) μ) +
      ((step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ : ℝ) * step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ + (step_indicator_diff_orthogonal_pair_lattice_steps p (c i) μ : ℝ) * step_indicator_diff_orthogonal_pair_lattice_steps p (c i) μ)) (inverse_measure_on_Ico p) := full_sum_bounds_and_degree_inequality.add doubled_fin
  have h_integrable_8 : Integrable (fun μ => 2 * ((step_indicator_diff_orthogonal_pair_lattice_steps p (b i) μ : ℝ) * step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ + (step_indicator_diff_orthogonal_pair_lattice_steps p (e i) μ : ℝ) * step_indicator_diff_orthogonal_pair_lattice_steps p (c i) μ))
      (inverse_measure_on_Ico p) := index_type_sum_torus_fourier_theta_series.const_mul 2
  rw [← integral_add valuation_nonneg_2 h_prob_indep_bound_8, ← integral_add h_nonneg_33 h_nonneg_34, ← integral_add full_sum_bounds_and_degree_inequality doubled_fin, ← integral_add quot_ring_hom h_nonneg_valuation,
    ← integral_const_mul, ← integral_sub integrable_sum_3 h_integrable_8, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
    linear_combination h i μ hμ
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]

theorem cone_distance_bound_cone_evaluation_decomposition_2 (hW : prime_interval_and_condition_prop) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hac : ∀ i, ∀ μ ∈ open_interval_one_to_p p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ open_interval_one_to_p p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v) s) ((N.card : ℝ≥0) • cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ s) ^ 2 ≤
      2 * N.card ^ 2 * cross_sum_p_adic p n (cone_correction_term N.card a c) (cone_correction_term N.card a c) := by
  have one_point_weighted_sum_probabilistic_independence_bounds : Indep (shifted_pair E₁ E₂) (fun _ : product_finite_type => ()) := modular_update_probability.indep_trivial hE.1
  have hy : ∀ v ∈ N, stabilizer_of_coloring (fun _ : product_finite_type => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => by
    intro g _
    have h := smul_comm g (0 : ℝ≥0) (0 : W.M.F)
    simpa only [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] using h
  have hs := cone_averaging_identity S hW ha hc hac hk hd hE one_point_weighted_sum_probabilistic_independence_bounds hy s
  simp only [normed_smul_metric_space.op_zero_right, lipschitz_homomorphism_fiber_function.vanishing_of_constant_function] at hs
  rw [hs, normed_smul_metric_space.dist_smul_nnreal, mul_pow]
  set k : ℝ≥0 := (N.card : ℝ≥0) with k_def
  set t := cone_correction_term N.card a c with t_def
  have transition_matrix_existence : k ≠ 0 := by
    rw [k_def]
    exact_mod_cast (by omega : N.card ≠ 0)
  obtain ⟨-, hAC⟩ := cone_symmetric_case_formula (N := N) hW ha hc hac hk hd
  have hA := cone_upper_sum_in_cone (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have hC := cone_lower_sum_in_cone (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  set b₁ := k⁻¹ • cone_upper_bound N (fun _ => a) (fun _ => c) with hb₁
  set b₂ := k⁻¹ • cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a) (fun _ => c) with hb₂
  have hB₁ : decreasing_truncated_sequence_prop n b₁ := cone_scalar_mul_invariant hA _
  have hB₂ : decreasing_truncated_sequence_prop n b₂ := cone_scalar_mul_invariant hC _
  have e₁ : ∀ i, ∀ μ ∈ open_interval_one_to_p p, b₁ i μ = a i μ - t i μ := fun i μ hμ => by
    simp only [hb₁, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).1, ← mul_assoc, inv_mul_cancel₀ transition_matrix_existence, one_mul]
  have e₂ : ∀ i, ∀ μ ∈ open_interval_one_to_p p, b₂ i μ = c i μ + t i μ := fun i μ hμ => by
    simp only [hb₂, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).2, ← mul_assoc, inv_mul_cancel₀ transition_matrix_existence, one_mul]
  have hcard : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have sieve_nonzero_cond : ∀ i, ∀ μ ∈ open_interval_one_to_p p, (c i μ : ℝ) + t i μ + t i μ ≤ a i μ := fun i μ hμ => by
    have hμ0 : 0 < μ := lt_trans one_pos (cone_integral_bounds.measure_gt_one hW hμ)
    simp only [t_def, cone_correction_term]
    split_ifs with heq
    · simp only [NNReal.coe_zero, add_zero]
      exact_mod_cast (hac i μ hμ).1
    · rcases hd i μ hμ with h | ⟨h1, -⟩
      · exact absurd h heq
      · have ht : ((μ.toNNReal / (N.card : ℝ≥0) : ℝ≥0) : ℝ) = μ / N.card := by
          rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le, NNReal.coe_natCast]
        rw [ht]
        have : 2 * μ / N.card = μ / N.card + μ / N.card := by ring
        linarith
  have e₁' : ∀ i, ∀ μ ∈ open_interval_one_to_p p, (b₁ i μ : ℝ) = a i μ - t i μ := fun i μ hμ => by
    rw [e₁ i μ hμ, NNReal.coe_sub]
    have := sieve_nonzero_cond i μ hμ
    have h0 : (0 : ℝ) ≤ c i μ := NNReal.coe_nonneg _
    exact_mod_cast (by linarith : (t i μ : ℝ) ≤ a i μ)
  have e₂' : ∀ i, ∀ μ ∈ open_interval_one_to_p p, (b₂ i μ : ℝ) = c i μ + t i μ := fun i μ hμ => by
    rw [e₂ i μ hμ, NNReal.coe_add]
  have h21 : ∀ i, ∀ μ ∈ open_interval_one_to_p p, b₂ i μ ≤ b₁ i μ := fun i μ hμ => by
    rw [← NNReal.coe_le_coe, e₁' i μ hμ, e₂' i μ hμ]
    linarith [sieve_nonzero_cond i μ hμ]
  have hca : ∀ i, ∀ μ ∈ open_interval_one_to_p p, c i μ ≤ a i μ := fun i μ hμ => (hac i μ hμ).1
  have hX : cone_construction_cone_evaluation_decomposition_2 S n (a - t) (c + t) E₁ E₂ s = cone_construction_cone_evaluation_decomposition_2 S n b₁ b₂ E₁ E₂ s :=
    cone_bilinear_congruence S (fun i μ hμ => (e₁ i μ hμ).symm) (fun i μ hμ => (e₂ i μ hμ).symm) s
  rw [hX, dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, cross_entropy_additivity_same_point S hB₁ hB₁ hB₂ hB₂ h21 h21 hE,
    cross_entropy_additivity_same_point S ha ha hc hc hca hca hE, cross_entropy_additivity_same_point S hB₁ ha hB₂ hc h21 hca hE]
  have key := cone_parallelogram_law (t := t) ha hB₁ hc hB₂ fun i μ hμ => by
    rw [e₁' i μ hμ, e₂' i μ hμ]
    ring
  rw [key]
  have transfer_prop_a : ((k : ℝ)) ^ 2 = (N.card : ℝ) ^ 2 := by simp [k_def]
  rw [transfer_prop_a]
  ring_nf
  exact le_rfl

end additive_combinatorics_sieve.Cone
