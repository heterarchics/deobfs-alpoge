module
public import Proofs.height_sieve_scaling
public import Proofs.pair_cone_evaluation_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.global_zeta_properties.cone_construction_identities
open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

omit [W.IsDense] in
theorem sum_eq_of_eq_on_support {a b : ℕ → ℝ → ℝ≥0} (h : ∀ m, ∀ μ ∈ open_interval_one_to_p p, a m μ = b m μ) (E : product_finite_type → ZMod (p ^ n)) :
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
theorem congr_aeqb {a b c e : ℕ → ℝ → ℝ≥0} (hab : ∀ m, ∀ μ ∈ open_interval_one_to_p p, a m μ = b m μ)
    (hce : ∀ m, ∀ μ ∈ open_interval_one_to_p p, c m μ = e m μ) (v : OnePoint (ZMod p)) :
    cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v = cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ v := by
  have h1 : mollifier_function_construction S n a = mollifier_function_construction S n b := funext (sum_eq_of_eq_on_support S hab)
  have h2 : mollifier_function_construction S n c = mollifier_function_construction S n e := funext (sum_eq_of_eq_on_support S hce)
  simp only [cone_construction_cone_evaluation_decomposition_2, h1, h2]

theorem integral_identity_from_pointwise {m : Measure ℝ} {A C B₁ B₂ T F : ℝ → ℝ} (κ : ℝ)
    (exp_cancel : Integrable (fun μ => A μ * A μ) m) (intro_hypothesis_4 : Integrable (fun μ => C μ * C μ) m)
    (hB₁ : Integrable (fun μ => B₁ μ * B₁ μ) m) (hB₂ : Integrable (fun μ => B₂ μ * B₂ μ) m)
    (h_indep_family_2 : Integrable (fun μ => T μ * T μ) m) (hF : Integrable F m)
    (h : ∀ μ, κ ^ 2 * (B₁ μ * B₁ μ + B₂ μ * B₂ μ) =
      κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ + 2 * κ ^ 2 * (T μ * T μ)) :
    κ ^ 2 * ((∫ μ, B₁ μ * B₁ μ ∂m) + ∫ μ, B₂ μ * B₂ μ ∂m) =
      κ ^ 2 * ((∫ μ, A μ * A μ ∂m) + ∫ μ, C μ * C μ ∂m) - 2 * κ * (∫ μ, F μ ∂m) +
        2 * κ ^ 2 * ∫ μ, T μ * T μ ∂m := by
  have e : ∫ μ, κ ^ 2 * (B₁ μ * B₁ μ + B₂ μ * B₂ μ) ∂m =
      ∫ μ, (κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ + 2 * κ ^ 2 * (T μ * T μ)) ∂m :=
    integral_congr_ae (Filter.Eventually.of_forall h)
  have i_two_ge_one : Integrable (fun μ => κ ^ 2 * (A μ * A μ + C μ * C μ)) m := (exp_cancel.add intro_hypothesis_4).const_mul _
  have alpha_plus_three_le_two_pow_i_two : Integrable (fun μ => 2 * κ * F μ) m := hF.const_mul _
  have y2_lower_bound_by_one : Integrable (fun μ => κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ) m := i_two_ge_one.sub alpha_plus_three_le_two_pow_i_two
  have index_type_d_lower_bound_one : Integrable (fun μ => 2 * κ ^ 2 * (T μ * T μ)) m := h_indep_family_2.const_mul _
  rw [integral_add y2_lower_bound_by_one index_type_d_lower_bound_one, integral_sub i_two_ge_one alpha_plus_three_le_two_pow_i_two] at e
  simp only [integral_const_mul] at e
  rw [integral_add hB₁ hB₂, integral_add exp_cancel intro_hypothesis_4] at e
  linear_combination e

omit [W.IsDense] in
theorem smul_invariant_cone_construction_identities {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) t.2
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem squared_expansion_cone_construction_identities (hW : prime_interval_and_condition_prop) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hac : ∀ m, ∀ μ ∈ open_interval_one_to_p p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (N : Finset (OnePoint (ZMod p)))
    (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ open_interval_one_to_p p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) (s : OnePoint (ZMod p)) :
    norm_from_origin (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v) s) ^ 2 =
      (N.card : ℝ) ^ 2 * combined_energy p n a c - 2 * N.card * integral_correction_term p n a c +
        2 * (N.card : ℝ) ^ 2 * cross_sum_p_adic p n (cone_correction_term N.card a c) (cone_correction_term N.card a c) := by
  have one_point_weighted_sum_probabilistic_independence_bounds : Indep (shifted_pair E₁ E₂) (fun _ : product_finite_type => ()) := modular_update_probability.indep_trivial hE.1
  have hy : ∀ v ∈ N, stabilizer_of_coloring (fun _ : product_finite_type => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => by
    intro g _
    have h := smul_comm g (0 : ℝ≥0) (0 : W.M.F)
    simpa only [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] using h
  have hs := cone_averaging_identity S hW ha hc hac hk hd hE one_point_weighted_sum_probabilistic_independence_bounds hy s
  simp only [normed_smul_metric_space.op_zero_right, lipschitz_homomorphism_fiber_function.vanishing_of_constant_function] at hs
  rw [hs, normed_smul_metric_space.norm_smul_nnreal, mul_pow]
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
  have hB₁ : decreasing_truncated_sequence_prop n b₁ := smul_invariant_cone_construction_identities hA _
  have hB₂ : decreasing_truncated_sequence_prop n b₂ := smul_invariant_cone_construction_identities hC _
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
  have hX : cone_construction_cone_evaluation_decomposition_2 S n (a - t) (c + t) E₁ E₂ s = cone_construction_cone_evaluation_decomposition_2 S n b₁ b₂ E₁ E₂ s :=
    congr_aeqb S (fun i μ hμ => (e₁ i μ hμ).symm) (fun i μ hμ => (e₂ i μ hμ).symm) s
  rw [hX, step_function_structure_matrix_step_filtration_foundations.norm_squared_formula_cone_pair_construction_and_distance S hB₁ hB₂ hE s]
  have transfer_prop_a : ((k : ℝ)) ^ 2 = (N.card : ℝ) ^ 2 := by simp [k_def]
  rw [transfer_prop_a]
  simp only [combined_energy, integral_correction_term, cross_sum_p_adic, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hT : ∀ μ, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b₁ i) μ : ℝ) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ - additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (t i) μ := fun μ => by
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
      exact e₁' i μ hμ
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]
  have hT₂ : ∀ μ, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b₂ i) μ : ℝ) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i) μ + additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (t i) μ := fun μ => by
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
      exact e₂' i μ hμ
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]
  have hF : ∀ μ, (open_interval_one_to_p p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ =
      (N.card : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (t i) μ * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ - additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i) μ) := fun μ => by
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · have hμ0 : 0 < μ := lt_trans one_pos (cone_integral_bounds.measure_gt_one hW hμ)
      simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, t_def, cone_correction_term]
      split_ifs with heq
      · simp [heq]
      · rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le, NNReal.coe_natCast]
        have hc0 : (N.card : ℝ) ≠ 0 := hcard.ne'
        rw [show (N.card : ℝ) * (μ / N.card) = μ by field_simp]
        ring
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]
  have pa := (cone_vanishing_at_index (p := p) ha i).1
  have pc := (cone_vanishing_at_index (p := p) hc i).1
  have pb₁ := (cone_vanishing_at_index (p := p) hB₁ i).1
  have pb₂ := (cone_vanishing_at_index (p := p) hB₂ i).1
  have h_nonneg_33 := rep_mul_integrable pa pa
  have h_nonneg_34 := rep_mul_integrable pc pc
  have h_valuation_nonneg_2 := rep_mul_integrable pb₁ pb₁
  have valuation_mult := rep_mul_integrable pb₂ pb₂
  have h_prob_indep_15 := rep_mul_integrable pa pb₁
  have h_kernel_nonzero_9 := rep_mul_integrable pa pc
  have quot_ring_hom := rep_mul_integrable pb₁ pa
  have h_val_mult := rep_mul_integrable pb₁ pc
  have indicator_integrable : Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (t i) μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (t i) μ) (inverse_measure_on_Ico p) := by
    refine ((h_nonneg_33.sub (h_prob_indep_15.const_mul 2)).add h_valuation_nonneg_2).congr (Filter.Eventually.of_forall fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hT μ]
    ring
  have residue_field_alg_inst : Integrable (fun μ => (open_interval_one_to_p p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ) (inverse_measure_on_Ico p) := by
    refine ((((h_nonneg_33.sub h_kernel_nonzero_9).sub quot_ring_hom).add h_val_mult).const_mul (N.card : ℝ)).congr
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hF μ, hT μ]
    ring
  have existence_special_eigenvector : ∀ μ, (N.card : ℝ) ^ 2 * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b₁ i) μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b₁ i) μ +
      (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b₂ i) μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b₂ i) μ) =
      (N.card : ℝ) ^ 2 * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ + (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i) μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i) μ) -
        2 * N.card * (open_interval_one_to_p p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ +
        2 * (N.card : ℝ) ^ 2 * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (t i) μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (t i) μ) := fun μ => by
    rw [hT μ, hT₂ μ, hF μ]
    ring
  have key := integral_identity_from_pointwise (m := inverse_measure_on_Ico p) (N.card : ℝ) h_nonneg_33 h_nonneg_34 h_valuation_nonneg_2 valuation_mult indicator_integrable residue_field_alg_inst existence_special_eigenvector
  rw [← integral_indicator cone_set_is_measurable]
  simp only [inner_product_module_map_teichmuller]
  linear_combination key

end spectral_character_approximation.global_zeta_properties.cone_construction_identities
