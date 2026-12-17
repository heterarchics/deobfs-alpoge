module
public import Proofs.modular_form_convolution_2
public import Proofs.cone_defect_measurable
public import Proofs.measurable_indicator_sets
public import Proofs.cone_addition_equiv
public import Proofs.summability_foldr_interval
public import Proofs.character_orthogonality

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions.cone_foldr_summability

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.lattice_approximation_constructions

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem local_bound_extends_globally (L : tensor_parameter_structure p n) {involution_properties : mono_data r}
    (hypothesis_component : ∀ i j μ, μ ∈ large_mu_set L.a → tensor_entry_construction r L.a L.b L.c i j μ ≤ involution_properties i j μ) :
    ∀ i j, ∀ μ ∈ open_interval_one_to_p p, tensor_entry_construction r L.a L.b L.c i j μ ≤ indicator_restrict_matrix (large_mu_set L.a) involution_properties i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ large_mu_set (L.a : ℝ)
  · simpa [indicator_restrict_matrix, Set.indicator_of_mem hμ] using hypothesis_component i j μ hμ
  · simp [tensor_entry_construction, Set.indicator_apply, hμ]

theorem coefficient_nonzero_outside_support (L : tensor_parameter_structure p n) {B : Set ℝ} (hB : measurable_set_condition_lattice_approximation_constructions L B) {j : ℕ} {μ : ℝ} (h_mul_ne_zero : μ ∉ large_mu_set L.a)
    (hμB : μ ∈ B) (hj : j < L.integral_closure_level_bounds) : L.c 0 μ ≠ 0 := by
  intro h0
  have hb : L.b 0 μ = 1 := by rw [hB.2 0 μ h_mul_ne_zero, if_pos ⟨by omega, hμB⟩]
  have h := L.b_plus_c_le_c 0 μ
  rw [hb, h0] at h
  exact absurd h (not_le.2 (zero_lt_one.trans_le le_self_add))

theorem global_bound_with_constant_coefficient (L : tensor_parameter_structure p n) {B : Set ℝ} (hB : measurable_set_condition_lattice_approximation_constructions L B) {involution_properties : mono_data r}
    (combined_geometry_hyp : ∀ i j μ, μ ∉ large_mu_set L.a → involution_properties i j μ = involution_properties 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (h_last_obtain : ∀ j μ, μ ∉ large_mu_set L.a → j < L.integral_closure_level_bounds → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ involution_properties 0 j μ)
    (e : ℕ) : ∀ i j, ∀ μ ∈ open_interval_one_to_p p, indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ ≤ indicator_restrict_matrix (exceptional_mu_set L.a B e) involution_properties i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ exceptional_mu_set (L.a : ℝ) B e
  · have hμB : μ ∈ B := hμ.1.1
    have h_mul_ne_zero : μ ∉ large_mu_set (L.a : ℝ) := hμ.1.2
    have hlt : |(L.a : ℝ) - e * μ| < μ / 3 := hμ.2
    have hpos : 0 < μ := by linarith [abs_nonneg ((L.a : ℝ) - e * μ)]
    simp only [indicator_weighted_function, indicator_restrict_matrix, Set.indicator_of_mem hμ]
    split_ifs with hj
    · rw [Real.toNNReal_le_iff_le_coe, combined_geometry_hyp i j μ h_mul_ne_zero]
      have hM := h_last_obtain j μ h_mul_ne_zero hj (coefficient_nonzero_outside_support L hB h_mul_ne_zero hμB hj)
      have hg0 : 0 ≤ defect_function L.a e μ := le_max_left _ _
      have h_disjoint_mem : defect_function L.a e μ ≤ μ :=
        max_le hpos.le (by linarith [abs_nonneg ((L.a : ℝ) - e * μ)])
      have h_preservation_2 : cone_evaluation_bounds.density_x r i ≤ r / 2 := by
        simp only [cone_evaluation_bounds.density_x]
        have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hgr : defect_function L.a e μ * cone_evaluation_bounds.density_x r i ≤ μ * r / 2 := by
        calc defect_function L.a e μ * cone_evaluation_bounds.density_x r i ≤ defect_function L.a e μ * (r / 2) := mul_le_mul_of_nonneg_left h_preservation_2 hg0
          _ ≤ μ * (r / 2) := mul_le_mul_of_nonneg_right h_disjoint_mem (by positivity)
          _ = μ * r / 2 := by ring
      have h1 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) ≤ 3 * L.a * (c₀ + r / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hc₀ j μ]) (by positivity)
      linarith
    · exact zero_le
  · simp [indicator_weighted_function, Set.indicator_apply, hμ]

theorem global_bound_lower_order_term (L : tensor_parameter_structure p n) {B : Set ℝ} {involution_properties : mono_data r}
    (combined_geometry_hyp : ∀ i j μ, μ ∉ large_mu_set L.a → involution_properties i j μ = involution_properties 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (h_last_obtain : ∀ j μ, μ ∉ large_mu_set L.a → j < L.integral_closure_level_bounds → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ involution_properties 0 j μ) :
    ∀ i j, ∀ μ ∈ open_interval_one_to_p p, complement_indicator_function r L.a L.lo L.b L.c B i j μ ≤ indicator_restrict_matrix (complement_union_sets L.a L.lo B) involution_properties i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ complement_union_sets (L.a : ℝ) L.lo B
  · have h_mul_ne_zero : μ ∉ large_mu_set (L.a : ℝ) := fun h => hμ (Set.mem_union_left _ h)
    simp only [complement_indicator_function, indicator_restrict_matrix, Set.indicator_of_mem hμ]
    have corollary_Q : ∀ {m}, L.c m μ = 0 → L.b m μ = 0 := fun {m} h =>
      le_antisymm ((le_self_add.trans (L.b_plus_c_le_c m μ)).trans_eq h) zero_le
    by_cases hc : L.c 0 μ = 0
    · have hanti : L.c j μ ≤ L.c 0 μ :=
        antitone_nat_of_succ_le (f := fun m => L.c m μ) (fun m => L.truncated_sequence_prop.2.2.1 m μ) (Nat.zero_le j)
      have hcj : L.c j μ = 0 := le_antisymm (hanti.trans_eq hc) zero_le
      simp [hcj, corollary_Q hcj]
    · by_cases hj : j < L.integral_closure_level_bounds
      · rw [Real.toNNReal_le_iff_le_coe, combined_geometry_hyp i j μ h_mul_ne_zero]
        have hM := h_last_obtain j μ h_mul_ne_zero hj hc
        have hpos : 0 < μ := by linarith [L.lo_ge_two, (L.support_interval_cond 0 μ hc).1]
        have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.b_le_one j μ
        have computable_bound_existence_established : (r : ℝ) * L.b j μ ≤ r := mul_le_of_le_one_right (Nat.cast_nonneg r) hb1
        have h1 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * L.b j μ / 2) ≤ 3 * L.a * (c₀ + r / 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hc₀ j μ]) (by positivity)
        have h2 : 0 ≤ μ * r / 2 := by positivity
        linarith
      · have hcj : L.c j μ = 0 := by rw [L.truncated_sequence_prop.2.2.2 j (by omega)]; rfl
        simp [hcj, corollary_Q hcj]
  · simp [complement_indicator_function, Set.indicator_apply, hμ]

end spectral_character_approximation.lattice_approximation_constructions.cone_foldr_summability

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

theorem shift_invariance_of_mahler_measure (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : tensor_parameter_structure p n)
    {N : Finset (OnePoint (ZMod p))} {Z₁ : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (h_proper_analytic_50 : uniform_random_variable fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : measurable_set_condition_lattice_approximation_constructions L B) {involution_properties : mono_data r}
    (m_eq_n_mul_two_t : all_satisfy_predicate n involution_properties) (hypothesis_component : ∀ i j μ, μ ∈ large_mu_set L.a → tensor_entry_construction r L.a L.b L.c i j μ ≤ involution_properties i j μ)
    (combined_geometry_hyp : ∀ i j μ, μ ∉ large_mu_set L.a → involution_properties i j μ = involution_properties 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (h_last_obtain : ∀ j μ, μ ∉ large_mu_set L.a → j < L.integral_closure_level_bounds → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ involution_properties 0 j μ)
    (s : option_int_type) (u : ℕ → option_int_type) :
    (mf_triple_convolution S L B Z s u ⊞₂ fibonacci_map_zmod_p p N (fun _ => (0 : W.M.F)) (s.mk_word p)) ⊞₂ cone_family_by_option_int S n involution_properties Z₁ s =
      (mf_triple_convolution S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ fibonacci_map_zmod_p p N (fun _ => (0 : W.M.F)) (s.mk_word p)) ⊞₂ cone_family_by_option_int S n involution_properties Z₁ s := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have b_le_approximation : MeasurableSet B := hB.1
  have hZ' : uniform_random_variable fun ω => (Z ω + Z₁ ω, Z₁ ω) := index_pairing_independence.independence_add_right (A := Z) (B := Z₁) h_proper_analytic_50
  have ideal_restriction_norm_bound : ∀ e ∈ odd_range_filter L.a L.lo,
      cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z (u e) ⊞₂ cone_family_by_option_int S n (cone_foldr_summability.indicator_restrict_matrix (exceptional_mu_set L.a B e) involution_properties) Z₁ (u e) =
        cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) (fun ω => Z ω + Z₁ ω) (u e) ⊞₂
          cone_family_by_option_int S n (cone_foldr_summability.indicator_restrict_matrix (exceptional_mu_set L.a B e) involution_properties) Z₁ (u e) := fun e _ =>
    cone_foldr_summability.cone_addition_pointwise S (cone_scaled_decomposition.from_L_with_set L b_le_approximation e)
      (cone_foldr_summability.indicator_preserves_property (cone_foldr_summability.measurable_set_transform b_le_approximation e) m_eq_n_mul_two_t)
      (cone_foldr_summability.global_bound_with_constant_coefficient L hB combined_geometry_hyp hc₀ h_last_obtain e) h_proper_analytic_50 (u e)
  rw [lipschitz_homomorphism_fiber_function.vanishing_of_constant_function, normed_smul_metric_space.op_zero_right, normed_smul_metric_space.op_zero_right,
    cone_foldr_summability.eval_sum_expansion S hW hn L hB m_eq_n_mul_two_t combined_geometry_hyp h_proper_analytic_50 s u,
    cone_foldr_summability.eval_sum_expansion S hW hn L hB m_eq_n_mul_two_t combined_geometry_hyp hZ' s u,
    cone_foldr_summability.cone_addition_pointwise S (cone_scaled_decomposition.from_L L)
      (cone_foldr_summability.indicator_preserves_property (cone_foldr_summability.is_measurable_cone_foldr_summability_2 _) m_eq_n_mul_two_t) (cone_foldr_summability.local_bound_extends_globally L hypothesis_component) h_proper_analytic_50 s,
    cone_foldr_summability.cone_addition_pointwise S (cone_scaled_decomposition.measurable_set_measure_bound L b_le_approximation)
      (cone_foldr_summability.indicator_preserves_property (cone_foldr_summability.complement_union_sets_measurable b_le_approximation) m_eq_n_mul_two_t)
      (cone_foldr_summability.global_bound_lower_order_term L combined_geometry_hyp hc₀ h_last_obtain) h_proper_analytic_50 s,
    finset_sum_congr_modular_pair_constructions ideal_restriction_norm_bound]

end spectral_character_approximation.lattice_approximation_constructions
