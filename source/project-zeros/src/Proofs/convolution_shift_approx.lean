module

public import Proofs.multidimensional_sieve_approximation
public import Proofs.box_character_product
public import Proofs.modular_approximation_bounds
public import Proofs.cone_cross_entropy_bound
public import Proofs.equidistribution_linear_independence
public import Proofs.approximation_error_bound_2
public import Proofs.ratio_approximation_bound
public import Proofs.hash_encoding_fourier_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.convolution_shift_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation

private theorem convolution_shift_decomposition {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}
    (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (h : ∀ m, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (v : ℤ) :
    cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ (((v : ZMod p)) : OnePoint (ZMod p)) =
      mollifier_function_construction S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ mollifier_function_construction S n c E₂ := by
  rw [cone_image_modular_invariance S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

open Classical in
theorem main_approximation_existence_convolution_shift_approximation (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ s : ℤ, (|s| : ℝ) ≤ H →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
      sc.ω.weight_exception_sum_bound (sc.T ^ c₁)⁻¹ fun P => ∀ (h_card_bound_8 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), valid_modular_assignment sc.τ E (fun α => lift_vec_to_O fun o => zmod_shift_add (B' o) (Z o) α) →
          (∀ v : Fin k, ∃ exists_derivative_operator : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 exists_derivative_operator ∧
            dist (w.A.field_map P ((box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) N).Y (shifted_pair B' Z)))
              ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ (Sum.elim
                (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
                  ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
                (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ exists_derivative_operator)) ≤
              (sc.T ^ c₁)⁻¹) ∧
          (∃ block_index_injection : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 block_index_injection ∧
            dist (w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B')))
              ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ (Sum.elim
                (fun π => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (truncate_at_j sc.n fun _ => 1) (E (e.lo π)))
                (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (truncate_at_j sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ block_index_injection)) ≤
              (sc.T ^ c₁)⁻¹) ∧
          (dist (w.A.field_map P ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o))))
              ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ (Sum.elim
                (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
                  (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
                (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤
              (sc.T ^ c₁)⁻¹) := by
  obtain ⟨combined_param, hA⟩ := spectral_character_approximation.global_zeta_properties.approximation_error_bound_3.main_approximation_theorem_approximation_error_bound_2 (c₁ + 2)
  obtain ⟨conditional_weight_function, hP⟩ := spectral_character_approximation.global_zeta_properties.ratio_approximation_bounds.main_approximation_bound_ratio_approximation_bounds (c₁ + 2)
  obtain ⟨nat_seq_to_real_seq, hI⟩ := spectral_character_approximation.global_zeta_properties.measure_hash_encoding_bounds.main_hash_finding_theorem (c₁ + 2)
  refine ⟨max combined_param (max conditional_weight_function nat_seq_to_real_seq), ?_⟩
  intro c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS J k ν hk hν s hs B' Z hU
  have hermitian_matrix_eq : combined_param ≤ c := le_trans (le_max_left _ _) hc
  have next_witness : conditional_weight_function ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_is_integral_16 : nat_seq_to_real_seq ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_dep : uniform_random_variable fun o => zmod_shift_add (B' o) (Z o) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (box_pair_to_product_map (Q := Q) (N := N)) _ hU
  have h_log_le_4 : Loc B' := hU.1.comp Prod.fst
  have h1 := fun v (_ : v ∈ (Finset.univ : Finset (Fin k))) =>
    hP c next_witness w sc g hR hG e st m l L q₀ N Q H hCS J (ν v) (hν v) B' Z hU
  have h2 := hI c h_is_integral_16 w sc g hR hG e st m l L q₀ N Q H hCS B' Z hU
  have h3 := (hA c hermitian_matrix_eq w sc g hR hG e st m l L q₀ N Q H hCS J s hs _ h_dep).2
  have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω
    (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_condition_finset_sum (ω := sc.ω) Finset.univ (fun _ => (sc.T ^ (c₁ + 2))⁻¹) _ h1) h2) h3
  have aeval_homogeneous_scaling_span_integrality_transcendence : (sc.T ^ (c₁ + 2))⁻¹ ≤ (sc.T ^ c₁)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have h_length_bound_2 : (k : ℝ) ≤ sc.T := by
    refine hk.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have transfer_prop_a : ((k : ℝ) + 2) * (sc.T ^ 2)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith
  have hy : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
  have hsplit : (sc.T ^ (c₁ + 2))⁻¹ = (sc.T ^ c₁)⁻¹ * (sc.T ^ 2)⁻¹ := by rw [pow_add, mul_inv]
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω cubic_diophantine_bound_for_helper_fn ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsplit]
    have := mul_le_mul_of_nonneg_right transfer_prop_a hy
    nlinarith
  rintro P - ⟨⟨boolean_component_weight, hi⟩, hh⟩ h_card_bound_8 _ E hE
  have := (w.core P).dense
  have almost_every : ∀ (π : Pl) (t : ℤ),
      cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
        (((t : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) =
      mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e.up π)) (fun ω => E (e.up π) ω + ((t : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
          E (e.lo π) ω) ⊞₂ mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e.lo π)) (E (e.lo π)) := by
    intro π t
    have kernel_nonzero_2 : e.up π ≠ e.lo π := fun h => by
      have := e.injective h
      simp at this
    have hst : ∀ α, decreasing_truncated_sequence_prop sc.n (st α) := fun α =>
      ⟨(hCS.iterative_join α).1, (hCS.iterative_join α).2.1, (hCS.iterative_join α).2.2.1,
        fun j hj => (hCS.iterative_join α).2.2.2 j (le_trans hCS.depth hj)⟩
    exact convolution_shift_decomposition (w.sys P h_card_bound_8) (hst _) (hst _) (fun j μ _ => (hCS.span_abbrev π j μ).2.1)
      (entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence.equidistributed_pair_iff (E := E) hE.1 kernel_nonzero_2) t
  refine ⟨fun v => ?_, ?_, ?_⟩
  · refine ⟨kernel_quotient_path_construction (w.core P).W' B', stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer (W_Z_satisfies_predicate h_log_le_4) h_log_le_4, ?_⟩
    simp only [almost_every]
    exact (boolean_component_weight v (Finset.mem_univ v) h_card_bound_8 E hE).trans aeval_homogeneous_scaling_span_integrality_transcendence
  · obtain ⟨block_index_injection, explicit_5x5_matrix, hd⟩ := hi h_card_bound_8 E hE
    exact ⟨block_index_injection, explicit_5x5_matrix, hd.trans aeval_homogeneous_scaling_span_integrality_transcendence⟩
  · simp only [almost_every]
    exact (hh h_card_bound_8 E hE).trans aeval_homogeneous_scaling_span_integrality_transcendence

end spectral_character_approximation.global_zeta_properties.convolution_shift_approximation
