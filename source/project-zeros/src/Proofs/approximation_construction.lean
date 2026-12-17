module
public import Proofs.weighted_sum_construction_3
public import Proofs.tower_measure_compatibility
public import Proofs.locality_smoothed_measure
public import Proofs.sieve_equidistribution_estimate
public import Proofs.sieve_equidistribution_bound
public import Proofs.sieve_approximation_bounds_5
public import Proofs.multicomplex_approximation
public import Proofs.approximation_transfer_2
public import Proofs.monotone_approximability_radius
public import Proofs.crt_foldr_sum_identity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace approximation_algebraic_identities

theorem approximate_transitivity {Γ : Type} [Fintype Γ] {y y' y'' : approximation_data_field_sieve_construction w Γ} {e e' : ℝ} (h : corner_distance_structure y y' e)
    (h' : corner_distance_structure y' y'' e') : corner_distance_structure y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem distance_monotone {Γ : Type} [Fintype Γ] {y y' : approximation_data_field_sieve_construction w Γ} {e e' : ℝ} (h : corner_distance_structure y y' e) (he : e ≤ e') :
    corner_distance_structure y y' e' := fun X hX => (h X hX).trans he

theorem smul_finset_sum_distributes {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • span_of_finset_pairwise s x = span_of_finset_pairwise s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [normed_smul_metric_space.smul_dist_add, ih]

theorem smul_product_swap {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] {Γ' : Type}
    [Fintype Γ'] (c : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : uniform_fiber_cardinality f) (G : ∀ α, approximation_data_field_sieve_construction w (Γ α)) :
    corner_distance_structure (approximation_data_field_sieve_construction.smul c (preimage_2 f hf (approximation_data_field_sieve_construction.iInf_mem_x G))) (preimage_2 f hf (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul c (G α))) 0 := by
  intro X _
  show dist (c • span_of_finset_pairwise Finset.univ fun α => (G α).Y fun o => f (X o) α)
    (span_of_finset_pairwise Finset.univ fun α => c • (G α).Y fun o => f (X o) α) ≤ 0
  rw [smul_finset_sum_distributes, dist_self]

theorem injective_map_pi_approximation {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (f : Γ' → Γ) (hf : uniform_fiber_cardinality f) (z : Fin k → approximation_data_field_sieve_construction w Γ) :
    corner_distance_structure (matrix_word_data.to_multilinear_map hν pt t R fun v => preimage_2 f hf (z v)) (preimage_2 f hf (matrix_word_data.to_multilinear_map hν pt t R z)) 0 := by
  intro X _
  exact (dist_self _).le

theorem specific_injective_triple : matrix_word_data.good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem bounded_values_fin3 (i : Fin 3) : ∀ u : ℤ, example_values i = some u → |u| ≤ 2 := by
  intro u hu
  fin_cases i <;> simp [example_values] at hu <;> subst hu <;> norm_num

end approximation_algebraic_identities

open approximation_algebraic_identities in
theorem main_construction_approximation {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {m k : ℕ}
    {q q' : ℕ} [NeZero q] [NeZero q'] {a : Φ → ℕ → ℝ → ℝ≥0} (hst : ∀ φ, decreasing_truncated_sequence_prop sc.n (a φ))
    (ha : ∀ φ j μ, a φ j μ ≤ 1) (J : ∀ φ, w.field_sieve_data sc q (a φ))
    (main_conjunction_third_group_holds : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q)
    (nonvanishing_log_representation : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q') {ϖ : ℝ≥0} (h_open_condition : sc.T ≤ ϖ) (h_varpi_le_sc : (ϖ : ℝ) ≤ sc.G)
    {R' R₁ : ℕ} (hR' : (ϖ : ℝ) * sc.G ^ 2 ≤ R') (hR₁ : Fintype.card Φ * R' ≤ R₁) :
    corner_distance_structure (scaled_combination_filter ϖ R₁ fun v => sieve_equidistribution.indicator_map (fun _ : Φ × Fin (m + 1) => q') v (optional_nnreal_val k v)
        (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Φ × Fin (m + 1) => q) (optional_nnreal_val k v) fun α => J α.1))
      (preimage_2 (sieve_equidistribution.zmod_product_reindex fun _ : Φ × Fin (m + 1) => q')
        (matrix_word_data.equiv_is_valid (sieve_equidistribution.zmod_product_reindex fun _ : Φ × Fin (m + 1) => q'))
        (approximation_data_field_sieve_construction.iInf_mem_x fun φ => construct_from_J m k (J φ) q' ϖ R'))
      (zmod_equidistribution_main.sieve_decay_power sc 6) ∧
    ∀ v : option_int_type, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map (fun _ : Φ × Fin (m + 1) => q') v (optional_nnreal_val k v)
        (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Φ × Fin (m + 1) => q) (optional_nnreal_val k v) fun α => J α.1))) (R₁ / ϖ) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have h_varpi_ne_zero : (0 : ℝ) < ϖ := by linarith
  have h_varpi_pos : (0 : ℝ≥0) < ϖ := by exact_mod_cast h_varpi_ne_zero
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_aeval_eq_submodule : ∀ v : option_int_type, ((mk_renaming_perm v : ℝ≥0) : ℝ) + m + ((optional_nnreal_val k v : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro v
    cases v <;> simp [mk_renaming_perm, optional_nnreal_val] <;> linarith
  have card_bound_6 : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith
  have h_matrix_eq : R' ≤ R₁ := le_trans (Nat.le_mul_of_pos_left R' Fintype.card_pos) hR₁
  have hG' : sc.G ^ 2 ≤ (R' : ℝ) / ϖ := by
    rw [le_div_iff₀ h_varpi_ne_zero, mul_comm]
    exact hR'
  have hG₁ : sc.G ^ 2 ≤ (R₁ : ℝ) / ϖ :=
    hG'.trans (div_le_div_of_nonneg_right (by exact_mod_cast h_matrix_eq) h_varpi_ne_zero.le)
  refine ⟨?_, fun v boolean_component_weight => main_sieve_estimate.monotone_approximability_radius.bounded_coeff_monotone_increasing
    (sieve_equidistribution.secondary_sieve_bound (Q := fun _ : Φ × Fin (m + 1) => q) (Q' := fun _ : Φ × Fin (m + 1) => q') eval2_homogeneous_scaling_compatible_embedding_lifting v boolean_component_weight
      (optional_nnreal_val k v) (mk_renaming_perm v) (h_aeval_eq_submodule v) (fun α => J α.1) (fun _ => hq') (fun _ => nonvanishing_log_representation) hnm) hG₁⟩
  have hz : ∀ (i : Fin 3) (φ : Φ), approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i))
      (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (m + 1) => q') (example_values i) (optional_nnreal_val k (example_values i))
        (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Unit × Fin (m + 1) => q) (optional_nnreal_val k (example_values i)) fun _ => J φ)))
      ((R' : ℝ) / ϖ) (zmod_equidistribution_main.sieve_decay_power sc 5) := fun i φ =>
    main_sieve_estimate.monotone_approximability_radius.bounded_coeff_monotone_increasing
      (sieve_equidistribution.secondary_sieve_bound (Q := fun _ : Unit × Fin (m + 1) => q) (Q' := fun _ : Unit × Fin (m + 1) => q') eval2_homogeneous_scaling_compatible_embedding_lifting
        (example_values i) (bounded_values_fin3 i) (optional_nnreal_val k (example_values i)) (mk_renaming_perm (example_values i)) (h_aeval_eq_submodule _) (fun _ => J φ)
        (fun _ => hq') (fun _ => nonvanishing_log_representation) card_bound_6) hG'
  have h1 : ∀ v : option_int_type, corner_distance_structure
      (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map (fun _ : Φ × Fin (m + 1) => q') v (optional_nnreal_val k v)
        (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Φ × Fin (m + 1) => q) (optional_nnreal_val k v) fun α => J α.1)))
      (preimage_2 (sieve_equidistribution.zmod_product_reindex fun _ : Φ × Fin (m + 1) => q')
        (matrix_word_data.equiv_is_valid (sieve_equidistribution.zmod_product_reindex fun _ : Φ × Fin (m + 1) => q'))
        (approximation_data_field_sieve_construction.iInf_mem_x fun φ => approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (m + 1) => q') v (optional_nnreal_val k v)
          (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Unit × Fin (m + 1) => q) (optional_nnreal_val k v) fun _ => J φ)))) 0 := by
    intro v
    have e1 := sieve_equidistribution.transform_preserves_approximation (q' := fun _ : Φ × Fin (m + 1) => q') v (optional_nnreal_val k v)
      (chinese_remainder_product_identity (q := fun _ : Φ × Fin (m + 1) => q)
        (fun α => approximation_data_field_sieve_construction.smul (((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + optional_nnreal_val k v) (J α.1).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
    have e2 := sieve_equidistribution.tower_compatibility_across_q_qprime (q := fun _ : Φ × Fin (m + 1) => q) (q' := fun _ : Φ × Fin (m + 1) => q') v
      (optional_nnreal_val k v) (fun φ => approximation_data_field_sieve_construction.iInf_mem_x fun β : Unit × Fin (m + 1) =>
        approximation_data_field_sieve_construction.smul (((m - (β.2 : ℕ) : ℕ) : ℝ≥0) + optional_nnreal_val k v) (J φ).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
    have eval_rename_sum_inr_eq_aeval_map := corner_distance_structure.smul (mk_renaming_perm v) (approximate_transitivity e1 e2)
    have bounded_rational_projection_from_linear_map := approximate_transitivity eval_rename_sum_inr_eq_aeval_map (smul_product_swap (mk_renaming_perm v) _ (matrix_word_data.equiv_is_valid (sieve_equidistribution.zmod_product_reindex fun _ : Φ × Fin (m + 1) => q'))
      (fun φ => sieve_equidistribution.indicator_map (fun _ : Unit × Fin (m + 1) => q') v (optional_nnreal_val k v)
        (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Unit × Fin (m + 1) => q) (optional_nnreal_val k v) fun _ => J φ)))
    exact distance_monotone bounded_rational_projection_from_linear_map (by simp)
  have s2 := corner_distance_structure.smul 3 (corner_distance_structure.to_multilinear_map fin3_embedding_injective specific_injective_triple (by norm_num) h_varpi_pos R₁ fun i => h1 (example_values i))
  have main_theorem_chain_2_main_implication_chains := corner_distance_structure.smul 3 (injective_map_pi_approximation fin3_embedding_injective (1, 0) ϖ R₁ _
    (matrix_word_data.equiv_is_valid (sieve_equidistribution.zmod_product_reindex fun _ : Φ × Fin (m + 1) => q'))
    fun i => approximation_data_field_sieve_construction.iInf_mem_x fun φ => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (m + 1) => q') (example_values i)
      (optional_nnreal_val k (example_values i)) (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Unit × Fin (m + 1) => q) (optional_nnreal_val k (example_values i)) fun _ => J φ)))
  have main_theorem_chain_3_main_implication_chains := corner_distance_structure.smul 3 (corner_distance_structure.preimage_2 (matrix_word_data.equiv_is_valid (sieve_equidistribution.zmod_product_reindex fun _ : Φ × Fin (m + 1) => q'))
    (approximation_bound_composite fin3_embedding_injective specific_injective_triple (by norm_num) h_varpi_pos hR₁ _ fun i φ => hz i φ))
  have hypotheses_implication_chain := smul_product_swap 3 _ (matrix_word_data.equiv_is_valid (sieve_equidistribution.zmod_product_reindex fun _ : Φ × Fin (m + 1) => q'))
    (fun φ => matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R' fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i))
      (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (m + 1) => q') (example_values i) (optional_nnreal_val k (example_values i))
        (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Unit × Fin (m + 1) => q) (optional_nnreal_val k (example_values i)) fun _ => J φ)))
  refine distance_monotone (approximate_transitivity (approximate_transitivity (approximate_transitivity s2 main_theorem_chain_2_main_implication_chains) main_theorem_chain_3_main_implication_chains) hypotheses_implication_chain) ?_
  obtain ⟨le_two_pow_T, choice_2_aI1_n1_le_k0_2T, -, -, -, -⟩ := sieve_equidistribution.approximation_bounds.chain_of_inequalities_approximation_bounds_3 eval2_homogeneous_scaling_compatible_embedding_lifting
  have h_e_sq_le_iterate : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by rw [sieve_equidistribution.approximation_bounds.auxiliary_expression_equals_decay_power]; exact Real.rpow_nonneg (by linarith) _
  have h_reindex_eq : 1 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    rw [sieve_equidistribution.approximation_bounds.auxiliary_expression_equals_decay_power, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hinv : 1 / (ϖ : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) h_open_condition
  have hC : (Fintype.card Φ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hnm
    exact_mod_cast Fintype.card_le_of_surjective Prod.fst fun φ => ⟨(φ, 0), rfl⟩
  have valuation_compat_3 : (0 : ℝ) ≤ Fintype.card Φ := Nat.cast_nonneg _
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 ≤ 1 / (ϖ : ℝ) := by positivity
  have m1 : zmod_equidistribution_main.sieve_decay_power sc 5 * Fintype.card Φ ≤ zmod_equidistribution_main.sieve_decay_power sc 6 / 200 := by
    nlinarith [mul_le_mul_of_nonneg_left hC h_e_sq_le_iterate]
  have double_poly_map : 1 / (ϖ : ℝ) * Fintype.card Φ ≤ zmod_equidistribution_main.sieve_decay_power sc 6 / 200 := by
    nlinarith [mul_le_mul_of_nonneg_left hC kernel_preservation_bounded_height_polynomials_and_eigenform_exi, mul_le_mul_of_nonneg_right (hinv.trans h_reindex_eq)
      (le_trans zero_le_one (le_trans (by exact_mod_cast Fintype.card_pos) hC))]
  have nonzero_weight_existence_main_implication_chains_2 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by rw [sieve_equidistribution.approximation_bounds.auxiliary_expression_equals_decay_power]; exact Real.rpow_nonneg (by linarith) _
  have hd : (2 : ℝ) / ϖ = 2 * (1 / ϖ) := by ring
  have hd' : (22 : ℝ) / ϖ = 22 * (1 / ϖ) := by ring
  push_cast
  rw [hd, hd']
  nlinarith [hinv, choice_2_aI1_n1_le_k0_2T]

end spectral_character_approximation.normalization_structure
