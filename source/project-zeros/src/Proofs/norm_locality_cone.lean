module

public import Proofs.cone_indicator_filter
public import Proofs.shifted_filter_coefficients
public import Proofs.approximation_transfer_2
public import Proofs.multicomplex_approximation
public import Proofs.independent_rename_partition
public import Proofs.good_regime_eventual_bounds
public import Proofs.ball_truncation_lattice
public import Proofs.lift_approximation
public import Proofs.kernel_equivariance_local
public import Proofs.entropy_dependence_restriction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.norm_locality_cone_indicator

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.Filter.sieve_filter_construction


variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem norm_equals_distance_to_zero (p : w.A.M.F) : norm_from_origin p = dist p 0 := by
  rw [← dist_op_right (0 : w.A.M.F) p, midpoint_zero_left, dist_comm]

theorem entropy_of_empty_set_is_zero_norm_locality_cone_indicator : H (coordinate_projection_probabilistic_independence_bounds (∅ : Finset pair_index_type_entropy_decomposition_determinant)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset pair_index_type_entropy_decomposition_determinant)) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))),
      (probability_x fun ω => coordinate_projection_probabilistic_independence_bounds (∅ : Finset pair_index_type_entropy_decomposition_determinant) ω = c) = 1 := by
    intro c
    have : (fun ω => coordinate_projection_probabilistic_independence_bounds (∅ : Finset pair_index_type_entropy_decomposition_determinant) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [probability_x]
  simp [hs]

theorem zero_is_local {Γ : Type} (Z : product_finite_type → Γ) : stabilizer_of_coloring Z (0 : w.A.M.F) := entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds Z

theorem scaling_zero_gives_zero (θ : ℝ≥0) : norm_from_origin (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (0 : w.A.M.F)) = 0 := by
  have hB : (partition_block.identity_basis (∅ : Finset pair_index_type_entropy_decomposition_determinant)).Is (coordinate_projection_probabilistic_independence_bounds (∅ : Finset pair_index_type_entropy_decomposition_determinant)) := by
    rw [independent_family_measure.is_iff_ker_eq_independent_family_measure_3]
    ext a b
    unfold entropy_decomposition_determinant.rescaled_eta
    exact Iff.rfl
  rw [eq_G_minus hB (zero_is_local _) θ]
  have hneg : norm_from_origin (indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant (∅ : Finset pair_index_type_entropy_decomposition_determinant)) = 0 := by
    have h2 := (satisfies_with_energy (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (∅ : Finset pair_index_type_entropy_decomposition_determinant)).2
    rw [entropy_of_empty_set_is_zero_norm_locality_cone_indicator] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant (partition_block.identity_basis (∅ : Finset pair_index_type_entropy_decomposition_determinant)) = indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant ∅ := by
    simp [partition_block.tag_negate, partition_block.identity_basis]
  refine le_antisymm ?_ (norm_nonneg_normed_cone_structure_3 _)
  calc norm_from_origin (preserves_truncation (coordinate_projection_probabilistic_independence_bounds ∅) (0 ⊞₂ θ • partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant (partition_block.identity_basis ∅)))
      ≤ norm_from_origin (0 ⊞₂ θ • partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant (partition_block.identity_basis (∅ : Finset pair_index_type_entropy_decomposition_determinant))) := Lift.entropy_inequality_via_independence _ _
    _ ≤ norm_from_origin (0 : w.A.M.F) + norm_from_origin (θ • partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant (partition_block.identity_basis (∅ : Finset pair_index_type_entropy_decomposition_determinant))) :=
        entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.norm_subadditive_norm_group_action_properties _ _
    _ = 0 := by rw [norm_zero_normed_cone_structure_3, norm_smul_nnreal, hB', hneg]; simp

theorem scaling_reduces_norm (θ : ℝ≥0) {Γ : Type} {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {u : w.A.M.F} (hu : stabilizer_of_coloring Z u) :
    norm_from_origin (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ u) ≤ norm_from_origin u := by
  have h1 := flow_is_contraction (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (hu.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer one_point_weighted_sum_probabilistic_independence_bounds) ((zero_is_local (w := w) Z).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer one_point_weighted_sum_probabilistic_independence_bounds) θ
  have h2 := dist_triangle (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ u) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ 0) 0
  rw [norm_equals_distance_to_zero, norm_equals_distance_to_zero]
  rw [← norm_equals_distance_to_zero (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ 0), scaling_zero_gives_zero] at h2
  rw [← norm_equals_distance_to_zero u] at h1 ⊢
  linarith

theorem zero_satisfies_bound_norm_locality_cone_indicator (R : ℝ) (hR : 0 ≤ R) : step_function_threshold_probabilistic_independence_bounds (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, show -R ≤ 0 by linarith]
  · intro a ha
    simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, show ¬ a ≤ 0 by intro h; linarith]

theorem specific_vector_property : matrix_word_data.good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem sum_of_zeros_is_zero {σ : Type} (s : Finset σ) : span_of_finset_pairwise s (fun _ => (0 : w.A.M.F)) = 0 := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, midpoint_zero_left]

theorem norm_of_sum_triangle_inequality {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    norm_from_origin (span_of_finset_pairwise s u) ≤ ∑ i ∈ s, norm_from_origin (u i) := by
  have h := dist_weighted_avg_le_sum_dist s u (fun _ => (0 : w.A.M.F))
  rw [sum_of_zeros_is_zero] at h
  rw [norm_equals_distance_to_zero]
  simpa [← norm_equals_distance_to_zero] using h
theorem approximation_error_bound_norm_locality_cone_indicator {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ) (z : option_int_type → approximation_data_field_sieve_construction w Γ)
    {F : ℝ} (hz : ∀ v (X : product_finite_type → Γ), uniform_random_variable X → norm_from_origin ((z v).Y X) ≤ F) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    norm_from_origin ((scaled_combination_filter ϖ R z).Y X) ≤ 3 * ((4 * F + 2 / ϖ) + 22 / ϖ) := by
  have h1 : matrix_word_data.corner_distance_structure (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (z (example_values i)))
      (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R fun _ => matrix_word_data.zero_2) (4 * F + 2 / ϖ) := by
    refine matrix_word_data.corner_distance_structure.to_multilinear_map fin3_embedding_injective specific_vector_property (by norm_num) hϖ R (fun i Y hY => ?_)
    show dist (mk_renaming_perm (example_values i) • (z (example_values i)).Y Y) 0 ≤ 4 * F
    rw [← norm_equals_distance_to_zero, norm_smul_nnreal]
    have hc : (mk_renaming_perm (example_values i) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [mk_renaming_perm, example_values] <;> norm_num
    have hF := hz (example_values i) Y hY
    have h0 := norm_nonneg_normed_cone_structure_3 ((z (example_values i)).Y Y)
    nlinarith [NNReal.coe_nonneg (mk_renaming_perm (example_values i))]
  have h2 : matrix_word_data.corner_distance_structure (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R fun _ => (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Γ)) matrix_word_data.zero_2
      (2 * 0 + 22 / ϖ) := by
    refine matrix_word_data.approximation_bound_single fin3_embedding_injective specific_vector_property (by norm_num) hϖ matrix_word_data.zero_2 (fun Y hY => ?_)
    exact ⟨0, zero_satisfies_bound_norm_locality_cone_indicator _ (by positivity), by simp [matrix_word_data.zero_2]⟩
  have e1 := h1 X hX
  have e2 := h2 X hX
  show norm_from_origin ((3 : ℝ≥0) • (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R _).Y X) ≤ _
  rw [norm_smul_nnreal, norm_equals_distance_to_zero]
  have eval_rename_sum_inr_eq_aeval_map := dist_triangle ((matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (z (example_values i))).Y X)
    ((matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R fun _ => (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Γ)).Y X) 0
  have : (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Γ).Y X = 0 := rfl
  rw [this] at e2
  push_cast
  linarith

theorem locality_preserved_under_map_norm_locality_cone_indicator {Γ Δ : Type} {X : product_finite_type → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (fun o => f (X o)) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun a b h => congrArg f (hI h)⟩

theorem logarithmic_norm_bound {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    norm_from_origin ((make_filter_object (w := w) m v T).Y X) ≤ m * √(Real.log (Fintype.card Γ)) := by
  show norm_from_origin (span_of_finset_pairwise (Finset.range m) fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (T (X o))) ≤ _
  refine (norm_of_sum_triangle_inequality _ _).trans ?_
  have hi : ∀ i, norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (T (X o))) ≤ √(Real.log (Fintype.card Γ)) := by
    intro i
    have hl := locality_preserved_under_map_norm_locality_cone_indicator hX.1 (fun x => filter_truncation v i (T x))
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _), norm_sq_W_eq_H hl]
    apply Real.sqrt_le_sqrt
    rw [← uniform_random_variable.H hX]
    exact entropy_deterministic_map hX.1 (fun a b h => by simp [h])
  calc ∑ i ∈ Finset.range m, norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (T (X o)))
      ≤ ∑ _i ∈ Finset.range m, √(Real.log (Fintype.card Γ)) := Finset.sum_le_sum fun i _ => hi i
    _ = m * √(Real.log (Fintype.card Γ)) := by simp

theorem cardinality_bound_injective_map_norm_locality_cone_indicator {κ m N : ℕ} [NeZero N] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (hinj : Function.Injective (lifted_eval 𝓔 N))
    {pairwise_ord_bounded : ℝ} (h_lifted_eval_bound : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) (h0 : 0 ≤ pairwise_ord_bounded) :
    (Fintype.card (lifted_state 𝓔 N) : ℝ) ≤ (2 * pairwise_ord_bounded + 1) ^ (κ * (m + 1)) := by
  set M : ℤ := ⌊pairwise_ord_bounded⌋ with hM
  have hmem : ∀ x α, lifted_eval 𝓔 N x α ∈ Finset.Icc (-M) M := by
    intro x α
    have h := abs_le.mp (h_lifted_eval_bound x α)
    rw [Finset.mem_Icc]
    constructor
    · have : -(lifted_eval 𝓔 N x α) ≤ M := Int.le_floor.mpr (by push_cast; linarith)
      linarith
    · exact Int.le_floor.mpr h.2
  let f : lifted_state 𝓔 N → (is_norm_on_R2 κ m → ↥(Finset.Icc (-M) M)) := fun x α => ⟨lifted_eval 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    have := congrFun hxy α
    simpa [f] using congrArg Subtype.val this
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc] at hc
  have omega1_relation : 0 ≤ M := Int.floor_nonneg.mpr h0
  have h_integral : (M : ℝ) ≤ pairwise_ord_bounded := Int.floor_le pairwise_ord_bounded
  have hcard : Fintype.card (is_norm_on_R2 κ m) = κ * (m + 1) := by simp [is_norm_on_R2]
  rw [hcard] at hc
  calc (Fintype.card (lifted_state 𝓔 N) : ℝ) ≤ (((M + 1 - -M).toNat ^ (κ * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ((2 * M + 1 : ℤ) : ℝ) ^ (κ * (m + 1)) := by
        push_cast
        congr 1
        have : (M + 1 - -M).toNat = ((2 * M + 1 : ℤ)).toNat := by ring_nf
        rw [this]
        have h2 : (0 : ℤ) ≤ 2 * M + 1 := by omega
        rw [show (((2 * M + 1).toNat : ℕ) : ℝ) = (((2 * M + 1).toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg h2]
        push_cast
        ring
    _ ≤ (2 * pairwise_ord_bounded + 1) ^ (κ * (m + 1)) := by
        have h_max_pos : (0 : ℝ) ≤ M := by exact_mod_cast omega1_relation
        apply pow_le_pow_left₀ (by push_cast; linarith)
        push_cast; linarith


theorem cone_indicator_measure_bound (g : Parameters) (i₀ kl uniform_zero_bound m j : ℕ) (μ : ℝ) :
    Cone.truncate_at_j m ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator 1) j μ ≤ 1 := by
  unfold Cone.truncate_at_j
  split_ifs
  · by_cases h : μ ∈ filter_union_over_range g i₀ kl uniform_zero_bound
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · simp

theorem set_is_measurable_norm_locality_cone_indicator (g : Parameters) (i₀ kl uniform_zero_bound : ℕ) : MeasurableSet (filter_union_over_range g i₀ kl uniform_zero_bound) :=
  Finset.measurableSet_biUnion _ fun i _ => by unfold Parameters.pairing_map; exact measurableSet_Ioc

theorem cone_indicator_measurable_norm_locality_cone_indicator (g : Parameters) (i₀ kl uniform_zero_bound m j : ℕ) :
    Measurable (Cone.truncate_at_j m ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator 1) j) := by
  unfold Cone.truncate_at_j
  split_ifs
  · exact measurable_const.indicator (set_is_measurable_norm_locality_cone_indicator g i₀ kl uniform_zero_bound)
  · exact measurable_const

theorem mem_set_from_Ico_range {g : Parameters} {i₀ kl uniform_zero_bound i : ℕ} (hi : i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound)) {μ : ℝ}
    (hμ : μ ∈ g.pairing_map i) : μ ∈ filter_union_over_range g i₀ kl uniform_zero_bound :=
  Set.mem_iUnion₂.2 ⟨i, hi, hμ⟩

theorem cone_indicator_in_range {g : Parameters} {i₀ kl uniform_zero_bound : ℕ} (exists_compatible_beta : kl ≤ i₀) (m : ℕ) :
    (filter_coefficient_and_approximation.shifted_filter_def g i₀ kl uniform_zero_bound).consistent_weighting (Cone.truncate_at_j m ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator 1)) := by
  refine ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · have hi' : i < kl + uniform_zero_bound := hi
    rw [filter_coefficient_and_approximation.shifted_filter_index_shift] at hμ hμ'
    have hmem : i + (i₀ - kl) ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound) := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have h1 := mem_set_from_Ico_range hmem hμ
    have h2 := mem_set_from_Ico_range hmem hμ'
    unfold Cone.truncate_at_j
    split_ifs
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      rfl
    · rfl
  · have hn : μ ∉ filter_union_over_range g i₀ kl uniform_zero_bound := by
      intro h
      obtain ⟨i', hi', hμ'⟩ := Set.mem_iUnion₂.1 h
      have hi'' := Finset.mem_Ico.1 hi'
      have h3 := hμ (i' - (i₀ - kl)) (by show i' - (i₀ - kl) < kl + uniform_zero_bound; omega)
      rw [filter_coefficient_and_approximation.shifted_filter_index_shift, Nat.sub_add_cancel hi''.1] at h3
      exact h3 hμ'
    unfold Cone.truncate_at_j
    split_ifs
    · exact Set.indicator_of_notMem hn _
    · rfl

theorem cone_indicator_cardinality_bound {g : Parameters} {m n i₀ kl uniform_zero_bound : ℕ} {ε : ℝ} (hmn : m ≤ n) (exists_compatible_beta : kl ≤ i₀)
    (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1 / 10) (h_coeff_integrality : uniform_zero_bound = ⌈Real.log 2 / g.η⌉₊) (kl_lower_bound : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    weighted_integral_sum_additive_combinatorics_sieve n (Cone.truncate_at_j m ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator 1))
      (Cone.truncate_at_j m ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator 1)) ≤ m * ε⁻¹ := by
  have pred_trace : weighted_integral_sum_additive_combinatorics_sieve n (Cone.truncate_at_j m ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator 1))
      (Cone.truncate_at_j m ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator 1)) =
      weighted_integral_sum_additive_combinatorics_sieve m (Cone.truncate_at_j m ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator 1))
        (Cone.truncate_at_j m ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator 1)) := by
    unfold weighted_integral_sum_additive_combinatorics_sieve
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : ¬ j < m := by simpa using hj
    simp [Cone.truncate_at_j, hj']
  rw [pred_trace]
  refine (bilinear_form_bound_additive_combinatorics_sieve_3 (cone_indicator_in_range exists_compatible_beta m) (cone_indicator_measure_bound g i₀ kl uniform_zero_bound m)
    (cone_indicator_measurable_norm_locality_cone_indicator g i₀ kl uniform_zero_bound m)).trans ?_
  have hη := g.h_eta_pos_4
  have h_last_bound_3 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by
    rw [le_inv_comm₀ (by norm_num) hε]; linarith)
  have h_epsilon_eq_inv : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  have l_ne_one : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have linear_le_tower : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h_log_two_nonneg_3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
    rw [kl_lower_bound]
    exact Nat.ceil_lt_add_one (div_nonneg h_last_bound_3 hη.le)
  have norm_inv_two_complex_le_one : (uniform_zero_bound : ℝ) < Real.log 2 / g.η + 1 := by
    rw [h_coeff_integrality]
    exact Nat.ceil_lt_add_one (div_nonneg h_log_two_nonneg_3 hη.le)
  have eta_le_one := g.eta_bound_7
  have hK : ((filter_coefficient_and_approximation.shifted_filter_def g i₀ kl uniform_zero_bound).K : ℝ) * (filter_coefficient_and_approximation.shifted_filter_def g i₀ kl uniform_zero_bound).η ≤ ε⁻¹ := by
    show ((kl + uniform_zero_bound : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  exact mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg m)

end spectral_character_approximation.norm_locality_cone_indicator
