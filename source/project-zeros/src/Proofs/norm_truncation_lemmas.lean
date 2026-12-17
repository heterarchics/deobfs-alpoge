module

public import Proofs.zmod_tuple_bijections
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

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

section Helpers

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

private lemma norm_eq_dist_zero_sieve_constructions (p : w.A.M.F) : norm_from_origin p = dist p 0 := by
  rw [← dist_op_right (0 : w.A.M.F) p, midpoint_zero_left, dist_comm]

private lemma h_empty_set_zero : H (coordinate_projection_probabilistic_independence_bounds (∅ : Finset pair_index_type_entropy_decomposition_determinant)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset pair_index_type_entropy_decomposition_determinant)) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))),
      (probability_x fun ω => coordinate_projection_probabilistic_independence_bounds (∅ : Finset pair_index_type_entropy_decomposition_determinant) ω = c) = 1 := by
    intro c
    have : (fun ω => coordinate_projection_probabilistic_independence_bounds (∅ : Finset pair_index_type_entropy_decomposition_determinant) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [probability_x]
  simp [hs]

private lemma zero_map_satisfies {Γ : Type} (Z : product_finite_type → Γ) : stabilizer_of_coloring Z (0 : w.A.M.F) := entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds Z

private lemma tow_zero (θ : ℝ≥0) : norm_from_origin (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (0 : w.A.M.F)) = 0 := by
  have hB : (partition_block.identity_basis (∅ : Finset pair_index_type_entropy_decomposition_determinant)).Is (coordinate_projection_probabilistic_independence_bounds (∅ : Finset pair_index_type_entropy_decomposition_determinant)) := by
    rw [independent_family_measure.is_iff_ker_eq_independent_family_measure_3]
    ext a b
    unfold entropy_decomposition_determinant.rescaled_eta
    exact Iff.rfl
  rw [eq_G_minus hB (zero_map_satisfies _) θ]
  have hneg : norm_from_origin (indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant (∅ : Finset pair_index_type_entropy_decomposition_determinant)) = 0 := by
    have h2 := (satisfies_with_energy (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (∅ : Finset pair_index_type_entropy_decomposition_determinant)).2
    rw [h_empty_set_zero] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant (partition_block.identity_basis (∅ : Finset pair_index_type_entropy_decomposition_determinant)) = indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant ∅ := by
    simp [partition_block.tag_negate, partition_block.identity_basis]
  refine le_antisymm ?_ (norm_nonneg_normed_cone_structure_3 _)
  calc norm_from_origin (preserves_truncation (coordinate_projection_probabilistic_independence_bounds ∅) (0 ⊞₂ θ • partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant (partition_block.identity_basis ∅)))
      ≤ norm_from_origin (0 ⊞₂ θ • partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant (partition_block.identity_basis (∅ : Finset pair_index_type_entropy_decomposition_determinant))) := Lift.entropy_inequality_via_independence _ _
    _ ≤ norm_from_origin (0 : w.A.M.F) + norm_from_origin (θ • partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant (partition_block.identity_basis (∅ : Finset pair_index_type_entropy_decomposition_determinant))) :=
        entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.norm_subadditive_norm_group_action_properties _ _
    _ = 0 := by rw [norm_zero_normed_cone_structure_3, norm_smul_nnreal, hB', hneg]; simp

private lemma tower_truncation_norm_le (θ : ℝ≥0) {Γ : Type} {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {u : w.A.M.F} (hu : stabilizer_of_coloring Z u) :
    norm_from_origin (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ u) ≤ norm_from_origin u := by
  have h1 := flow_is_contraction (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (hu.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer one_point_weighted_sum_probabilistic_independence_bounds) ((zero_map_satisfies (w := w) Z).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer one_point_weighted_sum_probabilistic_independence_bounds) θ
  have h2 := dist_triangle (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ u) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ 0) 0
  rw [norm_eq_dist_zero_sieve_constructions, norm_eq_dist_zero_sieve_constructions]
  rw [← norm_eq_dist_zero_sieve_constructions (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ 0), tow_zero] at h2
  rw [← norm_eq_dist_zero_sieve_constructions u] at h1 ⊢
  linarith

private lemma zero_norm_le_radius (R : ℝ) (hR : 0 ≤ R) : step_function_threshold_probabilistic_independence_bounds (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, show -R ≤ 0 by linarith]
  · intro a ha
    simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, show ¬ a ≤ 0 by intro h; linarith]

private lemma evaluation_at_one_zero : matrix_word_data.good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

private lemma finset_sum_zero_eq_zero {σ : Type} (s : Finset σ) : span_of_finset_pairwise s (fun _ => (0 : w.A.M.F)) = 0 := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, midpoint_zero_left]

private lemma finset_sum_norm_triangle {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    norm_from_origin (span_of_finset_pairwise s u) ≤ ∑ i ∈ s, norm_from_origin (u i) := by
  have h := dist_weighted_avg_le_sum_dist s u (fun _ => (0 : w.A.M.F))
  rw [finset_sum_zero_eq_zero] at h
  rw [norm_eq_dist_zero_sieve_constructions]
  simpa [← norm_eq_dist_zero_sieve_constructions] using h

private lemma approximation_norm_bound_sieve_constructions {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ) (z : option_int_type → approximation_data_field_sieve_construction w Γ)
    {F : ℝ} (hz : ∀ v (X : product_finite_type → Γ), uniform_random_variable X → norm_from_origin ((z v).Y X) ≤ F) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    norm_from_origin ((scaled_combination_filter ϖ R z).Y X) ≤ 3 * ((4 * F + 2 / ϖ) + 22 / ϖ) := by
  have h1 : matrix_word_data.corner_distance_structure (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (z (example_values i)))
      (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R fun _ => matrix_word_data.zero_2) (4 * F + 2 / ϖ) := by
    refine matrix_word_data.corner_distance_structure.to_multilinear_map fin3_embedding_injective evaluation_at_one_zero (by norm_num) hϖ R (fun i Y hY => ?_)
    show dist (mk_renaming_perm (example_values i) • (z (example_values i)).Y Y) 0 ≤ 4 * F
    rw [← norm_eq_dist_zero_sieve_constructions, norm_smul_nnreal]
    have hc : (mk_renaming_perm (example_values i) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [mk_renaming_perm, example_values] <;> norm_num
    have hF := hz (example_values i) Y hY
    have h0 := norm_nonneg_normed_cone_structure_3 ((z (example_values i)).Y Y)
    nlinarith [NNReal.coe_nonneg (mk_renaming_perm (example_values i))]
  have h2 : matrix_word_data.corner_distance_structure (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R fun _ => (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Γ)) matrix_word_data.zero_2
      (2 * 0 + 22 / ϖ) := by
    refine matrix_word_data.approximation_bound_single fin3_embedding_injective evaluation_at_one_zero (by norm_num) hϖ matrix_word_data.zero_2 (fun Y hY => ?_)
    exact ⟨0, zero_norm_le_radius _ (by positivity), by simp [matrix_word_data.zero_2]⟩
  have e1 := h1 X hX
  have e2 := h2 X hX
  show norm_from_origin ((3 : ℝ≥0) • (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R _).Y X) ≤ _
  rw [norm_smul_nnreal, norm_eq_dist_zero_sieve_constructions]
  have eval_rename_sum_inr_eq_aeval_map := dist_triangle ((matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (z (example_values i))).Y X)
    ((matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R fun _ => (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Γ)).Y X) 0
  have : (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Γ).Y X = 0 := rfl
  rw [this] at e2
  push_cast
  linarith

private lemma composition_preserves_loc {Γ Δ : Type} {X : product_finite_type → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (fun o => f (X o)) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun a b h => congrArg f (hI h)⟩

private lemma construction_norm_log_bound_sieve_constructions {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    norm_from_origin ((make_filter_object (w := w) m v T).Y X) ≤ m * √(Real.log (Fintype.card Γ)) := by
  show norm_from_origin (span_of_finset_pairwise (Finset.range m) fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (T (X o))) ≤ _
  refine (finset_sum_norm_triangle _ _).trans ?_
  have hi : ∀ i, norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (T (X o))) ≤ √(Real.log (Fintype.card Γ)) := by
    intro i
    have hl := composition_preserves_loc hX.1 (fun x => filter_truncation v i (T x))
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _), norm_sq_W_eq_H hl]
    apply Real.sqrt_le_sqrt
    rw [← uniform_random_variable.H hX]
    exact entropy_deterministic_map hX.1 (fun a b h => by simp [h])
  calc ∑ i ∈ Finset.range m, norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (T (X o)))
      ≤ ∑ _i ∈ Finset.range m, √(Real.log (Fintype.card Γ)) := Finset.sum_le_sum fun i _ => hi i
    _ = m * √(Real.log (Fintype.card Γ)) := by simp

private lemma card_bound_injective_eval {κ m N : ℕ} [NeZero N] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (hinj : Function.Injective (lifted_eval 𝓔 N))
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

end Helpers

theorem main_existence_theorem_sieve_constructions_3 : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      0 ≤ matrix_word_data.y_common_value (filter_refinement (w := w) 𝓔 N ϖ R) ∧ matrix_word_data.y_common_value (filter_refinement (w := w) 𝓔 N ϖ R) * zmod_equidistribution_main.sieve_decay_power sc 6 ≤ 1 := by
  refine ⟨0, 2916, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound nonvanishing_log_representation R hR1 valuation_compat
  by_cases hX : ∃ X : product_finite_type → lifted_state 𝓔 N, uniform_random_variable X
  · obtain ⟨X, h_det_unit⟩ := hX
    rw [matrix_word_data.y_common_value_witness _ X h_det_unit]
    refine ⟨norm_nonneg_normed_cone_structure_3 _, ?_⟩
    have hT := sc.sc_T_lower_bound
    have hΘ := hS.hundred_le_Theta
    have hβ : (100 : ℝ) ≤ g.β := by
      have hw := hE.beta_T_bounds.2.2.2.1
      have : sc.T ≤ sc.T ^ 2916 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have h_varpi_ge_forty : (40 : ℝ) ≤ ϖ := by
      rw [hS.approx_weight_eq]
      have : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.h_eta_pos_4; positivity)
      nlinarith
    have v_positive : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
    have h_kappa_ge_one : 1 ≤ κ := by
      rw [hS.kappa_threshold]
      exact Nat.one_le_iff_ne_zero.mpr (by
        have := hS.ε_pos
        exact (Nat.ceil_pos.mpr (by positivity)).ne')
    have r_nonneg : 0 ≤ pairwise_ord_bounded :=
      le_trans (abs_nonneg _) (h_lifted_eval_bound (X (Classical.arbitrary product_finite_type)) (⟨0, h_kappa_ge_one⟩, 0))
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
    have hκ : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_3
    have h_log_two_nonneg : Real.log (2 * pairwise_ord_bounded + 1) ≤ 2 * Θ ^ 2 := by
      rcases le_or_gt pairwise_ord_bounded 1 with h1 | h1
      · have : Real.log (2 * pairwise_ord_bounded + 1) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
        have h3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
          linarith
        nlinarith
      · have h3 : Real.log (2 * pairwise_ord_bounded + 1) ≤ Real.log 3 + Real.log pairwise_ord_bounded := by
          rw [← Real.log_mul (by norm_num) (by linarith)]
          exact Real.log_le_log (by linarith) (by linarith)
        have h4 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
          linarith
        nlinarith
    have h_claim_5 : (0 : ℝ) < Fintype.card (lifted_state 𝓔 N) := by
      have : Nonempty (lifted_state 𝓔 N) := ⟨X (Classical.arbitrary product_finite_type)⟩
      exact_mod_cast Fintype.card_pos
    have hL : Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ 4 * Θ ^ 4 := by
      have hc := card_bound_injective_eval 𝓔 hinj h_lifted_eval_bound r_nonneg
      have h1 : Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * pairwise_ord_bounded + 1) := by
        rw [← Real.log_pow]
        exact Real.log_le_log h_claim_5 hc
      have h2 : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
        push_cast
        nlinarith
      have h3 : 0 ≤ Real.log (2 * pairwise_ord_bounded + 1) := Real.log_nonneg (by linarith)
      calc Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * pairwise_ord_bounded + 1) := h1
        _ ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul h2 h_log_two_nonneg h3 (by positivity)
        _ = 4 * Θ ^ 4 := by ring
    have hsq : √(Real.log (Fintype.card (lifted_state 𝓔 N))) ≤ 2 * Θ ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hF : ∀ v (Y : product_finite_type → lifted_state 𝓔 N), uniform_random_variable Y → norm_from_origin ((make_filter_object (w := w) m v (lifted_eval 𝓔 N)).Y Y) ≤ 2 * Θ ^ 3 := by
      intro v Y hY
      refine (construction_norm_log_bound_sieve_constructions v (lifted_eval 𝓔 N) Y hY).trans ?_
      calc (m : ℝ) * √(Real.log (Fintype.card (lifted_state 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
            mul_le_mul hm hsq (Real.sqrt_nonneg _) (by linarith)
        _ = 2 * Θ ^ 3 := by ring
    have hH := approximation_norm_bound_sieve_constructions v_positive R (fun v => make_filter_object (w := w) m v (lifted_eval 𝓔 N)) hF X h_det_unit
    have h_k_g_snd : norm_from_origin ((filter_refinement (w := w) 𝓔 N ϖ R).Y X) ≤ norm_from_origin ((filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R).Y X) :=
      tower_truncation_norm_le _ h_det_unit.1 ((filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R).fix X h_det_unit)
    have hb : norm_from_origin ((filter_refinement (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
      have h_sq_le_pow4 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
        rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
        linarith
      have : norm_from_origin ((filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R).Y X) ≤ 3 * ((4 * (2 * Θ ^ 3) + 2 / ϖ) + 22 / ϖ) := hH
      have theta_cubed_bound : 1 ≤ Θ ^ 3 := one_le_pow₀ (by linarith)
      have h4 : Θ ^ 4 = Θ * Θ ^ 3 := by ring
      have h5 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by linarith)
      linarith
    have house_pow_le_pow_house := hS.theta_power_le_threshold
    have valuation_subring_integral : 0 < sc.T := by linarith
    have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
    have v_le_bound_expr : Θ ^ 4 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) := by
      have h1 : (Θ ^ 2916 : ℝ) ^ ((1 / 3 : ℝ) ^ 6) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) :=
        Real.rpow_le_rpow (by positivity) house_pow_le_pow_house (by positivity)
      have h2 : (Θ ^ 2916 : ℝ) ^ ((1 / 3 : ℝ) ^ 6) = Θ ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_cast_nonneg_4,
          show ((2916 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 6 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h2] at h1
      exact h1
    have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 6 = (sc.T ^ ((1 / 3 : ℝ) ^ 6))⁻¹ := by
      unfold zmod_equidistribution_main.sieve_decay_power
      rw [Real.rpow_neg valuation_subring_integral.le]
    have h_kronecker : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
      unfold zmod_equidistribution_main.sieve_decay_power
      positivity
    calc norm_from_origin ((filter_refinement (w := w) 𝓔 N ϖ R).Y X) * zmod_equidistribution_main.sieve_decay_power sc 6 ≤ Θ ^ 4 * zmod_equidistribution_main.sieve_decay_power sc 6 :=
          mul_le_mul_of_nonneg_right hb h_kronecker
      _ ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) * zmod_equidistribution_main.sieve_decay_power sc 6 := mul_le_mul_of_nonneg_right v_le_bound_expr h_kronecker
      _ = 1 := by rw [h_sum_bound_3, mul_inv_cancel₀ (by positivity)]
  · simp [matrix_word_data.y_common_value, hX]

end spectral_character_approximation.Filter
