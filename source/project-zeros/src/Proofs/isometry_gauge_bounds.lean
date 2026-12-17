module
public import Proofs.approximation_data_reindex
public import Proofs.fold_sum_module
public import Proofs.inner_product_sum_bound
public import Proofs.cone_distance_bounds_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.binomial_matrix_interpolation_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n r : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

theorem map_preserves_binary_op_fold_sum_and_gauge_properties (x y : W.M.F) :
    martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (x ⊞₂ y) = martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) x ⊞₂ martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) y := by
  refine martingale_type_via_monotone_linear_growth.projection_injectivity _ _ fun s => ?_
  rw [martingale_type_via_monotone_linear_growth.principal_projection_identity, martingale_type_via_monotone_linear_growth.map_add_under_bound]
  · rw [martingale_type_via_monotone_linear_growth.principal_projection_identity, martingale_type_via_monotone_linear_growth.principal_projection_identity]
  · rw [martingale_type_via_monotone_linear_growth.principal_projection_identity, martingale_type_via_monotone_linear_growth.principal_projection_identity, martingale_type_via_monotone_linear_growth.frame_distance_equality]

theorem map_is_isometry_fold_sum_and_gauge_properties (x y : W.M.F) :
    dist (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) x) (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) y) = dist x y := by
  have hn : ∀ z : W.M.F, norm_from_origin (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) z) = norm_from_origin z := fun z => by
    rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 (ξ := martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) z) (s := OnePoint.infty), martingale_type_via_monotone_linear_growth.principal_projection_identity]
  have h := dist_sq_expansion_normed_cone_structure (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) x) (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) y)
  rw [hn, hn, martingale_type_via_monotone_linear_growth.frame_distance_equality, ← dist_sq_expansion_normed_cone_structure x y] at h
  calc dist (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) x) (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) y)
      = √(dist (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) x) (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) y) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
    _ = √(dist x y ^ 2) := by rw [h]
    _ = dist x y := Real.sqrt_sq dist_nonneg

theorem map_preserves_zero_fold_sum_and_gauge_properties : martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (0 : W.M.F) = 0 := by
  have h := martingale_type_via_monotone_linear_growth.principal_smul_compat (Λ := chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (z := (0 : W.M.F)) 0
  simpa using h

theorem bilinear_form_lipschitz_bound_fold_sum_and_gauge_properties (X X' Y Y' : W.M.F) :
    inner_product_form X Y - inner_product_form X' Y' ≤ dist X X' * norm_from_origin Y + norm_from_origin X' * dist Y Y' := by
  have h1 := cross_inner_product_approx Y X X'
  have h2 := cross_inner_product_approx X' Y Y'
  rw [inner_symm_normed_cone_structure Y X, inner_symm_normed_cone_structure Y X'] at h1
  have h3 := (abs_le.1 h1).2
  have h4 := (abs_le.1 h2).2
  linarith

theorem sum_le_foldr_pairing {α : Type} (m : List α) (x : α → W.M.F) (ξ : linear_recurrence_and_polynomial_bounds p W.M) :
    (m.map fun k => inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (x k)) ξ).sum ≤
      inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) ((m.map x).foldr (· ⊞₂ ·) 0)) ξ := by
  induction m with
  | nil => simp [map_preserves_zero_fold_sum_and_gauge_properties]
  | cons a m ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [map_preserves_binary_op_fold_sum_and_gauge_properties]
    have h := additive_pairing ξ (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (x a))
      (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) ((m.map x).foldr (· ⊞₂ ·) 0))
    rw [inner_symm_normed_cone_structure ξ, inner_symm_normed_cone_structure ξ, inner_symm_normed_cone_structure ξ] at h
    linarith

theorem nonempty_approximation_set (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {σ : mono_data r}
    (hσ : all_satisfy_predicate n σ) (h_cov_result : nondecreasing_with_shifted_j p σ) {J : Type} [Fintype J] (y : J → mono_data r) (hy : ∀ j, all_satisfy_predicate n (y j))
    {δ : ℝ} (hδ : 0 < δ) : Nonempty (approximation_data_structure_cone_evaluation_bounds_3_2 S n σ Z y δ) := by
  classical
  have hloc : Loc Z := one_point_weighted_sum_probabilistic_independence_bounds.1
  have h_red : ∀ {b : mono_data r}, all_satisfy_predicate n b → ∀ v w : option_int_type, norm_from_origin (cone_family_by_option_int S n b Z v) = norm_from_origin (cone_family_by_option_int S n b Z w) := by
    intro b hb v w
    have h1 := cross_eval_same_residue S hb hb one_point_weighted_sum_probabilistic_independence_bounds v
    have h2 := cross_eval_same_residue S hb hb one_point_weighted_sum_probabilistic_independence_bounds w
    rw [norm_sq_eq_sq_norm] at h1 h2
    have h3 := h1.trans h2.symm
    calc norm_from_origin (cone_family_by_option_int S n b Z v) = √(norm_from_origin (cone_family_by_option_int S n b Z v) ^ 2) := (Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)).symm
      _ = √(norm_from_origin (cone_family_by_option_int S n b Z w) ^ 2) := by rw [h3]
      _ = norm_from_origin (cone_family_by_option_int S n b Z w) := Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)
  have sigma_inr_eq_sum : all_satisfy_predicate n (σ ∘ Fin.rev) := fun i => hσ (Fin.rev i)
  set h_cone_radius : ℝ := norm_from_origin (cone_family_by_option_int S n σ Z none) with h_nonzero
  set h_norm_origin : ℝ := norm_from_origin (cone_family_by_option_int S n (σ ∘ Fin.rev) Z none) with h_choice_8
  set coordinate_map_sends_base_to_zero : ℝ := ∑ j, norm_from_origin (cone_family_by_option_int S n (y j) Z none) with is_integral_y
  have h_norm_nonneg_2 : 0 ≤ h_cone_radius := norm_nonneg_normed_cone_structure_3 _
  have norm_nonneg_2 : 0 ≤ h_norm_origin := norm_nonneg_normed_cone_structure_3 _
  have h_deriv_ne_zero_2 : 0 ≤ coordinate_map_sends_base_to_zero := Finset.sum_nonneg fun j _ => norm_nonneg_normed_cone_structure_3 _
  have hny : ∀ j (v : option_int_type), norm_from_origin (cone_family_by_option_int S n (y j) Z v) ≤ coordinate_map_sends_base_to_zero := fun j v => by
    rw [h_red (hy j) v none]
    exact Finset.single_le_sum (f := fun j => norm_from_origin (cone_family_by_option_int S n (y j) Z none)) (fun j _ => norm_nonneg_normed_cone_structure_3 _)
      (Finset.mem_univ j)
  obtain ⟨scaled_map_function, h_scaled_bound_14, term_llixxv⟩ := lipschitz_bound_fold_sum_and_gauge_properties_2 p n r
  obtain ⟨bool_prod_fin_succ2, h_second_component, h_compact_covering⟩ := lipschitz_bound_fold_sum_and_gauge_properties_3 p n r
  set M : ℝ := scaled_map_function + bool_prod_fin_succ2 + 2 * h_cone_radius + h_norm_origin + 2 * coordinate_map_sends_base_to_zero + 4 with hM
  have omega1_relation : 0 < M := by rw [hM]; linarith
  set δ₀ : ℝ := min 1 ((δ / M) ^ 2) with hδ₀
  have h_delta_pos : 0 < δ₀ := lt_min one_pos (pow_pos (div_pos hδ omega1_relation) 2)
  set ε : ℝ := √δ₀ with hε
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have epsilon_minus_one_mem : ε ≤ 1 := by
    rw [hε, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (min_le_left _ _)
  have epsilon_le_eps_mul : ε * M ≤ δ := by
    have h : ε ≤ δ / M := by
      rw [hε]
      calc √δ₀ ≤ √((δ / M) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = δ / M := Real.sqrt_sq (div_pos hδ omega1_relation).le
    calc ε * M ≤ δ / M * M := mul_le_mul_of_nonneg_right h omega1_relation.le
      _ = δ := div_mul_cancel₀ _ omega1_relation.ne'
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ x, x ≤ M → ε * x ≤ δ := fun x hx => (mul_le_mul_of_nonneg_left hx hε0).trans epsilon_le_eps_mul
  have h_eps_sq_eq_one : ε * ε ≤ ε := mul_le_of_le_one_right hε0 epsilon_minus_one_mem
  let a : Option J → mono_data r := fun o => o.elim σ y
  have ha : ∀ o, all_satisfy_predicate n (a o) := by
    rintro (_ | j)
    · exact hσ
    · exact hy j
  obtain ⟨ι, hι, U, μ, hUp, pairwise_disjoint_x, -, hμU, happ⟩ := field_large_sieve_bound_2 (p := p) hW a ha h_delta_pos
  have h_chi_mul : ∀ k, MeasurableSet (U k) := fun k => (hUp k).1.measurableSet
  have hUI : ∀ k, U k ⊆ open_interval_one_to_p p := fun k => (hUp k).2.1
  have h_mu_plus_i_ne_zero : ∀ k, μ k ∈ open_interval_one_to_p p := fun k => hUI k (hμU k)
  set cf : Option J → ι → Fin (r + 1) → ℕ → ℝ≥0 := fun o k => normalized_coefficient (a o) (μ k) with hcf
  have h_case : ∀ o k, antitone_finitely_supported n (cf o k) := fun o k => normalized_coefficient_satisfies_bound (ha o) (μ k)
  set l : List ι := (Finset.univ : Finset ι).toList with hl
  have h_nodup : l.Nodup := Finset.nodup_toList _
  have disjoint_pairs : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k') := fun k _ k' _ h => pairwise_disjoint_x h
  have h_mul_le_26 : ∀ e : ι → Fin (r + 1) → ℕ → ℝ≥0, (∀ k, antitone_finitely_supported n (e k)) → all_satisfy_predicate n (sum_of_weighted_gauge_functions l e U) := fun e he =>
    list_sum_is_good l (fun k _ => he k) (fun k _ => h_chi_mul k) (fun k _ => hUI k)
  have h_all_satisfy_5 : ∀ e : Fin (r + 1) → ℕ → ℝ≥0, antitone_finitely_supported n e → ∀ k, all_satisfy_predicate n (scalar_multiple_of_set_sequence e (U k)) := fun e he k =>
    single_term_is_good he (h_chi_mul k) (hUI k)
  have h_in_span_2 : ∀ {β : Type} [AddCommMonoid β] (s : Finset ι) (f : ι → β),
      (s.toList.map f).sum = ∑ k ∈ s, f k := fun s f => by
    rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]
  have log_sum_eq : ∀ (s : Finset ι) (f : ι → ℝ), (s.toList.map f).sum = ∑ k ∈ s, f k := fun s f => h_in_span_2 s f
  have h_sq_le_mq_bound : ∀ o, ∑ i, additive_combinatorics_sieve.Cone.defect_log p n (a o i) (sum_of_weighted_gauge_functions l (cf o) U i) ≤ δ₀ := fun o => by
    have h := happ o
    have e : ∀ i, sum_of_weighted_gauge_functions l (cf o) U i = ∑ k, scalar_multiple_of_set_sequence (cf o k) (U k) i := fun i => by
      show ((l.map fun k => scalar_multiple_of_set_sequence (cf o k) (U k)).sum) i = _
      rw [hl, h_in_span_2, Finset.sum_apply]
    simp only [e]
    exact h
  have hdist : ∀ o (v : option_int_type), dist (cone_family_by_option_int S n (a o) Z v) (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l (cf o) U) Z v) ≤ ε := fun o v => by
    have h := dist_sq_cone_sum S one_point_weighted_sum_probabilistic_independence_bounds (ha o) (h_mul_le_26 _ (h_case o)) v
    calc dist (cone_family_by_option_int S n (a o) Z v) (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l (cf o) U) Z v)
        = √(dist (cone_family_by_option_int S n (a o) Z v) (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l (cf o) U) Z v) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ = √(∑ i, additive_combinatorics_sieve.Cone.defect_log p n (a o i) (sum_of_weighted_gauge_functions l (cf o) U i)) := by rw [h]
      _ ≤ ε := Real.sqrt_le_sqrt (h_sq_le_mq_bound o)
  have hdiag : ∀ e e' : ι → Fin (r + 1) → ℕ → ℝ≥0, (∀ k, antitone_finitely_supported n (e k)) → (∀ k, antitone_finitely_supported n (e' k)) →
      cone_pairing_sum p n (sum_of_weighted_gauge_functions l e U) (sum_of_weighted_gauge_functions l e' U) = ∑ k, cone_pairing_sum p n (scalar_multiple_of_set_sequence (e k) (U k)) (scalar_multiple_of_set_sequence (e' k) (U k)) := by
    intro e e' he coroot_commutes_with_other_e
    rw [pairing_left_list_sum l (fun k _ => he k) (fun k _ => h_chi_mul k) (fun k _ => hUI k) (h_mul_le_26 e' coroot_commutes_with_other_e), hl, log_sum_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pairing_right_list_sum l (fun k _ => coroot_commutes_with_other_e k) (fun k _ => h_chi_mul k) (fun k _ => hUI k) (h_all_satisfy_5 _ (he k) k), hl,
      log_sum_eq]
    refine Finset.sum_eq_single k (fun k' _ hk' => pairing_disjoint_supports_zero (pairwise_disjoint_x (Ne.symm hk')) _ _) (by simp)
  have bound_second : ∀ k, ∃ F : ℤ → (Fin (r + 1) → ℕ → ℝ≥0) → linear_recurrence_and_polynomial_bounds p W.M,
      (∀ v₀ c, antitone_finitely_supported n c → height_bound_structure_cone_evaluation_bounds_3 S n (U k) Z v₀ c (F v₀ c)) ∧
      ∀ v₀ c h_coeff_bound_6 c', antitone_finitely_supported n c → antitone_finitely_supported n c' → nondecreasing_with_shifted_j p (scalar_multiple_of_set_sequence c' (U k)) →
        inner_product_form (F v₀ c) (F h_coeff_bound_6 c') = cone_pairing_sum p n (scalar_multiple_of_set_sequence c (U k)) (scalar_multiple_of_set_sequence c' (U k)) := fun k => by
    obtain ⟨lam, ok⟩ := (hUp k).2.2
    exact interval_existence S hW (hUp k).1 (hUI k) ok one_point_weighted_sum_probabilistic_independence_bounds hn
  choose F chi_in_weighted_set hFi using bound_second
  set c : ι → Fin (r + 1) → ℕ → ℝ≥0 := cf none with hc
  have h_is_integral_16 : ∀ k, nondecreasing_with_shifted_j p (scalar_multiple_of_set_sequence (c k) (U k)) := fun k => preservation_of_property_fold_sum_and_gauge_properties_2 h_cov_result (h_mu_plus_i_ne_zero k) (U k)
  set T : ι → linear_recurrence_and_polynomial_bounds p W.M := fun k => F k 0 (c k) with hT
  have h_tendsto_2 : ∀ k, height_bound_structure_cone_evaluation_bounds_3 S n (U k) Z 0 (c k) (T k) := fun k => chi_in_weighted_set k 0 (c k) (h_case none k)
  obtain ⟨hfin, main_theorem_assembly_3, hfix, h_tsum_eq_2, fold_sum_property⟩ := fold_sum_properties_variant S one_point_weighted_sum_probabilistic_independence_bounds l h_nodup (fun k _ => (hUp k).1) (fun k _ => hUI k)
    disjoint_pairs (fun k _ => h_case none k) (fun k _ => h_is_integral_16 k) (fun k _ => h_tendsto_2 k)
  set η := fold_sum l T with hη
  have inner_product_bound : ∀ ξ : linear_recurrence_and_polynomial_bounds p W.M, ∑ k, inner_product_form ξ (T k) ≤ inner_product_form ξ η := fun ξ => by
    have h := fold_sum_property ξ
    rwa [hl, log_sum_eq] at h
  have h_t_pos_2 : ∀ k (u : W.M.F), exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) (T k) := fun k => (h_tendsto_2 k).pos
  have h_eta_pos : ∀ u : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) η := fun u hu =>
    (Finset.sum_nonneg fun k _ => h_t_pos_2 k u hu).trans (inner_product_bound _)
  have n_mul_bound : norm_from_origin η ≤ h_cone_radius + ε := by
    have h1 : dist (cone_family_by_option_int S n σ Z none) (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l c U) Z none) ≤ ε := hdist none none
    rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 (ξ := η) (s := option_int_type.def_height_bounds_and_constructions_3 p none), h_tsum_eq_2 none]
    have h2 := dist_triangle (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l c U) Z none) (cone_family_by_option_int S n σ Z none) 0
    have e1 : norm_from_origin (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l c U) Z none) = dist (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l c U) Z none) 0 := rfl
    have e2 : h_cone_radius = dist (cone_family_by_option_int S n σ Z none) 0 := rfl
    rw [dist_comm] at h1
    linarith
  have existence_special_eigenvector : ∀ (e : Fin (r + 1) → ℕ → ℝ≥0), antitone_finitely_supported n e → ∀ k (v : option_int_type), exists_coloring_stabilizer_probabilistic_independence_bounds_3 (cone_family_by_option_int S n (scalar_multiple_of_set_sequence e (U k)) Z v) :=
    fun e he k v => (cone_eval_is_nonneg S (h_all_satisfy_5 e he k) one_point_weighted_sum_probabilistic_independence_bounds v).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hloc
  have h_poly_exists : ∀ (b b' : mono_data r), all_satisfy_predicate n b → all_satisfy_predicate n b' → ∀ j,
      cone_pairing_sum p n (y j) b - cone_pairing_sum p n (sum_of_weighted_gauge_functions l (cf (some j)) U) b' ≤
        ε * norm_from_origin (cone_family_by_option_int S n b Z none) + (coordinate_map_sends_base_to_zero + ε) * dist (cone_family_by_option_int S n b Z none) (cone_family_by_option_int S n b' Z none) := by
    intro b b' hb hb' j
    rw [← cross_eval_same_residue S (hy j) hb one_point_weighted_sum_probabilistic_independence_bounds none, ← cross_eval_same_residue S (h_mul_le_26 _ (h_case (some j))) hb' one_point_weighted_sum_probabilistic_independence_bounds none]
    have h1 := bilinear_form_lipschitz_bound_fold_sum_and_gauge_properties (cone_family_by_option_int S n (y j) Z none) (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l (cf (some j)) U) Z none)
      (cone_family_by_option_int S n b Z none) (cone_family_by_option_int S n b' Z none)
    have h2 : dist (cone_family_by_option_int S n (y j) Z none) (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l (cf (some j)) U) Z none) ≤ ε := hdist (some j) none
    have h3 : norm_from_origin (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l (cf (some j)) U) Z none) ≤ coordinate_map_sends_base_to_zero + ε := by
      have h4 := dist_triangle (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l (cf (some j)) U) Z none) (cone_family_by_option_int S n (y j) Z none) 0
      have e1 : norm_from_origin (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l (cf (some j)) U) Z none) =
          dist (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l (cf (some j)) U) Z none) 0 := rfl
      have e2 : norm_from_origin (cone_family_by_option_int S n (y j) Z none) = dist (cone_family_by_option_int S n (y j) Z none) 0 := rfl
      rw [dist_comm] at h2
      linarith [hny j none]
    have h5 := mul_le_mul_of_nonneg_right h2 (norm_nonneg_normed_cone_structure_3 (cone_family_by_option_int S n b Z none))
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_right h3 (dist_nonneg (x := cone_family_by_option_int S n b Z none) (y := cone_family_by_option_int S n b' Z none))
    linarith
  refine ⟨⟨η, hfin, hfix, ?_, h_eta_pos, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro v
    have h1 : dist (cone_family_by_option_int S n σ Z v) (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l c U) Z v) ≤ ε := hdist none v
    have h2 : η.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (v.mk_word p)) = cone_family_by_option_int S n (sum_of_weighted_gauge_functions l c U) Z v := h_tsum_eq_2 v
    rw [h2, dist_comm]
    exact h1.trans ((le_mul_of_one_le_right hε0 (by rw [hM]; linarith)).trans epsilon_le_eps_mul)
  ·
    intro B
    have h1 := inner_product_bound (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (B.tag_negate W))
    have h2 : ∑ k, -cone_self_pairing_sum p n (scalar_multiple_of_set_sequence (c k) (U k)) ≤ ∑ k, inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (B.tag_negate W)) (T k) :=
      Finset.sum_le_sum fun k _ => (h_tendsto_2 k).neg B
    have h3 : cone_self_pairing_sum p n (sum_of_weighted_gauge_functions l c U) = ∑ k, cone_self_pairing_sum p n (scalar_multiple_of_set_sequence (c k) (U k)) := by
      rw [integral_sum_decomposition l (fun k _ => h_case none k) (fun k _ => h_chi_mul k) (fun k _ => hUI k), hl, log_sum_eq]
    have h4 := term_llixxv (sum_of_weighted_gauge_functions l c U) σ (h_mul_le_26 _ (h_case none)) hσ
    have h5 : √(∑ i, additive_combinatorics_sieve.Cone.defect_log p n (σ i) (sum_of_weighted_gauge_functions l c U i)) ≤ ε := Real.sqrt_le_sqrt (h_sq_le_mq_bound none)
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left h5 h_scaled_bound_14
    have h7 := eval2_homogeneous_scaling_compatible_embedding_lifting scaled_map_function (by rw [hM]; linarith)
    rw [Finset.sum_neg_distrib] at h2
    linarith
  ·
    have h1 : ∑ k, (T k).sup_value ≤ ∑ k, weighted_cone_sum_cone_evaluation_bounds_3 p n (scalar_multiple_of_set_sequence (c k) (U k)) :=
      Finset.sum_le_sum fun k _ => (h_tendsto_2 k).dg (h_is_integral_16 k).1
    have h0 : (l.map fun k => (T k).sup_value).sum = ∑ k, (T k).sup_value := by rw [hl, log_sum_eq]
    have h3 : weighted_cone_sum_cone_evaluation_bounds_3 p n (sum_of_weighted_gauge_functions l c U) = ∑ k, weighted_cone_sum_cone_evaluation_bounds_3 p n (scalar_multiple_of_set_sequence (c k) (U k)) := by
      rw [measure_sum_decomposition_fold_sum_and_gauge_properties l (fun k _ => h_case none k) (fun k _ => h_chi_mul k) (fun k _ => hUI k), hl, log_sum_eq]
    have h4 := h_compact_covering (sum_of_weighted_gauge_functions l c U) σ (h_mul_le_26 _ (h_case none)) hσ
    have h5 : √(∑ i, additive_combinatorics_sieve.Cone.defect_log p n (σ i) (sum_of_weighted_gauge_functions l c U i)) ≤ ε := Real.sqrt_le_sqrt (h_sq_le_mq_bound none)
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left h5 h_second_component
    have h7 := eval2_homogeneous_scaling_compatible_embedding_lifting bool_prod_fin_succ2 (by rw [hM]; linarith)
    rw [h0] at main_theorem_assembly_3
    linarith
  ·
    intro j max_reverse_upper_2 v
    have h_g_bound_2 : ∀ k, modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence (cf (some j) k) (U k)) := fun k => preservation_of_property_fold_sum_and_gauge_properties_3 max_reverse_upper_2 (h_mu_plus_i_ne_zero k) (U k)
    have h_le_y_prime : dist (cone_family_by_option_int S n (y j) Z v) (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l (cf (some j)) U) Z v) ≤ ε := hdist (some j) v
    have h1 : inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l (cf (some j)) U) Z v)) η -
        inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (cone_family_by_option_int S n (y j) Z v)) η ≤ norm_from_origin η * ε := by
      have h := cross_inner_product_approx η (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l (cf (some j)) U) Z v))
        (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (cone_family_by_option_int S n (y j) Z v))
      rw [map_is_isometry_fold_sum_and_gauge_properties, inner_symm_normed_cone_structure η, inner_symm_normed_cone_structure η, dist_comm] at h
      have h' := (abs_le.1 h).2
      have h'' := mul_le_mul_of_nonneg_left h_le_y_prime (norm_nonneg_normed_cone_structure_3 η)
      linarith
    have applied_result := list_sum_decompose_fold_sum_and_gauge_properties S one_point_weighted_sum_probabilistic_independence_bounds l (fun k _ => h_case (some j) k) (fun k _ => h_chi_mul k) (fun k _ => hUI k) v
    have h2 : ∀ k, cone_pairing_sum_reversed p n (scalar_multiple_of_set_sequence (cf (some j) k) (U k)) (scalar_multiple_of_set_sequence (c k) (U k)) ≤
        inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l (cf (some j)) U) Z v)) (T k) := fun k => by
      rw [applied_result]
      refine le_trans ?_ (sum_le_foldr_pairing l (fun k' => cone_family_by_option_int S n (scalar_multiple_of_set_sequence (cf (some j) k') (U k')) Z v) (T k))
      rw [hl, log_sum_eq]
      have hg := (h_tendsto_2 k).gen (h_is_integral_16 k).1 (cf (some j) k) (h_case (some j) k) (h_g_bound_2 k) v
      rw [← hg]
      exact Finset.single_le_sum
        (f := fun k' => inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (cone_family_by_option_int S n (scalar_multiple_of_set_sequence (cf (some j) k') (U k')) Z v)) (T k))
        (fun k' _ => h_t_pos_2 k _ (existence_special_eigenvector _ (h_case (some j) k') k' v)) (Finset.mem_univ k)
    have h3 := inner_product_bound (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l (cf (some j)) U) Z v))
    have h4 : cone_pairing_sum_reversed p n (sum_of_weighted_gauge_functions l (cf (some j)) U) (sum_of_weighted_gauge_functions l c U) =
        ∑ k, cone_pairing_sum_reversed p n (scalar_multiple_of_set_sequence (cf (some j) k) (U k)) (scalar_multiple_of_set_sequence (c k) (U k)) := by
      have h_basis_ext : ∀ k, antitone_finitely_supported n (c k ∘ Fin.rev) := fun k =>
        ⟨fun i => (h_case none k).1 (Fin.rev i), fun i m hm => (h_case none k).2 (Fin.rev i) m hm⟩
      show cone_pairing_sum p n (sum_of_weighted_gauge_functions l (cf (some j)) U) (sum_of_weighted_gauge_functions l c U ∘ Fin.rev) = _
      rw [list_sum_commutes_with_fin_rev, hdiag _ _ (h_case (some j)) h_basis_ext]
      rfl
    have h5 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 k
    have h_degree_bound_28 : all_satisfy_predicate n (sum_of_weighted_gauge_functions l c U ∘ Fin.rev) := fun i => h_mul_le_26 _ (h_case none) (Fin.rev i)
    have reduction_coordinate_height_dichotomy := h_poly_exists (σ ∘ Fin.rev) (sum_of_weighted_gauge_functions l c U ∘ Fin.rev) sigma_inr_eq_sum h_degree_bound_28 j
    rw [← h_choice_8] at reduction_coordinate_height_dichotomy
    have h7 : dist (cone_family_by_option_int S n (σ ∘ Fin.rev) Z none) (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l c U ∘ Fin.rev) Z none) ≤ ε := by
      have h := dist_sq_cone_sum S one_point_weighted_sum_probabilistic_independence_bounds sigma_inr_eq_sum h_degree_bound_28 none
      have e : ∑ i, additive_combinatorics_sieve.Cone.defect_log p n ((σ ∘ Fin.rev) i) ((sum_of_weighted_gauge_functions l c U ∘ Fin.rev) i) =
          ∑ i, additive_combinatorics_sieve.Cone.defect_log p n (σ i) (sum_of_weighted_gauge_functions l c U i) :=
        Equiv.sum_comp Fin.revPerm (fun i => additive_combinatorics_sieve.Cone.defect_log p n (σ i) (sum_of_weighted_gauge_functions l c U i))
      calc dist (cone_family_by_option_int S n (σ ∘ Fin.rev) Z none) (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l c U ∘ Fin.rev) Z none)
          = √(dist (cone_family_by_option_int S n (σ ∘ Fin.rev) Z none) (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l c U ∘ Fin.rev) Z none) ^ 2) :=
            (Real.sqrt_sq dist_nonneg).symm
        _ = √(∑ i, additive_combinatorics_sieve.Cone.defect_log p n (σ i) (sum_of_weighted_gauge_functions l c U i)) := by rw [h, e]
        _ ≤ ε := Real.sqrt_le_sqrt (h_sq_le_mq_bound none)
    have z_sub_x_ne_zero := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ coordinate_map_sends_base_to_zero + ε)
    have h_sub_ne_zero := mul_le_mul_of_nonneg_right n_mul_bound hε0
    have eval_sum_result := eval2_homogeneous_scaling_compatible_embedding_lifting (h_norm_origin + coordinate_map_sends_base_to_zero + h_cone_radius + 2) (by rw [hM]; linarith)
    show cone_pairing_sum_reversed p n (y j) σ - δ ≤ _
    have e1 : cone_pairing_sum_reversed p n (y j) σ = cone_pairing_sum p n (y j) (σ ∘ Fin.rev) := rfl
    have e2 : cone_pairing_sum_reversed p n (sum_of_weighted_gauge_functions l (cf (some j)) U) (sum_of_weighted_gauge_functions l c U) =
        cone_pairing_sum p n (sum_of_weighted_gauge_functions l (cf (some j)) U) (sum_of_weighted_gauge_functions l c U ∘ Fin.rev) := rfl
    rw [e1]
    rw [e2] at h4
    linarith
  ·
    intro j sieve_nonzero_cond v boolean_component_weight
    show cone_pairing_sum p n (y j) σ - δ ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (option_int_type.def_height_bounds_and_constructions_3 p v) (cone_family_by_option_int S n (y j) Z v) η
    have h_approx_nondecr : ∀ k, c k ≠ 0 → approximate_nondecreasing p (combined_subspace (U k)) (scalar_multiple_of_set_sequence (cf (some j) k) (U k)) := fun k hk => by
      apply bound_preservation_under_transformation (h_mu_plus_i_ne_zero k)
      intro i m
      apply sieve_nonzero_cond i m (μ k) (h_mu_plus_i_ne_zero k)
      by_contra kernel_nonzero_2
      simp only [not_exists, ne_eq, not_not] at kernel_nonzero_2
      apply hk
      funext i' m'
      show σ i' m' (μ k) / (μ k).toNNReal = 0
      rw [kernel_nonzero_2 i' m', zero_div]
    have hτ : ∀ (v' : ℤ) k, cone_pairing_sum p n (scalar_multiple_of_set_sequence (cf (some j) k) (U k)) (scalar_multiple_of_set_sequence (c k) (U k)) ≤ inner_product_form (F k v' (cf (some j) k)) η :=
      fun v' k => by
        have h1 := inner_product_bound (F k v' (cf (some j) k))
        have h2 : ∀ k', 0 ≤ inner_product_form (F k v' (cf (some j) k)) (T k') := fun k' =>
          nonneg_bilinear_form_under_loc hloc (chi_in_weighted_set k v' (cf (some j) k) (h_case (some j) k)).fix (h_t_pos_2 k')
        have h3 := Finset.single_le_sum (f := fun k' => inner_product_form (F k v' (cf (some j) k)) (T k'))
          (fun k' _ => h2 k') (Finset.mem_univ k)
        have h4 := hFi k v' (cf (some j) k) 0 (c k) (h_case (some j) k) (h_case none k) (h_is_integral_16 k)
        have h5 : inner_product_form (F k v' (cf (some j) k)) (T k) = cone_pairing_sum p n (scalar_multiple_of_set_sequence (cf (some j) k) (U k)) (scalar_multiple_of_set_sequence (c k) (U k)) := h4
        linarith
    set P : Finset ι := Finset.univ.filter fun k => c k ≠ 0 with hP
    set Q : Finset ι := Finset.univ.filter fun k => ¬ c k ≠ 0 with hQ
    have hPc : ∀ k ∈ P.toList, c k ≠ 0 := fun k hk => (Finset.mem_filter.1 (Finset.mem_toList.1 hk)).2
    have h_sum_bound_17 : ∑ k ∈ P, cone_pairing_sum p n (scalar_multiple_of_set_sequence (cf (some j) k) (U k)) (scalar_multiple_of_set_sequence (c k) (U k)) ≤
        martingale_type_via_monotone_linear_growth.lipschitz_extension (option_int_type.def_height_bounds_and_constructions_3 p v) (cone_family_by_option_int S n (sum_of_weighted_gauge_functions P.toList (cf (some j)) U) Z v) η := by
      rcases v with _ | v'
      · have hfy := boolean_component_weight rfl
        have h_g_bound_2 : ∀ k, modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence (cf (some j) k) (U k)) := fun k => preservation_of_property_fold_sum_and_gauge_properties_3 hfy (h_mu_plus_i_ne_zero k) (U k)
        have h := sum_bound_none_case S hW one_point_weighted_sum_probabilistic_independence_bounds P.toList (Finset.nodup_toList _) (fun k _ => (hUp k).1)
          (fun k _ => hUI k) (fun k _ k' _ h => pairwise_disjoint_x h) (fun k _ => h_case (some j) k) (fun k _ => h_g_bound_2 k)
          (fun k hk => h_approx_nondecr k (hPc k hk)) (v := 0) (τ := fun k => F k 0 (cf (some j) k))
          (fun k _ => chi_in_weighted_set k 0 (cf (some j) k) (h_case (some j) k)) hfin
        rw [log_sum_eq] at h
        exact le_trans (Finset.sum_le_sum fun k _ => hτ 0 k) h
      · have h := sum_bound_some_case S hW one_point_weighted_sum_probabilistic_independence_bounds P.toList (Finset.nodup_toList _) (fun k _ => (hUp k).1)
          (fun k _ => hUI k) (fun k _ k' _ h => pairwise_disjoint_x h) (fun k _ => h_case (some j) k)
          (fun k hk => h_approx_nondecr k (hPc k hk)) (v := v') (τ := fun k => F k v' (cf (some j) k))
          (fun k _ => chi_in_weighted_set k v' (cf (some j) k) (h_case (some j) k)) hfin
        rw [log_sum_eq] at h
        exact le_trans (Finset.sum_le_sum fun k _ => hτ v' k) h
    have hsplit : sum_of_weighted_gauge_functions l (cf (some j)) U = sum_of_weighted_gauge_functions P.toList (cf (some j)) U + sum_of_weighted_gauge_functions Q.toList (cf (some j)) U := by
      simp only [sum_of_weighted_gauge_functions]
      rw [hl, h_in_span_2, h_in_span_2, h_in_span_2]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h_boundary_result : ∀ s : Finset ι, all_satisfy_predicate n (sum_of_weighted_gauge_functions s.toList (cf (some j)) U) := fun s =>
      list_sum_is_good _ (fun k _ => h_case (some j) k) (fun k _ => h_chi_mul k) (fun k _ => hUI k)
    have wronskian_vanishing_membership := h_boundary_result P
    have pair_second_component := h_boundary_result Q
    have bound_add_diophantine_approximation_bounds_7 := cone_eval_additive S wronskian_vanishing_membership pair_second_component one_point_weighted_sum_probabilistic_independence_bounds v
    have height_product_bound_height_invariance_and_dependence := martingale_type_via_monotone_linear_growth.height_subadditivity_limit (ξ := η) (s := option_int_type.def_height_bounds_and_constructions_3 p v) (z := cone_family_by_option_int S n (sum_of_weighted_gauge_functions P.toList (cf (some j)) U) Z v)
      (z' := cone_family_by_option_int S n (sum_of_weighted_gauge_functions Q.toList (cf (some j)) U) Z v)
    have q_pos_3 := h_eta_pos _ ((cone_eval_is_nonneg S pair_second_component one_point_weighted_sum_probabilistic_independence_bounds v).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hloc)
    rw [← bound_add_diophantine_approximation_bounds_7, ← hsplit] at height_product_bound_height_invariance_and_dependence
    have term_dcreeo : ∑ k ∈ P, cone_pairing_sum p n (scalar_multiple_of_set_sequence (cf (some j) k) (U k)) (scalar_multiple_of_set_sequence (c k) (U k)) =
        cone_pairing_sum p n (sum_of_weighted_gauge_functions l (cf (some j)) U) (sum_of_weighted_gauge_functions l c U) := by
      rw [hdiag _ _ (h_case (some j)) (h_case none), hP]
      refine Finset.sum_filter_of_ne fun k _ kernel_nonzero_2 => ?_
      intro h_pair_elim
      apply kernel_nonzero_2
      rw [h_pair_elim]
      simp [cone_pairing_sum, additive_combinatorics_sieve.Cone.cross_sum_p_adic, scalar_multiple_of_set_sequence, inner_product_module_map_teichmuller, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps]
    have hlip := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z (ξ := η) (s := option_int_type.def_height_bounds_and_constructions_3 p v) (z := cone_family_by_option_int S n (sum_of_weighted_gauge_functions l (cf (some j)) U) Z v)
      (z' := cone_family_by_option_int S n (y j) Z v)
    have h_le_y_prime : dist (cone_family_by_option_int S n (y j) Z v) (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l (cf (some j)) U) Z v) ≤ ε := hdist (some j) v
    rw [dist_comm] at hlip
    have hm1 := mul_le_mul_of_nonneg_right h_le_y_prime (norm_nonneg_normed_cone_structure_3 η)
    have exponential_inverse_for_level_two := mul_le_mul_of_nonneg_left n_mul_bound hε0
    have reduction_coordinate_height_dichotomy := h_poly_exists σ (sum_of_weighted_gauge_functions l c U) hσ (h_mul_le_26 _ (h_case none)) j
    rw [← h_nonzero] at reduction_coordinate_height_dichotomy
    have h7 : dist (cone_family_by_option_int S n σ Z none) (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l c U) Z none) ≤ ε := hdist none none
    have z_sub_x_ne_zero := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ coordinate_map_sends_base_to_zero + ε)
    have eval_sum_result := eval2_homogeneous_scaling_compatible_embedding_lifting (2 * h_cone_radius + coordinate_map_sends_base_to_zero + 2) (by rw [hM]; linarith)
    linarith

end spectral_character_approximation.cone_evaluation_bounds.binomial_matrix_interpolation_properties
