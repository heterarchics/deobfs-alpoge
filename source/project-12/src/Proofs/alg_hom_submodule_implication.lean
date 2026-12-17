import Proofs.submodule_weight_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)
open submodule_weight_bounds

theorem submodule_weight_bounds.alg_hom_maps_into_submodule {K σ A : Type} [Field K] [CommRing A] [Algebra K A] (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)

theorem framework_implication_chain_holds_hilbert_nullstellensatz_core : main_theorem_implication_hilbert_nullstellensatz_core := by
  intro h1f _ h_intro_var_6 h_intro_var_3 h_main_hypothesis h_intro_var_17 h_main_hypothesis_6 ι κ φ _ _ _ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_24 z ρ u g τ γ x p _ N y' hA hρ hu hp hN _ hy
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := pos_submodule_weight_bounds_3 (s := s) hk
  have theta_s_le_theta : 3 ≤ base_scale_factor k s * N := (tower_height_product_lower_bound hk main_result_24).trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have valuation_bound_submodule_2 : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : k_sq_plus_k_hilbert_nullstellensatz_core k = k * k + k := by rw [k_sq_plus_k_hilbert_nullstellensatz_core]; ring
  have degree_le_x : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨entrywise_differentiability_quadratic_form_factorization, derivation_i⟩ := h_intro_var_3 ι κ φ n s k ρ u p four_element_fin_vector hρ hu
  obtain ⟨r, hr⟩ : ∃ r : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n),
    r = fun c => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ c) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n,
    U = fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f := ⟨_, rfl⟩
  have hY := h_main_hypothesis h1f ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_24 z ρ u p N y' hρ hp hN hy
  have hπ := h_intro_var_17 h1f ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_24 z ρ u p N y' hu hp hN hy
  have hcp := h_main_hypothesis_6 h1f ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_24 z ρ u p N y' hp hN hy
  have h_k_g_snd := h_intro_var_6 ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_24 g τ γ x p N hA hN
  rw [← hr] at derivation_i hY ⊢
  rw [← hU]
  have hm : ∀ j, (floor_scaled_decay k s (j + 1) N : ℝ) ≤ geometric_decay_term_power_sum_bounds k s (j + 1) * N := fun j =>
    Nat.floor_le (mul_pos (geometric_decay_term_positivity hk j) valuation_bound_submodule_2).le
  have H_product_rule : ∀ (j : ℕ) (P : Fin (floor_scaled_decay k s (j + 1) N) → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n),
      (∀ a, P a ∈ submodule_intersection_condition p n k r τ γ U j) →
      ∏ a, pair_shift (κ := κ) (φ := φ) (s := s) p n (P a) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) _ 1 (N / 4) := fun j P hP => by
    rw [← map_prod, membership_transfer_equivalence]
    refine monotone_submodule_weight_bounds ?_ (power_bound_submodule_weight_bounds_2 (upper_bound_submodule_weight_bounds_2 j) _ (finprod_mem_set_pow hP))
    have h1 := mul_le_mul_of_nonneg_right (bound_submodule_weight_bounds (s := s) hk (j + 1)) valuation_bound_submodule_2.le
    have h2 := mul_le_mul (hm j) (show (k : ℝ) ≤ k_sq_plus_k_hilbert_nullstellensatz_core k by linarith) (by linarith) (mul_pos (geometric_decay_term_positivity hk j) valuation_bound_submodule_2).le
    linarith
  have hI : evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k r ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine submodule_weight_bounds.alg_hom_maps_into_submodule (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) r) fun a ha => monotone_submodule_weight_bounds ?_ (membership_transfer_equivalence.1 (derivation_i a))
    exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (floor_scaled_decay k s (i + 1) N) → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n, (∀ a, P a ∈ submodule_intersection_condition p n k r τ γ U i) →
      ∀ R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s), R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i)) (linear_weighted_base k s (i + 1) * N) →
        R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (accumulated_bound k s (i + 1) * N) →
        (∏ a, pair_shift (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ finsupp_zmod_p_pow p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (rule_kernel_hilbert_nullstellensatz_core κ n x i) from
    fun i P hP R h1 h2 => mem_map_subtype_iff.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 valuation_compat
  subst hij
  have hs : 0 < s := i.pos
  have nu_nonzero_parabolic := mul_le_mul_of_nonneg_right (approximation_norm_le_iff hk hs (show (i : ℕ) + 1 ≤ s from i.2)) valuation_bound_submodule_2.le
  have weight_bound_mul := mul_le_mul_of_nonneg_right (approximation_norm_le_iff hk hs i.2.le) valuation_bound_submodule_2.le
  have hqm : k_sq_plus_k_hilbert_nullstellensatz_core k * floor_scaled_decay k s (i + 1) N + accumulated_bound k s (i + 1) * N ≤ accumulated_bound k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (pos_submodule_weight_bounds_2 hk).le
    rw [recurrence_submodule_weight_bounds i.2]
    linarith
  have product_in_graded_ideal : (∏ a, pair_shift (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ filtration_submodule_graded_ideal_witt_constructions p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N :=
    witt_filtration_valuation_bound.mem_set_c_with_larger_gamma (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (H_product_rule i P hP) valuation_compat) (by linarith)
  refine mem_map_subtype_of_list (mem_map_subtype_iff.2 ⟨product_in_graded_ideal, h_k_g_snd i _ P (hm i) (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨pl, intertwining_structured_decomposition_partition_3, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 intertwining_structured_decomposition_partition_3
  obtain ⟨gb_result, wronskian_valuation_bounds⟩ := hA.1 i f (List.mem_filter.1 hf).2
  have bounded_chart_structure : g i f ≤ k := gb_result ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have one_le_g_i : (1 : ℝ) ≤ g i f := Nat.one_le_cast.2 wronskian_valuation_bounds
  have g_i_le_k : (g i f : ℝ) ≤ k := Nat.cast_le.2 bounded_chart_structure
  show _ ∈ finsupp_zmod_p_pow p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (((recursive_intersection κ n x i ⊓ atom_for_index_i κ n i) ⊓ base_atom_hilbert_nullstellensatz_core κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (nonneg_gap k s (i + 1) (x.2.2.1 i f) + base_scale_factor k s)))
  rw [map_subtype_sup, map_subtype_sup, map_subtype_sup, gb_result]
  obtain ⟨Z₀, zero_set_exists⟩ : ∃ Z₀, Z₀ = finsupp_zmod_p_pow p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (recursive_intersection κ n x i) ⊔ finsupp_zmod_p_pow p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_for_index_i κ n i) ⊔
    finsupp_zmod_p_pow p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (base_atom_hilbert_nullstellensatz_core κ n) ⊔ finsupp_zmod_p_pow p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (nonneg_gap k s (i + 1) (g i f) + base_scale_factor k s))) := ⟨_, rfl⟩
  have shifted_embedding_plus : finsupp_zmod_p_pow p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (recursive_intersection κ n x i) ≤ Z₀ :=
    zero_set_exists ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have h_sub_le_z0 : finsupp_zmod_p_pow p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_for_index_i κ n i) ≤ Z₀ := zero_set_exists ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have mapped_submodule_le_z0 : finsupp_zmod_p_pow p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (base_atom_hilbert_nullstellensatz_core κ n) ≤ Z₀ := zero_set_exists ▸ le_sup_of_le_left le_sup_right
  have cross_block_apply : finsupp_zmod_p_pow p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (nonneg_gap k s (i + 1) (g i f) + base_scale_factor k s))) ≤ Z₀ := zero_set_exists ▸ le_sup_right
  rw [← zero_set_exists]
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ pair_shift (κ := κ) (φ := φ) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (pair_shift (κ := κ) (φ := φ) (s := s) p n).toLinearMap), fun _ => Iff.rfl⟩
  rw [← map_prod, ← morphism_evaluation_at_points]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * base_scale_factor k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, floor_scaled_decay k s (a + 1) N := ⟨_, rfl⟩
  have g23_has_valuation_one : 3 * base_scale_factor k s * N < b := by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have product_le_exponential : (b : ℝ) ≤ 3 * base_scale_factor k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * base_scale_factor k s * N by positivity)]
  have s2_computable : (c : ℝ) ≤ 1 + 2 * geometric_decay_term_power_sum_bounds k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (sum_bound_submodule_weight_bounds hk i.2.le) valuation_bound_submodule_2.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : geometric_decay_term_power_sum_bounds k s (i + 1) * N < floor_scaled_decay k s (i + 1) N + 1 := Nat.lt_floor_add_one _
  have s1 := growth_submodule_weight_bounds hk i.2
  have s2 := epsilon_bound_le_two_lambda hk i.2
  have mul_le_mul_right_3 := mul_le_mul_of_nonneg_right s1 valuation_bound_submodule_2.le
  have h_mul_le_mul_7 := mul_le_mul_of_nonneg_right s2 valuation_bound_submodule_2.le
  obtain ⟨E, hE⟩ : ∃ E, floor_scaled_decay k s (i + 1) N = E + b + c := by
    have : b + c ≤ floor_scaled_decay k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ floor_scaled_decay k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨floor_scaled_decay k s (i + 1) N - (b + c), by omega⟩
  have h_k_exists : (floor_scaled_decay k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have schwarz_lemma_monotonicity : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have index_three : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [h_k_exists, hq] at hqm
  have hle : ((Submodule.span _ {U i f} ⊔ evaluation_submodule_bounded_height_framework p _ n k r ⊔ null p _ n k r τ γ U i) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k) ^
      floor_scaled_decay k s (i + 1) N ≤ Z := by
    rw [hE]
    refine three_term_max_bound (y := k * k) ?_ hI ((null_upper_bound_submodule_weight_bounds i).trans (monotone_submodule_weight_bounds degree_le_x)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact monotone_submodule_weight_bounds (mul_le_mul_of_nonneg_right g_i_le_k (by linarith)) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (membership_transfer_equivalence.1 (entrywise_differentiability_quadratic_form_factorization i i.2 f)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((morphism_evaluation_at_points _).2 ?_)
      have hg : nonneg_gap k s (i + 1) (g i f) = g i f * (geometric_decay_term_power_sum_bounds k s (i + 1) - 2 * geometric_decay_term_power_sum_bounds k s i - 4 * base_scale_factor k s) - 4 * base_scale_factor k s := by
        rw [nonneg_gap, gap_expression, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ geometric_decay_term_power_sum_bounds k s (i + 1) - 2 * geometric_decay_term_power_sum_bounds k s i - 4 * base_scale_factor k s by linarith) one_le_g_i
        linarith
      have := mem_map_subtype_iff.2 (hπ i f (nonneg_gap k s (i + 1) (g i f)) (g i f * E) _ _ (le_max_left _ _) (by
        have h1 : (geometric_decay_term_power_sum_bounds k s (i + 1) - 2 * geometric_decay_term_power_sum_bounds k s i - 4 * base_scale_factor k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i f)
        rw [hg]; push_cast; linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (membership_transfer_equivalence.2 hC) valuation_compat) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g_i_le_k schwarz_lemma_monotonicity) (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [map_subtype_sup] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le h_sub_le_z0 cross_block_apply this
    · rw [evaluation_submodule_bounded_height_framework, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine submodule_weight_bounds.alg_hom_maps_into_submodule (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) r) (Z := Z.comap (LinearMap.mulRight _ C))
        fun a ha => (morphism_evaluation_at_points _).2 ?_
      have h1 := mem_closed_superlevel_iff.1 (power_bound_submodule_weight_bounds_3 inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 (power_bound_submodule_weight_bounds_2 inf_le_right b hB) a ha) (by linarith : (0 : ℝ) ≤ k)
      have := mem_map_subtype_iff.2 (hY i a _ _ (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (membership_transfer_equivalence.2 hC) valuation_compat) (by push_cast; linarith))
      rw [map_subtype_sup] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le h_sub_le_z0 mapped_submodule_le_z0 this
    · rw [hc]
      refine inductive_submodule_bound_submodule_weight_bounds (fun a => floor_scaled_decay k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine set_pow_le_of_finprod_mem (Z := Z.comap (LinearMap.mulRight _ C)) (fun P' hP' => (morphism_evaluation_at_points _).2 ?_) ha
      have hC' : C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine monotone_submodule_weight_bounds ?_ hC
        have := mul_le_mul_of_nonneg_left degree_le_x c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _ (by omega) hC' (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (H_product_rule j P' hP') valuation_compat) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (pair_shift p n C), mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem fun J left_kernel_of_one_minus_eps => ?_)).1 (h_sub_le_z0 (mem_map_subtype_iff.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine shifted_embedding_plus (monotone_bound_sequence x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ (⟨j, hjs⟩ : Fin s))) (linear_weighted_base k s (i + 1) * N) := mem_closed_sublevel_iff.2 fun a ha =>
          (weighted_sum_monotone_in_weights (monotonicity_in_index_transcendence_size_parameter (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans (mem_closed_sublevel_iff.1 hR1 a ha)
        refine monotone_submodule_weight_bounds ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 ((hS J left_kernel_of_one_minus_eps).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (gap_bound hk (show j + 1 < i + 1 by omega) i.2) valuation_bound_submodule_2.le
        show _ ≤ linear_weighted_base k s (j + 1) * N
        linarith
      · refine monotone_submodule_weight_bounds ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hS J left_kernel_of_one_minus_eps).2.1 valuation_compat)
        have := mul_le_mul_of_nonneg_right (antitone_submodule_weight_bounds hk (show j + 1 ≤ i from hj) i.2.le) valuation_bound_submodule_2.le
        show _ ≤ accumulated_bound k s (j + 1) * N
        linarith
  exact hle (finprod_mem_set_pow fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end bounded_height_framework.hilbert_nullstellensatz_core
