import Proofs.weighted_solution_construction
import Proofs.witt_vector_valuation_rename
import Proofs.weight_submodule_bounds

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.combinatorial_weight_encoding
open bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

variable [size_parameter_class]

section h_section_20
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem membership_equiv_under_map_combinatorial_weight_encoding {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n} {x : ℝ} :
    tower_double_exp_bound.algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (tower_double_exp_bound.color_assignment ι κ φ n s)
        _ 1 x ↔ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = tower_double_exp_bound.color_assignment ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => mem_closed_sublevel_iff.2 fun a ha => ?_, fun hQ => witt_filtration_valuation_bound.witt_vector_rename_preserves_valuation_bound h (ω := 1) hQ⟩
  have inj : Function.Injective (tower_double_exp_bound.embed_indexed_object (ι := ι) (κ := κ) (φ := φ) (s := s) n) :=
      fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : tower_double_exp_bound.entropy_method_data ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (tower_double_exp_bound.embed_indexed_object (κ := κ) (φ := φ) (s := s) n v).1.2 = (tower_double_exp_bound.embed_indexed_object (κ := κ)
        (φ := φ) (s :=
        s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := mem_closed_sublevel_iff.1 hQ (Finsupp.mapDomain (tower_double_exp_bound.embed_indexed_object n) a) (by
    rw [tower_double_exp_bound.algebra_equiv_rename_constant_color, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (witt_filtration_valuation_bound.witt_vector_finsupp_map_domain_valuation h 1 a).symm.trans_le this

private theorem norm_monotone_in_index {i j : Fin s} (h : j ≤ i) (l : tower_double_exp_bound.entropy_method_data ι κ φ s) : indicator_function_graded_ideal_witt_constructions
    (tower_double_exp_bound.filtered_prefix_subset κ j) l ≤ indicator_function_graded_ideal_witt_constructions
    (tower_double_exp_bound.filtered_prefix_subset κ i) l := by
  have sub : l ∈ tower_double_exp_bound.filtered_prefix_subset (ι := ι) (φ := φ) κ j → l ∈ tower_double_exp_bound.filtered_prefix_subset (ι := ι)
      (φ := φ) κ i := by
    simp only [tower_double_exp_bound.filtered_prefix_subset, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold indicator_function_graded_ideal_witt_constructions
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

private theorem partial_sum_monotone_combinatorial_weight_encoding {N : ℝ} {y : tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k) →
    tower_double_exp_bound.entropy_method_data ι κ φ s → ℤ}
    (x : encoding_tuple_type ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : tower_double_exp_bound.mapped_submodule_recursive_bound_estimates p (tower_double_exp_bound.color_assignment ι κ φ n s) N y (layer_precondition κ n x j)
        ≤ tower_double_exp_bound.mapped_submodule_recursive_bound_estimates p (tower_double_exp_bound.color_assignment ι κ φ n s) N y
        (iterative_precondition κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [iterative_precondition, dif_pos j.2, tower_double_exp_bound.mapped_submodule_inf_sup_recursive_bound_estimates]
    exact le_sup_right
  | succ i _ ih =>
    rw [iterative_precondition]
    split_ifs
    · rw [tower_double_exp_bound.mapped_submodule_inf_sup_recursive_bound_estimates]
      exact le_sup_of_le_left ih
    · exact ih
end h_section_20


theorem main_result_proof_2 : main_theorem_hypotheses_combinatorial_weight_encoding := by
  intro h1f h_intro_var_6 h_intro_var_3 h_main_hypothesis h_intro_var_13 h_main_hypothesis_2 ι κ φ _ _ _ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index h_indicator_sum z ρ u g τ γ x p _ N y' hA hρ
      hu _ hN _ hy
  have main_result_34 := h_indicator_sum.le
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := tower_double_exp_bound.pos_recursive_bound_estimates_4 (s := s) hk
  have theta_s_le_theta : 3 ≤ tower_double_exp_bound.base_weight k s * N := h_indicator_sum.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have valuation_bound_submodule_2 : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : tower_double_exp_bound.k_sq_plus_k_recursive_bound_estimates k = k * k + k := by rw [tower_double_exp_bound.k_sq_plus_k_recursive_bound_estimates]; ring
  have degree_le_x : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨entrywise_differentiability_quadratic_form_factorization, derivation_i⟩ := h_intro_var_3 ι κ φ n s k ρ u p four_element_fin_vector hρ hu
  obtain ⟨r, hr⟩ : ∃ r : witt_vector_family p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n),
    r = fun c => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ c) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n,
    U = fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f := ⟨_, rfl⟩
  have hY := h_main_hypothesis h1f ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_34 z ρ u p N y' hρ hy
  have hπ := h_intro_var_13 h1f ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_34 z ρ u p N y' hu hy
  have hcp := h_main_hypothesis_2 h1f ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_34 z ρ u p N y' hy
  have h_k_g_snd := h_intro_var_6 ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_34 g τ γ x p N hA hN
  rw [← hr] at derivation_i hY ⊢
  rw [← hU]
  have hm : ∀ j, (tower_double_exp_bound.floor_scaled_geometric_coefficient k s (j + 1) N : ℝ) ≤ tower_double_exp_bound.geometric_term k s (j + 1) * N :=
      fun j =>
    Nat.floor_le (mul_pos (tower_double_exp_bound.succ_pos_recursive_bound_estimates hk j) valuation_bound_submodule_2).le
  have H_product_rule : ∀ (j : ℕ) (P : Fin (tower_double_exp_bound.floor_scaled_geometric_coefficient k s (j + 1) N) → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      fun _ : ι => n),
      (∀ a, P a ∈ tower_double_exp_bound.submodule_intersection_construction_recursive_bound_estimates p n k r τ γ U j) →
      ∏ a, tower_double_exp_bound.algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n (P a) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (tower_double_exp_bound.color_assignment
          ι κ φ n s) _ 1 (N / 4) :=
          fun j P hP => by
    rw [← map_prod, membership_equiv_under_map_combinatorial_weight_encoding]
    refine tower_double_exp_bound.weight_bounded_monotone ?_ (tower_double_exp_bound.weight_power_bound_recursive_bound_estimates (tower_double_exp_bound.upper_bound_recursive_bound_estimates j) _ (product_in_power
        hP))
    have h1 := mul_le_mul_of_nonneg_right (tower_double_exp_bound.times_bound (s := s) hk (j + 1))
        valuation_bound_submodule_2.le
    have h2 := mul_le_mul (hm j) (show
        (k : ℝ) ≤ tower_double_exp_bound.k_sq_plus_k_recursive_bound_estimates k
            by linarith) (by linarith) (mul_pos (tower_double_exp_bound.succ_pos_recursive_bound_estimates hk j) valuation_bound_submodule_2).le
    linarith
  have hI : evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k r ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine poly_eval_in_submodule (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (fun _ : κ => n) r) fun a ha => tower_double_exp_bound.weight_bounded_monotone ?_
        (membership_equiv_under_map_combinatorial_weight_encoding.1 (derivation_i a))
    exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (tower_double_exp_bound.floor_scaled_geometric_coefficient k s (i + 1) N) → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n, (∀ a,
          P a ∈ tower_double_exp_bound.submodule_intersection_construction_recursive_bound_estimates p n k r τ γ U i) →
      ∀ R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (tower_double_exp_bound.color_assignment ι κ φ n s), R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions
          (tower_double_exp_bound.filtered_prefix_subset κ i)) (tower_double_exp_bound.scaled_weight_recursive_bound_estimates k s
          (i + 1) * N) →
        R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (tower_double_exp_bound.partial_sum_bound_recursive_bound_estimates_2 k s (i + 1) * N) →
        (∏ a, tower_double_exp_bound.algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ tower_double_exp_bound.mapped_submodule_recursive_bound_estimates
            p (tower_double_exp_bound.color_assignment ι κ φ n s) N y'
            (layer_precondition κ n x i) from
    fun i P hP R h1 h2 => tower_double_exp_bound.mapped_submodule_membership.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 valuation_compat
  subst hij
  have hs : 0 < s := i.pos
  have nu_nonzero_parabolic := mul_le_mul_of_nonneg_right (tower_double_exp_bound.upper_bound_two_thirds_recursive_bound_estimates hk hs (show (i : ℕ) + 1 ≤ s from i.2))
      valuation_bound_submodule_2.le
  have weight_bound_mul := mul_le_mul_of_nonneg_right (tower_double_exp_bound.upper_bound_two_thirds_recursive_bound_estimates hk hs i.2.le) valuation_bound_submodule_2.le
  have hqm : tower_double_exp_bound.k_sq_plus_k_recursive_bound_estimates k * tower_double_exp_bound.floor_scaled_geometric_coefficient k s (i + 1) N + tower_double_exp_bound.partial_sum_bound_recursive_bound_estimates_2 k s (i + 1)
      * N ≤ tower_double_exp_bound.partial_sum_bound_recursive_bound_estimates_2 k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (tower_double_exp_bound.pos_recursive_bound_estimates_3 hk).le
    rw [tower_double_exp_bound.recurrence_relation i.2]
    linarith
  have product_in_graded_ideal_2 : (∏ a, tower_double_exp_bound.algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ filtration_submodule_graded_ideal_witt_constructions p
      (tower_double_exp_bound.color_assignment ι κ φ n s)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N :=
    witt_filtration_valuation_bound.mem_set_c_with_larger_gamma (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (H_product_rule i P hP) valuation_compat) (by linarith)
  refine tower_double_exp_bound.mapped_submodule_list_join (tower_double_exp_bound.mapped_submodule_membership.2 ⟨product_in_graded_ideal_2, h_k_g_snd i _ P (hm i)
      (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨pl, intertwining_structured_decomposition_partition_3, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 intertwining_structured_decomposition_partition_3
  obtain ⟨gb_result, wronskian_valuation_bounds⟩ := hA.1 i f (List.mem_filter.1 hf).2
  have bounded_chart_structure : g i f ≤ k := gb_result ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have one_le_g_i : (1 : ℝ) ≤ g i f := Nat.one_le_cast.2 wronskian_valuation_bounds
  have g_i_le_k : (g i f : ℝ) ≤ k := Nat.cast_le.2 bounded_chart_structure
  show _ ∈ tower_double_exp_bound.mapped_submodule_recursive_bound_estimates p (tower_double_exp_bound.color_assignment ι κ φ n s) N y' (((iterative_precondition κ n x i ⊓
      base_precondition_recursive_bound_estimates κ n i) ⊓ tower_double_exp_bound.base_hyperedge κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (tower_double_exp_bound.natural_log_evaluation k s (i + 1) (x.2.2.1 i
        f) + tower_double_exp_bound.base_weight k s)))
  rw [tower_double_exp_bound.mapped_submodule_inf_sup_recursive_bound_estimates, tower_double_exp_bound.mapped_submodule_inf_sup_recursive_bound_estimates, tower_double_exp_bound.mapped_submodule_inf_sup_recursive_bound_estimates, gb_result]
  obtain ⟨Z₀, zero_set_exists⟩ : ∃ Z₀, Z₀ = tower_double_exp_bound.mapped_submodule_recursive_bound_estimates p (tower_double_exp_bound.color_assignment ι κ φ n s) N y'
      (iterative_precondition κ n x i) ⊔ tower_double_exp_bound.mapped_submodule_recursive_bound_estimates p
      (tower_double_exp_bound.color_assignment ι κ φ n s) N y' (base_precondition_recursive_bound_estimates κ n i) ⊔
    tower_double_exp_bound.mapped_submodule_recursive_bound_estimates p (tower_double_exp_bound.color_assignment ι κ φ n s) N y' (tower_double_exp_bound.base_hyperedge κ n) ⊔
        tower_double_exp_bound.mapped_submodule_recursive_bound_estimates p (tower_double_exp_bound.color_assignment ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (tower_double_exp_bound.natural_log_evaluation k s (i + 1) (g i f) +
          tower_double_exp_bound.base_weight k s))) := ⟨_,
          rfl⟩
  have shifted_embedding_plus : tower_double_exp_bound.mapped_submodule_recursive_bound_estimates p (tower_double_exp_bound.color_assignment ι κ φ n s) N y' (iterative_precondition κ n x i) ≤ Z₀ :=
    zero_set_exists ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have h_sub_le_z0 : tower_double_exp_bound.mapped_submodule_recursive_bound_estimates p (tower_double_exp_bound.color_assignment ι κ φ n s) N y' (base_precondition_recursive_bound_estimates κ n i) ≤ Z₀ := zero_set_exists ▸
      le_sup_of_le_left
      (le_sup_of_le_left le_sup_right)
  have mapped_submodule_le_z0 : tower_double_exp_bound.mapped_submodule_recursive_bound_estimates p (tower_double_exp_bound.color_assignment ι κ φ n s) N y' (tower_double_exp_bound.base_hyperedge κ n) ≤
      Z₀ := zero_set_exists ▸ le_sup_of_le_left le_sup_right
  have cross_block_apply : tower_double_exp_bound.mapped_submodule_recursive_bound_estimates p (tower_double_exp_bound.color_assignment ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (tower_double_exp_bound.natural_log_evaluation k s (i + 1)
          (g i f) + tower_double_exp_bound.base_weight k s))) ≤ Z₀ := zero_set_exists ▸ le_sup_right
  rw [← zero_set_exists]
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ tower_double_exp_bound.algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (tower_double_exp_bound.algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p
        n).toLinearMap),
        fun _ => Iff.rfl⟩
  rw [← map_prod, ← morphism_evaluation_at_points]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * tower_double_exp_bound.base_weight k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, tower_double_exp_bound.floor_scaled_geometric_coefficient k s (a + 1) N := ⟨_, rfl⟩
  have exponential_size_bound : 3 * tower_double_exp_bound.base_weight k s * N < b :=
      by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have product_le_exponential : (b : ℝ) ≤ 3 * tower_double_exp_bound.base_weight k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * tower_double_exp_bound.base_weight k s * N by positivity)]
  have s2_computable : (c : ℝ) ≤ 1 + 2 * tower_double_exp_bound.geometric_term k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (tower_double_exp_bound.partial_sum_bound_recursive_bound_estimates_3 hk i.2.le) valuation_bound_submodule_2.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : tower_double_exp_bound.geometric_term k s (i + 1) * N < tower_double_exp_bound.floor_scaled_geometric_coefficient k s (i + 1) N + 1 :=
      Nat.lt_floor_add_one _
  have s1 := tower_double_exp_bound.growth_factor_recursive_bound_estimates hk i.2
  have s2 := tower_double_exp_bound.lower_bound_on_sequence_term hk i.2
  have mul_le_mul_right_4 := mul_le_mul_of_nonneg_right s1 valuation_bound_submodule_2.le
  have h_mul_le_mul_7 := mul_le_mul_of_nonneg_right s2 valuation_bound_submodule_2.le
  obtain ⟨E, hE⟩ : ∃ E, tower_double_exp_bound.floor_scaled_geometric_coefficient k s (i + 1) N = E + b + c := by
    have : b + c ≤ tower_double_exp_bound.floor_scaled_geometric_coefficient k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ tower_double_exp_bound.floor_scaled_geometric_coefficient k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨tower_double_exp_bound.floor_scaled_geometric_coefficient k s (i + 1) N - (b + c), by omega⟩
  have h_k_exists : (tower_double_exp_bound.floor_scaled_geometric_coefficient k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have schwarz_lemma_monotonicity : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have index_three : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [h_k_exists, hq] at hqm
  have hle : ((Submodule.span _
      {U i f} ⊔ evaluation_submodule_bounded_height_framework p _ n k r ⊔ null p _ n k r τ γ U i) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k) ^
      tower_double_exp_bound.floor_scaled_geometric_coefficient k s (i + 1) N ≤ Z := by
    rw [hE]
    refine tower_double_exp_bound.weight_triple_bound (y := k * k) ?_ hI ((tower_double_exp_bound.null_upper_bound_recursive_bound_estimates i).trans
        (tower_double_exp_bound.weight_bounded_monotone degree_le_x)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact tower_double_exp_bound.weight_bounded_monotone (mul_le_mul_of_nonneg_right g_i_le_k
          (by linarith)) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (membership_equiv_under_map_combinatorial_weight_encoding.1 (entrywise_differentiability_quadratic_form_factorization i i.2 f)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((morphism_evaluation_at_points _).2 ?_)
      have hg : tower_double_exp_bound.natural_log_evaluation k s (i + 1) (g i f) = g i f * (tower_double_exp_bound.geometric_term k s
          (i + 1) - 2 * tower_double_exp_bound.geometric_term k s i - 4 * tower_double_exp_bound.base_weight k s) - 4 *
              tower_double_exp_bound.base_weight k s := by
        rw [tower_double_exp_bound.natural_log_evaluation, tower_double_exp_bound.weighted_coefficient_difference, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ tower_double_exp_bound.geometric_term k s
            (i + 1) - 2 * tower_double_exp_bound.geometric_term k s i - 4 * tower_double_exp_bound.base_weight k s by linarith) one_le_g_i
        linarith
      have := tower_double_exp_bound.mapped_submodule_membership.2 (hπ i f (tower_double_exp_bound.natural_log_evaluation k s (i + 1) (g i f)) (g i f *
          E) _ _ (le_max_left _ _) (by
        have h1 : (tower_double_exp_bound.geometric_term k s (i + 1) - 2 * tower_double_exp_bound.geometric_term k s i - 4 *
            tower_double_exp_bound.base_weight k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i f)
        rw [hg]; push_cast; linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (membership_equiv_under_map_combinatorial_weight_encoding.2 hC) valuation_compat) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g_i_le_k schwarz_lemma_monotonicity)
            (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [tower_double_exp_bound.mapped_submodule_inf_sup_recursive_bound_estimates] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le h_sub_le_z0 cross_block_apply this
    · rw [evaluation_submodule_bounded_height_framework, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine poly_eval_in_submodule (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) r) (Z := Z.comap
          (LinearMap.mulRight _ C))
        fun a ha => (morphism_evaluation_at_points _).2 ?_
      have h1 := mem_closed_superlevel_iff.1 (tower_double_exp_bound.weight_power_bound_variant inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 (tower_double_exp_bound.weight_power_bound_recursive_bound_estimates inf_le_right b hB) a
          ha)
          (by linarith : (0 : ℝ) ≤ k)
      have := tower_double_exp_bound.mapped_submodule_membership.2 (hY i a _ _
          (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (membership_equiv_under_map_combinatorial_weight_encoding.2 hC) valuation_compat) (by push_cast; linarith))
      rw [tower_double_exp_bound.mapped_submodule_inf_sup_recursive_bound_estimates] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le h_sub_le_z0 mapped_submodule_le_z0 this
    · rw [hc]
      refine tower_double_exp_bound.inductive_submodule_bound_recursive_bound_estimates
          (fun a => tower_double_exp_bound.floor_scaled_geometric_coefficient k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine power_le_iff_products_in (Z := Z.comap (LinearMap.mulRight _ C))
          (fun P' hP' => (morphism_evaluation_at_points _).2 ?_) ha
      have hC' : C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine tower_double_exp_bound.weight_bounded_monotone ?_ hC
        have := mul_le_mul_of_nonneg_left degree_le_x c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _
          (by omega) hC' (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (H_product_rule j P' hP') valuation_compat) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (tower_double_exp_bound.algebra_equiv_rename_constant_color p n C),
          mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem
          fun J left_kernel_of_one_minus_eps => ?_)).1 (h_sub_le_z0 (tower_double_exp_bound.mapped_submodule_membership.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine shifted_embedding_plus (partial_sum_monotone_combinatorial_weight_encoding x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (tower_double_exp_bound.filtered_prefix_subset κ (⟨j, hjs⟩ : Fin s))) (tower_double_exp_bound.scaled_weight_recursive_bound_estimates
          k s (i + 1) * N) :=
          mem_closed_sublevel_iff.2 fun a ha =>
          (weighted_sum_monotone_in_weights (norm_monotone_in_index (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans
              (mem_closed_sublevel_iff.1 hR1 a ha)
        refine tower_double_exp_bound.weight_bounded_monotone ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 ((hS J left_kernel_of_one_minus_eps).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (tower_double_exp_bound.strict_decreasing_with_offset hk (show j + 1 < i + 1
            by omega) i.2) valuation_bound_submodule_2.le
        show _ ≤ tower_double_exp_bound.scaled_weight_recursive_bound_estimates k s (j + 1) * N
        linarith
      · refine tower_double_exp_bound.weight_bounded_monotone ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hS J left_kernel_of_one_minus_eps).2.1 valuation_compat)
        have := mul_le_mul_of_nonneg_right (tower_double_exp_bound.monotone_decreasing_recursive_bound_estimates hk (show j + 1 ≤ i from hj)
            i.2.le) valuation_bound_submodule_2.le
        show _ ≤ tower_double_exp_bound.partial_sum_bound_recursive_bound_estimates_2 k s (j + 1) * N
        linarith
  exact hle (product_in_power fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end multivariate_polynomial_homogeneous.combinatorial_weight_encoding
