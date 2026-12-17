module

public import Proofs.fiberwise_module_lift
public import Proofs.galois_field_decomposition
public import Proofs.uniformity_distribution_bound
public import Proofs.index_restriction_decomposition
public import Proofs.eigenvalue_disjointness
public import Proofs.stabilizer_distance_bound
public import Proofs.finset_sum_pairing_identities
public import Proofs.inner_product_sum_bounds
public import Proofs.independence_factorization
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.renaming_dependent_functions

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.distribution_approximation_estimates.fiber_sum_fixed_point_properties

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

theorem finset_sum_distance_triangle_inequality {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

theorem measurable_product_map {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ σ : Type} {Z : product_finite_type → Γ} (s : Finset σ)
    {u : σ → W.M.F} (hu : ∀ i, stabilizer_of_coloring Z (u i)) : stabilizer_of_coloring Z (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => intro g _; exact smul_zero_eq_zero_indexed_family_kernel_3 g
  | cons i l ih =>
    intro g hg
    simp only [List.map_cons, List.foldr_cons]
    rw [smul_add_distributive, hu i g hg, ih g hg]

def box_zmod_equiv {ι κ : Type} (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (Γ Δ : Type) :
    (κ → Γ) × (ι → Δ) ≃ ∀ b : ι, Δ × ({k // block_diagonal_matrix_house_bound_infrastructure k = b} → Γ) where
  toFun p b := (p.2 b, fun k => p.1 k.1)
  invFun g := (fun k => (g (block_diagonal_matrix_house_bound_infrastructure k)).2 ⟨k, rfl⟩, fun b => (g b).1)
  left_inv _ := rfl
  right_inv g := by
    funext b
    refine Prod.ext rfl ?_
    funext ⟨k, hk⟩
    subst hk
    rfl

def fiber_equiv_zmod {ι κ : Type} (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (Γ : Type) : (∀ b : ι, {k // block_diagonal_matrix_house_bound_infrastructure k = b} → Γ) ≃ (κ → Γ) where
  toFun g k := g (block_diagonal_matrix_house_bound_infrastructure k) ⟨k, rfl⟩
  invFun h _ k := h k.1
  left_inv g := by
    funext b ⟨k, hk⟩
    subst hk
    rfl
  right_inv _ := rfl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_of_eqv_elements_is_eqv (w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {x y : w.W.M.F} (hx : is_nonpositive_on_special_set x) (hy : is_nonpositive_on_special_set y) : is_nonpositive_on_special_set (x ⊞₂ y) := by
  have := field_galois_approximation.stabilizer_and_nonnegativity_preservation.independent_sum_preserves_condition w Finset.univ ![x, y] (fun i => by fin_cases i <;> simpa)
  simpa [fin_two_sum_eq_pair_add] using this

variable (E : main_structure_spectral_character_approximation L)

theorem evaluation_is_binary (f : main_structure_spectral_character_approximation.quotient_valid_sections L) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (μ : ℝ) :
    E.mk_word f τ i μ = 0 ∨ E.mk_word f τ i μ = 1 := by
  by_cases h : ∃ j < E.alg_closure_zmod_p_unitary_approximation_setup, μ ∈ E.union_of_sets_for_block j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [main_structure_spectral_character_approximation.eigenvalue_support_properties.f_on_eigenvalue_support E f hj hμ]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · push_neg at h
    exact Or.inl (main_structure_spectral_character_approximation.eigenvalue_support_properties.f_off_eigenvalue_support_zero E f h)

theorem disjoint_support_product_vanishes {f f' : main_structure_spectral_character_approximation.quotient_valid_sections L} (hd : ∀ τ j, f τ j ≠ 0 → f' τ j = 0)
    (τ : L ≃ₐ[ℚ] L) (i : ℕ) (μ : ℝ) : (E.mk_word f τ i μ : ℝ) * E.mk_word f' τ i μ = 0 := by
  by_cases h : ∃ j < E.alg_closure_zmod_p_unitary_approximation_setup, μ ∈ E.union_of_sets_for_block j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [main_structure_spectral_character_approximation.eigenvalue_support_properties.f_on_eigenvalue_support E f hj hμ, main_structure_spectral_character_approximation.eigenvalue_support_properties.f_on_eigenvalue_support E f' hj hμ]
    by_cases hf : f τ j = 0
    · simp [hf]
    · simp [hd τ j hf]
  · push_neg at h
    simp [main_structure_spectral_character_approximation.eigenvalue_support_properties.f_off_eigenvalue_support_zero E f h]

theorem bilinear_form_disjoint_vanishes (m : ℕ) {f f' : main_structure_spectral_character_approximation.quotient_valid_sections L} (hd : ∀ τ j, f τ j ≠ 0 → f' τ j = 0) :
    automorphism_family_distance m (E.mk_word f) (E.mk_word f') = 0 := by
  unfold automorphism_family_distance
  refine Finset.sum_eq_zero fun τ _ => ?_
  unfold weighted_integral_sum_additive_combinatorics_sieve
  simp [disjoint_support_product_vanishes E hd τ]

theorem at_most_one_nonzero_per_evaluation {κ : Type} (s : Finset κ) (f : κ → main_structure_spectral_character_approximation.quotient_valid_sections L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    (∀ k ∈ s, f k τ j = 0) ∨ ∃ k₀ ∈ s, ∀ k ∈ s, k ≠ k₀ → f k τ j = 0 := by
  by_cases h : ∃ k₀ ∈ s, f k₀ τ j ≠ 0
  · obtain ⟨k₀, hk₀, kernel_nonzero_2⟩ := h
    exact Or.inr ⟨k₀, hk₀, fun k hk degree_le_x => hd k₀ hk₀ k hk (Ne.symm degree_le_x) τ j kernel_nonzero_2⟩
  · push_neg at h
    exact Or.inl h

theorem sparse_sum_bound {κ : Type} (s : Finset κ) (f : κ → main_structure_spectral_character_approximation.quotient_valid_sections L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) {m : ℕ}
    (hf : ∀ k τ j, f k τ j ≤ m) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : ∑ k ∈ s, f k τ j ≤ m := by
  rcases at_most_one_nonzero_per_evaluation s f hd τ j with h0 | ⟨k₀, hk₀, h0⟩
  · rw [Finset.sum_eq_zero h0]
    exact Nat.zero_le _
  · rw [Finset.sum_eq_single k₀ h0 (fun h => absurd hk₀ h)]
    exact hf _ _ _

theorem expectation_additive_on_disjoint_supports {κ : Type} (s : Finset κ) (f : κ → main_structure_spectral_character_approximation.quotient_valid_sections L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) :
    E.mk_word (fun τ j => ∑ k ∈ s, f k τ j) = ∑ k ∈ s, E.mk_word (f k) := by
  funext τ i μ
  simp only [Finset.sum_apply]
  by_cases h : ∃ j < E.alg_closure_zmod_p_unitary_approximation_setup, μ ∈ E.union_of_sets_for_block j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [main_structure_spectral_character_approximation.eigenvalue_support_properties.f_on_eigenvalue_support E _ hj hμ,
      Finset.sum_congr rfl fun k _ => main_structure_spectral_character_approximation.eigenvalue_support_properties.f_on_eigenvalue_support E (f k) hj hμ]
    rcases at_most_one_nonzero_per_evaluation s f hd τ j with h0 | ⟨k₀, hk₀, h0⟩
    · rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero fun k hk => by simp [h0 k hk]]
      simp
    · rw [Finset.sum_eq_single k₀ h0 (fun h => absurd hk₀ h),
        Finset.sum_eq_single k₀ (fun k hk degree_le_x => by simp [h0 k hk degree_le_x]) (fun h => absurd hk₀ h)]
  · push_neg at h
    rw [main_structure_spectral_character_approximation.eigenvalue_support_properties.f_off_eigenvalue_support_zero E _ h]
    exact (Finset.sum_eq_zero fun k _ => main_structure_spectral_character_approximation.eigenvalue_support_properties.f_off_eigenvalue_support_zero E (f k) h).symm

end spectral_character_approximation.distribution_approximation_estimates.fiber_sum_fixed_point_properties

namespace spectral_character_approximation.distribution_approximation_estimates

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field fiber_sum_fixed_point_properties

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gray_code_list (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ infinite_place_coefficient_data k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q'),
      E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle →
    ∀ f : κ → main_structure_spectral_character_approximation.quotient_valid_sections L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → block_diagonal_matrix_house_bound_infrastructure k = block_diagonal_matrix_house_bound_infrastructure k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      dist (span_of_finset_pairwise Finset.univ (fun k₁ => E.ℛ.sieve_map_definition (E.mk_word (f k₁)) q (X k₁)) ⊞₂ E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle)
        (E.lifted_module_construction block_diagonal_matrix_house_bound_infrastructure f q' full_theorem_hypotheses_bundle ⊞₂ E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ≤ (E.Z ^ k)⁻¹ := by
  intro infinite_place_coefficient_data k
  refine ⟨4 * infinite_place_coefficient_data + k + 4, ?_⟩
  intro E hE ι κ _ _ _ _ block_diagonal_matrix_house_bound_infrastructure m q q' _ _ X full_theorem_hypotheses_bundle hF f hf hd
  obtain ⟨hm1, witt_map_eq, hU, -, h_card_bound_24, -, -, hq, hq', h_eq_q, -, -⟩ := hF
  haveI : E.w.W.IsDense := E.w.toExt.is_dense_field_ext
  have hcR : 4 * infinite_place_coefficient_data + k + 4 ≤ E.nat_matrix_to_real := hE.1
  have hZT : E.Z ^ (4 * infinite_place_coefficient_data + k + 4) ≤ E.sc.T := hE.2.1
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hmn : m ≤ E.sc.n := by exact_mod_cast witt_map_eq.trans E.z_le_sc_n
  have h_cong_lift : ∀ g : main_structure_spectral_character_approximation.quotient_valid_sections L, (∀ τ j, g τ j ≤ m) → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (E.mk_word g) :=
    fun g hg => ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, main_structure_spectral_character_approximation.approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E hg⟩
  have hdb : ∀ b, ∀ k ∈ Finset.univ.filter (fun k => block_diagonal_matrix_house_bound_infrastructure k = b),
      ∀ k' ∈ Finset.univ.filter (fun k => block_diagonal_matrix_house_bound_infrastructure k = b), k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0 := by
    intro b k hk k' hk' kernel_nonzero_2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
    exact hd k k' kernel_nonzero_2 (hk.trans hk'.symm)
  have hsum : ∀ b, (∑ k : {k // block_diagonal_matrix_house_bound_infrastructure k = b}, E.mk_word (f k.1)) = E.mk_word (main_structure_spectral_character_approximation.fiberwise_sum block_diagonal_matrix_house_bound_infrastructure f b) := by
    intro b
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => block_diagonal_matrix_house_bound_infrastructure k = b) (fun k => by simp) (fun k => E.mk_word (f k))]
    exact (expectation_additive_on_disjoint_supports E _ f (hdb b)).symm
  have log_norm_bound_2 : ∀ b, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (∑ k : {k // block_diagonal_matrix_house_bound_infrastructure k = b}, E.mk_word (f k.1)) := by
    intro b
    rw [hsum b]
    exact h_cong_lift _ fun τ j => sparse_sum_bound _ f (hdb b) hf τ j
  have h_le_self_pow_2 : E.Z ^ infinite_place_coefficient_data ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have h0 : (0 : ℝ) ≤ E.Z ^ infinite_place_coefficient_data := by positivity
    have h4 : (E.Z ^ infinite_place_coefficient_data) ^ 4 ≤ E.sc.T := by
      calc (E.Z ^ infinite_place_coefficient_data) ^ 4 = E.Z ^ (4 * infinite_place_coefficient_data) := by rw [← pow_mul, mul_comm]
        _ ≤ E.Z ^ (4 * infinite_place_coefficient_data + k + 4) := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ E.sc.T := hZT
    have bounded_rational_projection_from_linear_map : ((E.Z ^ infinite_place_coefficient_data) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ = E.Z ^ infinite_place_coefficient_data := Real.pow_rpow_inv_natCast h0 (by norm_num)
    calc E.Z ^ infinite_place_coefficient_data = ((E.Z ^ infinite_place_coefficient_data) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ := bounded_rational_projection_from_linear_map.symm
      _ ≤ E.sc.T ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      _ = E.sc.T ^ (1 / 4 : ℝ) := by norm_num
  have hcard : ∀ b, (Fintype.card {k // block_diagonal_matrix_house_bound_infrastructure k = b} : ℝ) ≤ E.sc.T ^ (1 / 4 : ℝ) := fun b =>
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) (h_card_bound_24.trans h_le_self_pow_2)
  have h_card_bound_30 : (Fintype.card E.w.D : ℝ) * q' ≤ E.sc.τ * q / 8 := by
    have : (0 : ℝ) ≤ (Fintype.card E.w.D : ℝ) * q' := by positivity
    linarith
  have hY : uniform_random_variable fun o (b : ι) => ((full_theorem_hypotheses_bundle b o, fun k : {k // block_diagonal_matrix_house_bound_infrastructure k = b} => X k.1 o) :
      vec_mod_q E.w.D q' × ({k // block_diagonal_matrix_house_bound_infrastructure k = b} → vec_mod_q E.w.D q)) :=
    independent_family_measure.indep_equiv_map hU (box_zmod_equiv block_diagonal_matrix_house_bound_infrastructure _ _)
  obtain ⟨b_in_k0, h_diag_nonneg⟩ := indep_pi_iff.mp hY
  have indep_pair_prob : mutually_independent X := (indep_pi_iff.mp (independent_family_measure.indep_fst hU)).2
  have four_k_eq : ∀ k, uniform_random_variable (X k) := (indep_pi_iff.mp (independent_family_measure.indep_fst hU)).1
  have h_witness_59 : ∀ b, uniform_random_variable (full_theorem_hypotheses_bundle b) := fun b => independent_family_measure.indep_fst (b_in_k0 b)
  have h_gray_code := fun b => E.ℛ.gray_code_list (κ := {k // block_diagonal_matrix_house_bound_infrastructure k = b}) (m := m) (q := q) (q' := q')
    (fun k => E.mk_word (f k.1)) (by omega) (by omega) (fun k => h_cong_lift _ (hf k.1)) (log_norm_bound_2 b)
    (fun k l exists_compatible_beta => bilinear_form_disjoint_vanishes E m fun τ j kernel_nonzero_2 =>
      hd k.1 l.1 (fun h => exists_compatible_beta (Subtype.ext h)) (k.2.trans l.2.symm) τ j kernel_nonzero_2)
    (fun k τ j μ => evaluation_is_binary E (f k.1) τ j μ) (hcard b) hq hq' h_card_bound_30 (full_theorem_hypotheses_bundle b) (fun k => X k.1) (b_in_k0 b)
  set u : ι → E.w.W.M.F := fun b =>
    span_of_finset_pairwise Finset.univ fun k : {k // block_diagonal_matrix_house_bound_infrastructure k = b} => E.ℛ.sieve_map_definition (E.mk_word (f k.1)) q (X k.1) with hu
  set v : ι → E.w.W.M.F := fun b =>
    kernel_quotient_path_construction E.w.W fun o (k : {k // block_diagonal_matrix_house_bound_infrastructure k = b}) => E.w.elementary_row_map 1 (X k.1) (fun o' => -E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o') o with boolean_component_weight
  set r : ι → E.w.W.M.F := fun b =>
    E.ℛ.sieve_map_definition (∑ k : {k // block_diagonal_matrix_house_bound_infrastructure k = b}, E.mk_word (f k.1)) q' (full_theorem_hypotheses_bundle b) with hr
  have hMb : ∀ b, dist (u b ⊞₂ v b) (r b ⊞₂ v b) ≤ E.sc.e * E.sc.T ^ 2 * Fintype.card {k // block_diagonal_matrix_house_bound_infrastructure k = b} :=
    fun b => (h_gray_code b).2.1
  have hA : ∀ b, uniform_random_variable fun o (k : {k // block_diagonal_matrix_house_bound_infrastructure k = b}) => E.w.elementary_row_map 1 (X k.1) (fun o' => -E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o') o :=
    fun b => independent_family_measure.pair_independent_snd (h_gray_code b).1
  have mutually_indep : mutually_independent fun b o (k : {k // block_diagonal_matrix_house_bound_infrastructure k = b}) =>
      E.w.elementary_row_map 1 (X k.1) (fun o' => -E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o') o :=
    additive_combinatorics_sieve.injective_map_composition h_diag_nonneg fun b p k => add_basis_repr_to_zmod (E.w.basis_poly_term 1) (p.2 k) (-lift_vec_to_O (E.w.basis_poly_term 1) p.1)
  have lex_value_group : uniform_random_variable fun o (b : ι) (k : {k // block_diagonal_matrix_house_bound_infrastructure k = b}) =>
      E.w.elementary_row_map 1 (X k.1) (fun o' => -E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o') o :=
    (indep_pi_iff (E := fun b o (k : {k // block_diagonal_matrix_house_bound_infrastructure k = b}) =>
      E.w.elementary_row_map 1 (X k.1) (fun o' => -E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o') o)).mpr ⟨hA, mutually_indep⟩
  have h_weight_membership : uniform_random_variable fun o k₁ => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k₁ o := independent_family_measure.indep_equiv_map lex_value_group (fiber_equiv_zmod block_diagonal_matrix_house_bound_infrastructure _)
  obtain ⟨integral_sq_bound, h_indep_pi_3⟩ := indep_pi_iff.mp h_weight_membership
  have h_kernel_nonpositive : ∀ k₁, is_nonpositive_on_special_set (kernel_quotient_path_construction E.w.W (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k₁)) ∧
      stabilizer_of_coloring (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k₁) (kernel_quotient_path_construction E.w.W (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k₁)) :=
    fun k₁ => ⟨loc_implies_of_construction (integral_sq_bound k₁).1, W_Z_satisfies_predicate (integral_sq_bound k₁).1⟩
  obtain ⟨term_ikvlyi, hK₂, h_submodule_mem, -⟩ := exists_normed_set_containing_family h_indep_pi_3 h_kernel_nonpositive
  have hvb : ∀ b, v b = span_of_finset_pairwise Finset.univ fun k₁ : {k // block_diagonal_matrix_house_bound_infrastructure k = b} => kernel_quotient_path_construction E.w.W (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k₁.1) := by
    intro b
    refine (indep_conditional_expectation_factorization (hA b) Finset.univ fun o o' => ?_).trans (finset_sum_congr_modular_pair_constructions fun k₁ _ => ?_)
    · simp [funext_iff]
    · obtain ⟨k₁, rfl⟩ := k₁
      rfl
  have h_analytic_4 : E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle = span_of_finset_pairwise Finset.univ v := by
    have h0 : E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle = span_of_finset_pairwise Finset.univ fun k₁ => kernel_quotient_path_construction E.w.W (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k₁) :=
      indep_conditional_expectation_factorization h_weight_membership Finset.univ fun o o' => by simp [funext_iff]
    rw [h0]
    refine hK₂.sum_equality_from_pairing (fun k₁ _ => h_submodule_mem k₁) (fun b _ => ?_) fun z hz => ?_
    · rw [hvb b]
      exact hK₂.finsum_mem_cone fun k₁ _ => h_submodule_mem k₁.1
    · rw [← Fintype.sum_fiberwise block_diagonal_matrix_house_bound_infrastructure]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hvb b]
      exact (hK₂.pairing_finset_sum hz fun k₁ _ => h_submodule_mem k₁.1).symm
  have h_nonpos_stabilizer : ∀ k₁, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (E.mk_word (f k₁)) q (X k₁)) ∧ stabilizer_of_coloring (X k₁) (E.ℛ.sieve_map_definition (E.mk_word (f k₁)) q (X k₁)) :=
    fun k₁ => ⟨E.ℛ.apply_satisfies (X k₁) (h_cong_lift _ (hf k₁)) hq (four_k_eq k₁), E.ℛ.fix (X k₁) (h_cong_lift _ (hf k₁)) hq (four_k_eq k₁)⟩
  obtain ⟨𝒦, hK, hmem, -⟩ := exists_normed_set_containing_family indep_pair_prob h_nonpos_stabilizer
  have hreg : span_of_finset_pairwise Finset.univ (fun k₁ => E.ℛ.sieve_map_definition (E.mk_word (f k₁)) q (X k₁)) = span_of_finset_pairwise Finset.univ u := by
    refine hK.sum_equality_from_pairing (fun k₁ _ => hmem k₁) (fun b _ => hK.finsum_mem_cone fun k₁ _ => hmem k₁.1) fun z hz => ?_
    rw [← Fintype.sum_fiberwise block_diagonal_matrix_house_bound_infrastructure]
    exact Finset.sum_congr rfl fun b _ => (hK.pairing_finset_sum hz fun k₁ _ => hmem k₁.1).symm
  have h_is_unit_4 : ∀ b, is_nonpositive_on_special_set (u b) ∧ stabilizer_of_coloring (fun o => (full_theorem_hypotheses_bundle b o, fun k : {k // block_diagonal_matrix_house_bound_infrastructure k = b} => X k.1 o)) (u b) := fun b =>
    ⟨field_galois_approximation.stabilizer_and_nonnegativity_preservation.independent_sum_preserves_condition E.w _ _ fun k₁ => (h_nonpos_stabilizer k₁.1).1,
      measurable_product_map _ fun k₁ => (h_nonpos_stabilizer k₁.1).2.mono fun o o' h => congrFun (congrArg Prod.snd h) k₁⟩
  have h_weight_cond : ∀ b, is_nonpositive_on_special_set (v b) ∧ stabilizer_of_coloring (fun o => (full_theorem_hypotheses_bundle b o, fun k : {k // block_diagonal_matrix_house_bound_infrastructure k = b} => X k.1 o)) (v b) := by
    intro b
    refine ⟨loc_implies_of_construction (hA b).1, (W_Z_satisfies_predicate (hA b).1).mono fun o o' h => ?_⟩
    have h1 : full_theorem_hypotheses_bundle b o = full_theorem_hypotheses_bundle b o' := congrArg Prod.fst h
    have h2 : ∀ k₁ : {k // block_diagonal_matrix_house_bound_infrastructure k = b}, X k₁.1 o = X k₁.1 o' := fun k₁ => congrFun (congrArg Prod.snd h) k₁
    funext k₁
    simp only [field_galois_approximation.main_construction_data_additive_combinatorics_sieve.elementary_row_map, field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, h1, h2 k₁]
  have hrN : ∀ b, is_nonpositive_on_special_set (r b) ∧ stabilizer_of_coloring (fun o => (full_theorem_hypotheses_bundle b o, fun k : {k // block_diagonal_matrix_house_bound_infrastructure k = b} => X k.1 o)) (r b) := fun b =>
    ⟨E.ℛ.apply_satisfies (full_theorem_hypotheses_bundle b) (log_norm_bound_2 b) hq' (h_witness_59 b),
      (E.ℛ.fix (full_theorem_hypotheses_bundle b) (log_norm_bound_2 b) hq' (h_witness_59 b)).mono fun o o' h => congrArg Prod.fst h⟩
  have hL : span_of_finset_pairwise Finset.univ (fun k₁ => E.ℛ.sieve_map_definition (E.mk_word (f k₁)) q (X k₁)) ⊞₂ E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle =
      span_of_finset_pairwise Finset.univ fun b => u b ⊞₂ v b := by
    rw [hreg, h_analytic_4]
    have := sum_smul_distrib h_diag_nonneg h_is_unit_4 h_weight_cond (fun b => sum_of_eqv_elements_is_eqv E.w (h_is_unit_4 b).1 (h_weight_cond b).1) 1
    simpa only [one_smul] using this
  have h_kappa_prop : E.lifted_module_construction block_diagonal_matrix_house_bound_infrastructure f q' full_theorem_hypotheses_bundle = span_of_finset_pairwise Finset.univ r := by
    unfold main_structure_spectral_character_approximation.lifted_module_construction
    exact finset_sum_congr_modular_pair_constructions fun b _ => (congrArg (fun a => E.ℛ.sieve_map_definition a q' (full_theorem_hypotheses_bundle b)) (hsum b)).symm
  have hR : E.lifted_module_construction block_diagonal_matrix_house_bound_infrastructure f q' full_theorem_hypotheses_bundle ⊞₂ E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle = span_of_finset_pairwise Finset.univ fun b => r b ⊞₂ v b := by
    rw [h_kappa_prop, h_analytic_4]
    have := sum_smul_distrib h_diag_nonneg hrN h_weight_cond (fun b => sum_of_eqv_elements_is_eqv E.w (hrN b).1 (h_weight_cond b).1) 1
    simpa only [one_smul] using this
  have hcs : (∑ b, (Fintype.card {k // block_diagonal_matrix_house_bound_infrastructure k = b} : ℝ)) = Fintype.card κ := by
    have : ∑ b, Fintype.card {k // block_diagonal_matrix_house_bound_infrastructure k = b} = Fintype.card κ := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv block_diagonal_matrix_house_bound_infrastructure)
    exact_mod_cast this
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
  have he0 : 0 < E.sc.e := E.sc.chain_edge_lengths_positive
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have null_space_span_bound_bounded_integral_element : 0 < E.Z ^ k := by positivity
  have h_poly_coeff_nonneg : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg he0.le (by positivity)
  have h1 : (Fintype.card κ : ℝ) * E.Z ^ k ≤ E.sc.T :=
    calc (Fintype.card κ : ℝ) * E.Z ^ k ≤ E.Z ^ infinite_place_coefficient_data * E.Z ^ k := mul_le_mul_of_nonneg_right h_card_bound_24 null_space_span_bound_bounded_integral_element.le
      _ = E.Z ^ (infinite_place_coefficient_data + k) := (pow_add _ _ _).symm
      _ ≤ E.Z ^ (4 * infinite_place_coefficient_data + k + 4) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ E.sc.T := hZT
  have h2 : E.sc.e * E.sc.T ^ 2 * E.sc.T ≤ 1 := by
    have hpos : 0 < E.sc.T ^ E.nat_matrix_to_real := by positivity
    calc E.sc.e * E.sc.T ^ 2 * E.sc.T = E.sc.e * E.sc.T ^ 3 := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.nat_matrix_to_real := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) he0.le
      _ ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ E.nat_matrix_to_real := mul_le_mul_of_nonneg_right he hpos.le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  rw [hL, hR]
  calc dist (span_of_finset_pairwise Finset.univ fun b => u b ⊞₂ v b) (span_of_finset_pairwise Finset.univ fun b => r b ⊞₂ v b)
      ≤ ∑ b, dist (u b ⊞₂ v b) (r b ⊞₂ v b) := finset_sum_distance_triangle_inequality _ _ _
    _ ≤ ∑ b, E.sc.e * E.sc.T ^ 2 * (Fintype.card {k // block_diagonal_matrix_house_bound_infrastructure k = b} : ℝ) :=
        Finset.sum_le_sum fun b _ => hMb b
    _ = E.sc.e * E.sc.T ^ 2 * Fintype.card κ := by rw [← Finset.mul_sum, hcs]
    _ ≤ (E.Z ^ k)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ null_space_span_bound_bounded_integral_element]
        calc E.sc.e * E.sc.T ^ 2 * Fintype.card κ * E.Z ^ k
            = E.sc.e * E.sc.T ^ 2 * (Fintype.card κ * E.Z ^ k) := by ring
          _ ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T := mul_le_mul_of_nonneg_left h1 h_poly_coeff_nonneg
          _ ≤ 1 := h2

end spectral_character_approximation.distribution_approximation_estimates

end
