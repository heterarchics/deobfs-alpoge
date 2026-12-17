module

public import Proofs.block_matrix_extension
public import Proofs.cone_norm_sparse_bound
public import Proofs.good_matrix_transvection
public import Proofs.cone_independent_decomposition
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.finset_sum_pair_ops
public import Proofs.uniform_random_var_equiv
public import Proofs.kernel_equivariance_local
public import Proofs.probabilistic_independence_bounds_5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_pairing_lower_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : encoding_function_type W (m + 1)} {Z : Fin (r + 1) → product_finite_type → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem evaluation_cone_pairing_lower_bounds (hξ : full_level_property S U lam m ξ) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) (x : witt_vector_over_Zp p) (a) :
    stabilizer_of_coloring (fun ω α => Z α ω) (ξ Z (binomial_lower_triangular_matrix r x) a) := by
  intro g hg
  rw [hξ.2.r_equivariance_under_sl2z Z (binomial_lower_triangular_matrix r x) _ g one_point_weighted_sum_probabilistic_independence_bounds
    (spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties.diagonal_matrix_scalar_property.unit_det_implies (by rw [elementary_matrix_det_eq_one]; exact isUnit_one))]
  have e : (fun α => loc_action g (Z α)) = Z := by
    funext α ω
    exact congrArg (fun F => F ω α) hg
  rw [e]

theorem lower_bound_single_index (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hc : antitone_finitely_supported (m + 1) c) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) (x : witt_vector_over_Zp p) (B : partition_block) {i : Fin (r + 1)}
    (height_bound_bilinear : ∀ l, l ≠ i → c l = 0) :
    -cone_self_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence c U) ≤ inner_product_form (ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c)) (B.tag_negate W) := by
  classical
  set F : product_finite_type → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => Z α ω with h_theta_zero_linear
  set f := ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c) with hf_def
  have hfix : stabilizer_of_coloring F f := evaluation_cone_pairing_lower_bounds S hξ one_point_weighted_sum_probabilistic_independence_bounds x _
  obtain ⟨K, hK⟩ := one_point_weighted_sum_probabilistic_independence_bounds.1.loc_action B.g⁻¹
  have hd : Disjoint B.I (K \ B.I) := Finset.disjoint_sdiff
  have hsplit := modular_pair_constructions.disjoint_union_pairing B.g hd
  have hneg : B.tag_negate W = (⟨B.g, K \ B.I⟩ : partition_block).top W ⊞₂ (⟨B.g, B.I ∪ (K \ B.I)⟩ : partition_block).tag_negate W :=
    (hsplit.two_element_finset (W := W)).2.2
  have step₁ : inner_product_form f ((⟨B.g, K \ B.I⟩ : partition_block).top W) +
      inner_product_form f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : partition_block).tag_negate W) ≤ inner_product_form f (B.tag_negate W) := by
    rw [hneg]
    exact additive_pairing _ _ _
  have hloc : Loc (loc_action B.g (coordinate_projection_probabilistic_independence_bounds (K \ B.I))) := (reindex_is_local _).loc_action B.g
  have det_function_exists : exists_coloring_stabilizer_probabilistic_independence_bounds_3 ((⟨B.g, K \ B.I⟩ : partition_block).top W) := by
    rw [partition_block.top_eq_g_smul, W_equivariance B.g (reindex_is_local _)]
    exact (W_Z_satisfies_predicate hloc).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hloc
  have step₂ : 0 ≤ inner_product_form f ((⟨B.g, K \ B.I⟩ : partition_block).top W) := by
    have h := block_matrix_extension_invariance.modular_bound_and_le S hU hUI ok hξ hc x
    exact nonneg_pairing_probabilistic_independence_bounds_3 h.1 h.2 one_point_weighted_sum_probabilistic_independence_bounds det_function_exists
  have hIs : (⟨B.g, B.I ∪ (K \ B.I)⟩ : partition_block).Is (loc_action B.g (coordinate_projection_probabilistic_independence_bounds (B.I ∪ (K \ B.I)))) := by
    have h₀ : (partition_block.identity_basis (B.I ∪ (K \ B.I))).Is (coordinate_projection_probabilistic_independence_bounds (B.I ∪ (K \ B.I))) :=
      independent_family_measure.is_iff_ker_eq_independent_family_measure_3.2 (ker_indicator_eq_partition _)
    simpa [partition_block.move, partition_block.identity_basis] using independent_family_measure.is_preserved_under_move h₀ B.g
  have hKL : K ⊆ B.I ∪ (K \ B.I) := fun k hk => by
    by_cases h : k ∈ B.I
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hk, h⟩)
  have key : ∀ ν ν' : product_finite_type, coordinate_projection_probabilistic_independence_bounds (B.I ∪ (K \ B.I)) ν = coordinate_projection_probabilistic_independence_bounds (B.I ∪ (K \ B.I)) ν' →
      loc_action B.g⁻¹ F ν = loc_action B.g⁻¹ F ν' := by
    intro ν ν' hν
    have h_bounds_eq : coordinate_projection_probabilistic_independence_bounds K ν = coordinate_projection_probabilistic_independence_bounds K ν' := funext fun k => congrFun hν ⟨k.1, hKL k.2⟩
    rw [← depends_on_preserved_under hK ν, ← depends_on_preserved_under hK ν', h_bounds_eq]
  have h_measurable_pair_4 : measurable_wrt F (loc_action B.g (coordinate_projection_probabilistic_independence_bounds (B.I ∪ (K \ B.I)))) := by
    intro ω ω' hω
    calc F ω = loc_action B.g (loc_action B.g⁻¹ F) ω := by rw [rename_involutive]
      _ = loc_action B.g⁻¹ F (B.g.1.symm ω) := rfl
      _ = loc_action B.g⁻¹ F (B.g.1.symm ω') := key _    _ hω
      _ = loc_action B.g (loc_action B.g⁻¹ F) ω' := rfl
      _ = F ω' := by rw [rename_involutive]
  have h_main_implication_2 : (⟨B.g, B.I ∪ (K \ B.I)⟩ : partition_block).is_pull_family f := (hfix.mono h_measurable_pair_4).on hIs.ge
  have norm_sum_le_inner : inner_product_form f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : partition_block).top W) +
      inner_product_form f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : partition_block).tag_negate W) = 0 :=
    ((partition_block.top_relation (W := W) _).step_partition_characterization _).1 (partition_block.predicate_implies_measure_equality h_main_implication_2)
  have h_combined_conditions : uniform_random_variable (loc_action B.g (coordinate_projection_probabilistic_independence_bounds (B.I ∪ (K \ B.I)))) := (indep_finset_family _).loc_action B.g
  have inner_prod_bound_6 : inner_product_form f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : partition_block).top W) ≤ cone_self_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence c U) := by
    rw [hIs.top, inner_symm_normed_cone_structure]
    obtain ⟨k, Y, hind, h₁, h₂⟩ := additive_combinatorics_sieve.Cone.cone_independent_decomposition h_combined_conditions one_point_weighted_sum_probabilistic_independence_bounds h_measurable_pair_4
    rw [W_eq_of_mutual_equiv h₂ h₁]
    exact cone_norm_bounds.cone_norm_bound_with_sparse_coefficients S hU hUI ok hξ hc one_point_weighted_sum_probabilistic_independence_bounds x hind height_bound_bilinear
  linarith

def indicator_coefficient (s : Finset (Fin (r + 1))) (c : Fin (r + 1) → ℕ → ℝ≥0) : Fin (r + 1) → ℕ → ℝ≥0 :=
  fun l k => if l ∈ s then c l k else 0

omit [NeZero p] [W.IsDense] in
theorem indicator_preserves {n : ℕ} (hc : antitone_finitely_supported n c) (s : Finset (Fin (r + 1))) : antitone_finitely_supported n (indicator_coefficient s c) := by
  refine ⟨fun l a b hab => ?_, fun l j hj => ?_⟩
  · by_cases h : l ∈ s
    · simpa [indicator_coefficient, h] using hc.1 l hab
    · simp [indicator_coefficient, h]
  · by_cases h : l ∈ s <;> simp [indicator_coefficient, h, hc.2 l j hj]

omit [NeZero p] [W.IsDense] in
theorem additivity_cone_pairing_lower_bounds_2 {n : ℕ} {j : Fin (r + 1)} {s : Finset (Fin (r + 1))} (hj : j ∉ s) :
    core_morphism_map n (indicator_coefficient (insert j s) c) = core_morphism_map n (indicator_coefficient {j} c) + core_morphism_map n (indicator_coefficient s c) := by
  funext q
  simp only [core_morphism_map, indicator_coefficient, Pi.add_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : q.1 = j
  · subst h1
    simp [hj]
  · by_cases h2 : q.1 ∈ s <;> simp [h1, h2]

omit [NeZero p] [W.IsDense] in
theorem cone_zero_is_zero {n : ℕ} : additive_combinatorics_sieve.Cone.top_val p n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  unfold additive_combinatorics_sieve.Cone.top_val
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((0 : ℕ → ℝ → ℝ≥0) k) = 0 := by
    funext μ
    simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps]
  rw [h]
  simp [integral_single]

omit [NeZero p] [W.IsDense] in
theorem additivity_cone_pairing_lower_bounds_3 {n : ℕ} {j : Fin (r + 1)} {s : Finset (Fin (r + 1))} (hj : j ∉ s) :
    cone_self_pairing_sum p n (scalar_multiple_of_set_sequence (indicator_coefficient (insert j s) c) U) = cone_self_pairing_sum p n (scalar_multiple_of_set_sequence (indicator_coefficient {j} c) U) + cone_self_pairing_sum p n (scalar_multiple_of_set_sequence (indicator_coefficient s c) U) := by
  unfold cone_self_pairing_sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : l = j
  · subst h1
    have z₁ : scalar_multiple_of_set_sequence (indicator_coefficient s c) U l = 0 := by
      funext k μ
      simp [scalar_multiple_of_set_sequence, indicator_coefficient, hj]
    have z₂ : scalar_multiple_of_set_sequence (indicator_coefficient (insert l s) c) U l = scalar_multiple_of_set_sequence (indicator_coefficient {l} c) U l := by
      funext k μ
      simp [scalar_multiple_of_set_sequence, indicator_coefficient]
    rw [z₁, z₂, cone_zero_is_zero, add_zero]
  · have z₁ : scalar_multiple_of_set_sequence (indicator_coefficient {j} c) U l = 0 := by
      funext k μ
      simp [scalar_multiple_of_set_sequence, indicator_coefficient, h1]
    have z₂ : scalar_multiple_of_set_sequence (indicator_coefficient (insert j s) c) U l = scalar_multiple_of_set_sequence (indicator_coefficient s c) U l := by
      funext k μ
      simp [scalar_multiple_of_set_sequence, indicator_coefficient, h1]
    rw [z₁, z₂, cone_zero_is_zero, zero_add]

theorem general_lower_bound (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hc : antitone_finitely_supported (m + 1) c) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) (x : witt_vector_over_Zp p) (B : partition_block) :
    -cone_self_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence c U) ≤ inner_product_form (ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c)) (B.tag_negate W) := by
  have hframe : matrix_linear_independent (binomial_lower_triangular_matrix r x) :=
    spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties.diagonal_matrix_scalar_property.unit_det_implies (by rw [elementary_matrix_det_eq_one]; exact isUnit_one)
  have key : ∀ s : Finset (Fin (r + 1)), -cone_self_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence (indicator_coefficient s c) U) ≤
      inner_product_form (ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) (indicator_coefficient s c))) (B.tag_negate W) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact lower_bound_single_index S hU hUI ok hξ (indicator_preserves hc ∅) one_point_weighted_sum_probabilistic_independence_bounds x B (i := 0) fun l _ => by
        funext k
        simp [indicator_coefficient]
    | insert j s hj ih =>
      have h1 := lower_bound_single_index S hU hUI ok hξ (indicator_preserves hc {j}) one_point_weighted_sum_probabilistic_independence_bounds x B (i := j) fun l hl => by
        funext k
        simp [indicator_coefficient, hl]
      have h2 := additive_pairing (B.tag_negate W) (ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) (indicator_coefficient {j} c)))
        (ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) (indicator_coefficient s c)))
      rw [inner_symm_normed_cone_structure (B.tag_negate W), inner_symm_normed_cone_structure (B.tag_negate W), inner_symm_normed_cone_structure (B.tag_negate W)] at h2
      have bound_add_diophantine_approximation_bounds_7 : ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) (indicator_coefficient {j} c) + core_morphism_map (m + 1) (indicator_coefficient s c)) =
          ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) (indicator_coefficient {j} c)) ⊞₂ ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) (indicator_coefficient s c)) :=
        hξ.2.add Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) (indicator_coefficient {j} c)) (core_morphism_map (m + 1) (indicator_coefficient s c)) one_point_weighted_sum_probabilistic_independence_bounds hframe
      rw [additivity_cone_pairing_lower_bounds_2 hj, additivity_cone_pairing_lower_bounds_3 hj, bound_add_diophantine_approximation_bounds_7]
      linarith
  have e : indicator_coefficient Finset.univ c = c := by
    funext l k
    simp [indicator_coefficient]
  simpa [e] using key Finset.univ

end spectral_character_approximation.cone_evaluation_bounds.cone_pairing_lower_bounds
