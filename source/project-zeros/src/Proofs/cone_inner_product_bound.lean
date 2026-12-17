module
public import Proofs.cone_pairwise_bounds
public import Proofs.cone_independent_decomposition
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.finset_sum_pair_ops
public import Proofs.uniform_random_var_equiv
public import Proofs.kernel_equivariance_local

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : product_finite_type → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : product_finite_type → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem cone_closed_under_binary_op {Γ : Type} {Z : product_finite_type → Γ} {x y : W.M.F} (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z y) : stabilizer_of_coloring Z (x ⊞₂ y) := by
  intro g hg
  rw [smul_add_distributive, hx g hg, hy g hg]

theorem cone_fold_sum_decomposition {Γ : Type} [Fintype Γ] {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {ι : Type} (u : ι → W.M.F) (l : List ι)
    (hl : ∀ i ∈ l, stabilizer_of_coloring Z (u i)) :
    stabilizer_of_coloring Z ((l.map u).foldr (· ⊞₂ ·) 0) ∧
      inner_product_form (kernel_quotient_path_construction W Z) ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => inner_product_form (kernel_quotient_path_construction W Z) (u i)).sum := by
  induction l with
  | nil => exact ⟨fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g, by simp⟩
  | cons i l ih =>
    have hi := hl i (List.mem_cons_self ..)
    obtain ⟨h₁, h₂⟩ := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    refine ⟨cone_closed_under_binary_op hi h₁, ?_⟩
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [measure_additive_on_valuation one_point_weighted_sum_probabilistic_independence_bounds hi h₁, h₂]

theorem cone_lower_bound_cone_evaluation_decomposition_3 (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) (hF : uniform_random_variable F) (B : partition_block) :
    -(∑ α, top_val p n (A α)) ≤ inner_product_form (cone_module_from_family S n A F) (B.tag_negate W) := by
  classical
  have h_coeff_ne_zero : ∀ α, uniform_random_variable fun ω => F ω α := fun α => ((indep_pi_iff (E := fun α ω => F ω α)).1 hF).1 α
  obtain ⟨K, hK⟩ := hF.1.loc_action B.g⁻¹
  have hd : Disjoint B.I (K \ B.I) := Finset.disjoint_sdiff
  have hsplit := modular_pair_constructions.disjoint_union_pairing B.g hd
  have hneg : B.tag_negate W = (⟨B.g, K \ B.I⟩ : partition_block).top W ⊞₂ (⟨B.g, B.I ∪ (K \ B.I)⟩ : partition_block).tag_negate W :=
    (hsplit.two_element_finset (W := W)).2.2
  have step₁ : inner_product_form (cone_module_from_family S n A F) ((⟨B.g, K \ B.I⟩ : partition_block).top W) +
      inner_product_form (cone_module_from_family S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : partition_block).tag_negate W) ≤ inner_product_form (cone_module_from_family S n A F) (B.tag_negate W) := by
    rw [hneg]
    exact additive_pairing _ _ _
  have hloc : Loc (loc_action B.g (coordinate_projection_probabilistic_independence_bounds (K \ B.I))) := (reindex_is_local _).loc_action B.g
  have det_function_exists : exists_coloring_stabilizer_probabilistic_independence_bounds_3 ((⟨B.g, K \ B.I⟩ : partition_block).top W) := by
    rw [partition_block.top_eq_g_smul, W_equivariance B.g (reindex_is_local _)]
    exact (W_Z_satisfies_predicate hloc).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hloc
  have step₂ : 0 ≤ inner_product_form (cone_module_from_family S n A F) ((⟨B.g, K \ B.I⟩ : partition_block).top W) := by
    rw [inner_symm_normed_cone_structure]
    refine le_trans ?_ (pairing_finset_sum _ Finset.univ _)
    refine Finset.sum_nonneg fun α _ => ?_
    rw [inner_symm_normed_cone_structure]
    exact S_P_pos S (hA α) (h_coeff_ne_zero α) det_function_exists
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
  have h_main_implication_2 : (⟨B.g, B.I ∪ (K \ B.I)⟩ : partition_block).is_pull_family (cone_module_from_family S n A F) :=
    ((transform_output_property S hA hF).mono h_measurable_pair_4).on hIs.ge
  have norm_sum_le_inner : inner_product_form (cone_module_from_family S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : partition_block).top W) +
      inner_product_form (cone_module_from_family S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : partition_block).tag_negate W) = 0 :=
    ((partition_block.top_relation (W := W) _).step_partition_characterization _).1 (partition_block.predicate_implies_measure_equality h_main_implication_2)
  have h_combined_conditions : uniform_random_variable (loc_action B.g (coordinate_projection_probabilistic_independence_bounds (B.I ∪ (K \ B.I)))) := (indep_finset_family _).loc_action B.g
  have hypothesis_name_2 : ∀ α, measurable_wrt (fun ω => F ω α) (loc_action B.g (coordinate_projection_probabilistic_independence_bounds (B.I ∪ (K \ B.I)))) :=
    fun α ω ω' h => congrFun (h_measurable_pair_4 ω ω' h) α
  have top_val_eq : ∀ α, inner_product_form (kernel_quotient_path_construction W (loc_action B.g (coordinate_projection_probabilistic_independence_bounds (B.I ∪ (K \ B.I))))) (mollifier_function_construction S n (A α) fun ω => F ω α) =
      top_val p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := cone_independent_decomposition h_combined_conditions (h_coeff_ne_zero α) (hypothesis_name_2 α)
    rw [W_eq_of_mutual_equiv h₂ h₁]
    exact cone_inner_product_with_W_indep S (hA α) (h_coeff_ne_zero α) hind
  have inner_prod_bound_6 : inner_product_form (cone_module_from_family S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : partition_block).top W) = ∑ α, top_val p n (A α) := by
    rw [hIs.top, inner_symm_normed_cone_structure]
    have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, stabilizer_of_coloring (loc_action B.g (coordinate_projection_probabilistic_independence_bounds (B.I ∪ (K \ B.I))))
        (mollifier_function_construction S n (A α) fun ω => F ω α) :=
      fun α _ => ((cone_construction_is_cone S (hA α)).eqv.span_implies (h_coeff_ne_zero α)).mono (hypothesis_name_2 α)
    have h := (cone_fold_sum_decomposition h_combined_conditions (fun α => mollifier_function_construction S n (A α) fun ω => F ω α) _ hfix).2
    show inner_product_form _ (span_of_finset_pairwise Finset.univ fun α => mollifier_function_construction S n (A α) fun ω => F ω α) = _
    rw [span_of_finset_pairwise, h, Finset.sum_map_toList]
    exact Finset.sum_congr rfl fun α _ => top_val_eq α
  linarith

end additive_combinatorics_sieve.Cone
