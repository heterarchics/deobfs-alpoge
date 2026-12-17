module

public import Proofs.finset_sum_pair_ops

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ Θ : Type}

theorem bijective_map_preserves_independent [Fintype Γ] [Fintype Δ] {E : saturation_set → Γ} (h : proper_analytic_action_data E) {f : Γ → Δ}
    (hf : Function.Bijective f) :
    proper_analytic_action_data (f ∘ E) :=
  h.comp (equiv_is_measurable (Equiv.ofBijective f hf))
theorem measurable_function_is_renaming (Z : saturation_set → Γ) (f : Γ → Δ) : measurable_wrt (f ∘ Z) Z :=
  independent_family_measure.measurable_function_is_renaming Z f
theorem array_satisfies_property_with_shift (Z : saturation_set → Γ) (Z' : saturation_set → Δ) : measurable_wrt Z (pair_height_add Z Z') :=
  independent_family_measure.array_satisfies_property_with_shift Z Z'
theorem Z_satisfies_property_with_shift (Z : saturation_set → Γ) (Z' : saturation_set → Δ) : measurable_wrt Z' (pair_height_add Z Z') :=
  independent_family_measure.Z_satisfies_property_with_shift Z Z'
theorem is_property_preserved_under_injection {B : partition_block} {Z : saturation_set → Γ} (h : B.Is Z) {f : Γ → Δ} (hf : Function.Injective f) :
    B.Is (f ∘ Z) := by
  rw [partition_block.Is, ← h]
  exact Setoid.ext fun _ _ => hf.eq_iff
theorem is_implies_indep_of_equiv {B : partition_block} {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : B.Is Z) (h' : measurable_wrt Z' Z) :
    B.kernel_refines_block_move Z' := by
  rw [partition_block.kernel_refines_block_move, ← h]
  exact ker_le_of_equiv h'
theorem is_implies_measurable {B : partition_block} {Z : saturation_set → Γ} (h : B.Is Z) {y : W.M.F} (hy : stabilizer_of_coloring Z y) : B.is_pull_family y :=
  hy.on h.ge
structure field_data [Fintype Γ] (I : Finset pair_index_type_entropy_decomposition_determinant) (e : saturation_set → Γ) : Prop where
  equiv_extension_preserves_injectivity : proper_analytic_action_data e
  is : (partition_block.image_finset_under_embedding_dense_module_evaluation I).Is e

namespace field_data
variable [Fintype Γ] [Fintype Δ] {I J : Finset pair_index_type_entropy_decomposition_determinant} {e : saturation_set → Γ} {w : saturation_set → Δ}
theorem exp_lower_bound_H (h : field_data I e) : DependsOn e (I : Set pair_index_type_entropy_decomposition_determinant) :=
  independent_family_measure.is_implies_depends_on_independent_family_measure_3 h.is
theorem indep_2 (h : field_data I e) (h' : field_data J w) (hd : Disjoint I J) : Indep e w :=
  indep_of_disjoint_index_sets h.exp_lower_bound_H h'.exp_lower_bound_H hd
theorem pair_height_add (h : field_data I e) (h' : field_data J w) (hd : Disjoint I J) : field_data (I ∪ J) (pair_height_add e w) :=
  ⟨indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h.equiv_extension_preserves_injectivity, h'.equiv_extension_preserves_injectivity, h.indep_2 h' hd⟩, by
    rw [independent_family_measure.is_iff_ker_eq_independent_family_measure_3, ker_pair_eq_inf, independent_family_measure.is_iff_ker_eq_independent_family_measure_3.1 h.is,
      independent_family_measure.is_iff_ker_eq_independent_family_measure_3.1 h'.is, union_eq_inf]⟩
theorem bijective_linear_mul (h : field_data I e) {f : Γ → Δ} (hf : Function.Bijective f) : field_data I (f ∘ e) :=
  ⟨bijective_map_preserves_independent h.equiv_extension_preserves_injectivity hf, is_property_preserved_under_injection h.is hf.injective⟩
theorem indep_implies_determined (h : field_data I e) {y : W.M.F} (hy : stabilizer_of_coloring e y) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y :=
  hy.indep_implies_determined h.exp_lower_bound_H
theorem I_decomposition (h' : field_data J w) (hd : Disjoint I J) : indexed_module_construction W I = gamma_condition W w ⊞₂ indexed_module_construction W (I ∪ J) := by
  rw [entropy_decomposition_determinant.probabilistic_independence_bounds.I_decomposition hd]
  show W.F _ ⊞₂ _ = W.F _ ⊞₂ _
  rw [independent_family_measure.is_iff_ker_eq_independent_family_measure_3.1 h'.is]
  rfl
end field_data

private theorem renaming_preserves_is {S : Finset pair_index_type_entropy_decomposition_determinant} {z : saturation_set → Γ} (hz : (partition_block.image_finset_under_embedding_dense_module_evaluation S).Is z) {g : equiv_relabeling_as_monodromy_matrix}
    (hg : loc_action g z = z) : (partition_block.mk g S).Is z := by
  show Setoid.ker z = tree_node_tree_pullback_submodule.move g.1 (submodule_family_from_aux S)
  rw [← independent_family_measure.is_iff_ker_eq_independent_family_measure_3.1 hz, ← ker_action_eq_move, hg]

private theorem renaming_split_sigma_algebra [Fintype Δ] {S₁ S₂ S : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint S₁ S₂)
    (hS : S₁ ∪ S₂ = S) {g : equiv_relabeling_as_monodromy_matrix} (hg : Renaming g.1 S) {z : saturation_set → Δ} (hz : field_data S₂ z) :
    (partition_block.mk g S₁).neg_2 W = gamma_condition W (loc_action g z) ⊞₂ indexed_module_construction W S := by
  have hn : g • indexed_module_construction W S = indexed_module_construction W S :=
    (partition_block.congr_block_move_decomposition_3 (B := ⟨g, S⟩) (B' := partition_block.image_finset_under_embedding_dense_module_evaluation S) hg.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2.2).trans (one_smul _ _)
  show g • indexed_module_construction W S₁ = _
  rw [hz.I_decomposition hd, hS, smul_add_distributive, W_equivariance g hz.equiv_extension_preserves_injectivity.1, hn]

private theorem p_adic_lift_bound [Fintype Δ] {S : Finset pair_index_type_entropy_decomposition_determinant} {Z : saturation_set → Δ} (h : field_data S Z) (F : Δ ≃ Δ) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, Renaming g.1 S ∧ loc_action g Z = F ∘ Z :=
  probabilistic_independence_bounds.conj h.exp_lower_bound_H (independent_family_measure.depends_on_rename h.exp_lower_bound_H (independent_family_measure.measurable_function_is_renaming Z F))
    (independent_family_measure.independent_implies h.equiv_extension_preserves_injectivity (h.equiv_extension_preserves_injectivity.comp (equiv_is_measurable F)))

variable [W.IsDense]

theorem indep_pairing_sigma_algebra_eq {B : partition_block} {z : saturation_set → Γ} {z' : saturation_set → Δ} (h : Indep z z') (hz : B.kernel_refines_block_move z)
    (hz' : B.kernel_refines_block_move z') :
    gamma_condition W z ⊞₂ (gamma_condition W z' ⊞₂ B.neg_2 W) = gamma_condition W (pair_height_add z z') ⊞₂ B.neg_2 W := by
  rw [(indep_pair_map_add_and_orthogonal h).1, normed_smul_metric_space.valid_params_probabilistic_independence_bounds.shift_associativity (add_top_eq_zero B) (top_apply_eq ((W_Z_satisfies_predicate h.1).on hz)).symm
    (top_apply_eq ((W_Z_satisfies_predicate h.2.1).on hz')).symm]
theorem measurable_scalar_distrib {B : partition_block} {x y : W.M.F} (hx : B.is_pull_family x) (hy : B.is_pull_family y) (θ : ℝ≥0) :
    x ⊞₂ θ • (y ⊞₂ B.neg_2 W) = (x ⊞₂ θ • y) ⊞₂ θ • B.neg_2 W := by
  rw [box_equivariant]
  exact (normed_smul_metric_space.valid_params_probabilistic_independence_bounds.shift_associativity (normed_smul_metric_space.antipodal_smul (add_top_eq_zero B) θ) ((top_apply_eq hx).symm.relation_smul_left θ)
    (((top_apply_eq hy).symm.smul θ).relation_smul_left θ)).symm
variable [Fintype Γ] [AddCommGroup Γ]
structure martingale_pair_structure (θ : ℝ≥0) (M P : (saturation_set → Γ) → W.M.F) : Prop where
  valuation_of_prime_power_times_element : eqv_and_measurable_structure M
  prime_count_in_interval : eqv_and_measurable_structure P
  sum : ∀ e, proper_analytic_action_data e → P e ⊞₂ M e = θ • gamma_condition W e
  le : Le M fun e => θ • gamma_condition W e
  neg : ∀ e, proper_analytic_action_data e → M (fun ω => -e ω) = M e

def combined_shift_definition (W : admissible_structure_entropy_decomposition_determinant K) (I : Finset pair_index_type_entropy_decomposition_determinant) (e w : saturation_set → Γ) : W.M.F :=
  gamma_condition W (fun ω => e ω + w ω) ⊞₂ indexed_module_construction W I

variable {θ : ℝ≥0} {M P : (saturation_set → Γ) → W.M.F} {I J J' : Finset pair_index_type_entropy_decomposition_determinant} {e w w' : saturation_set → Γ}

omit [W.IsDense] in
private theorem sum_indep_union (he : field_data I e) (hw : field_data J w) (hd : Disjoint I J) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ J) (gamma_condition W fun ω => e ω + w ω) :=
  have f := independent_family_measure.measurable_function_is_renaming (pair_height_add e w) fun p : Γ × Γ => p.1 + p.2
  (he.pair_height_add hw hd).indep_implies_determined ((W_Z_satisfies_predicate ((he.pair_height_add hw hd).equiv_extension_preserves_injectivity.1.pair_relation_base f)).mono f)

private theorem triple_rename_sigma_algebra (he : field_data I e) (hw : field_data J w) (hw' : field_data J' w') (hd : Disjoint I J)
    (hd' : Disjoint I J') (left_kernel_of_one_minus_eps : Disjoint J J') {g : equiv_relabeling_as_monodromy_matrix} (hg : Renaming g.1 (J ∪ J' ∪ I))
    (ge : loc_action g e = fun ω => e ω + w ω + w' ω) (h_prod_over_list : loc_action g w' = w') :
    (partition_block.mk g J).neg_2 W = combined_shift_definition W (I ∪ J) e w := by
  have h₂ : Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', left_kernel_of_one_minus_eps⟩
  rw [renaming_split_sigma_algebra (Finset.disjoint_union_right.2 ⟨hd.symm, left_kernel_of_one_minus_eps⟩) (by ext; simp; tauto) hg
    (he.pair_height_add hw' hd')]
  show gamma_condition W (pair_height_add (loc_action g e) (loc_action g w')) ⊞₂ _ = _
  rw [ge, h_prod_over_list, combined_shift_definition, field_data.I_decomposition hw' h₂, show I ∪ J ∪ J' = J ∪ J' ∪ I by ext; simp; tauto,
    ← normed_smul_metric_space.valid_params_probabilistic_independence_bounds.shift_associativity (symmetry_of_condition (pairing_holds _))
      (relation_composition_modular_pair_constructions (pairing_holds _) ((sum_indep_union he hw hd).mono ?_).transitive_via).symm
      (relation_composition_modular_pair_constructions (pairing_holds _) ((hw'.indep_implies_determined (W_Z_satisfies_predicate hw'.equiv_extension_preserves_injectivity.1)).mono ?_).transitive_via).symm,
    ← (indep_pair_map_add_and_orthogonal (((he.pair_height_add hw hd).indep_2 hw' h₂).mono
      (independent_family_measure.measurable_function_is_renaming _ fun p : Γ × Γ => p.1 + p.2) (independent_family_measure.Z_independent_of_itself _))).1]
  · congr 1
    exact W_eq_of_mutual_equiv (independent_family_measure.measurable_function_is_renaming (pair_height_add _ w') fun p : Γ × Γ => (p.1 + p.2, p.2))
      fun x y h => by
        simp only [pair_height_add, Prod.mk.injEq] at h ⊢
        exact ⟨by simpa [h.2] using h.1, h.2⟩
  all_goals intro x hx; simp at hx ⊢; tauto

omit [W.IsDense] in
private theorem indep_exists_structure (he : field_data I e) (hw : field_data J w) (hd : Disjoint I J) :
    ∃ B : partition_block, B.Is e ∧ B.neg_2 W = combined_shift_definition W (I ∪ J) e w := by
  obtain ⟨g, hg, h⟩ := p_adic_lift_bound (he.pair_height_add hw hd) (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
  exact ⟨_, renaming_preserves_is he.is (congrArg (Prod.fst ∘ ·) h),
    (renaming_split_sigma_algebra hd rfl hg hw).trans
      (congrArg (gamma_condition W · ⊞₂ indexed_module_construction W (I ∪ J)) (congrArg (Prod.snd ∘ ·) h))⟩

omit [W.IsDense] in
theorem existence_of_basis_elements_for_disjoint_indices (he : field_data I e) (hw : field_data J w) (hd : Disjoint I J) :
    (∃ B : partition_block, B.Is e ∧ B.neg_2 W = combined_shift_definition W (I ∪ J) e w) ∧
      ∃ B : partition_block, B.Is w ∧ B.neg_2 W = combined_shift_definition W (I ∪ J) e w := by
  refine ⟨indep_exists_structure he hw hd, ?_⟩
  simpa only [combined_shift_definition, add_comm (w _), Finset.union_comm J I] using indep_exists_structure (W := W) hw he hd.symm
omit [W.IsDense] in
theorem constructed_vector_satisfies_property (he : field_data I e) (hw : field_data J w) (hd : Disjoint I J) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ J) (combined_shift_definition W (I ∪ J) e w) :=
  (indexed_fixed_set_nonempty_closed (I ∪ J)).1.box _ (sum_indep_union he hw hd) _ (lifted_element_satisfies_predicate (path_x.map_preserves_support_admissible_path_inner_product le_top))
theorem martingale_pair_structure.swap (h : martingale_pair_structure θ M P) (he : field_data I e) (hw : field_data J w) (hd : Disjoint I J) :
    M e ⊞₂ θ • combined_shift_definition W (I ∪ J) e w = M w ⊞₂ θ • combined_shift_definition W (I ∪ J) e w := by
  have k := h.le (fun ω => -e ω) (fun ω => e ω + w ω) ((he.pair_height_add hw hd).equiv_extension_preserves_injectivity.comp
    (equiv_is_measurable (Equiv.prodShear (Equiv.neg Γ) Equiv.addLeft)))
  simp only [neg_add_cancel_left, h.neg e he.equiv_extension_preserves_injectivity] at k
  unfold combined_shift_definition
  rw [← carrier_eq, measurable_scalar_distrib
    (membership_iff_modular_pair_constructions.2 ((he.indep_implies_determined (h.valuation_of_prime_power_times_element.eqv.span_implies he.equiv_extension_preserves_injectivity)).mono Finset.subset_union_left))
    (membership_iff_modular_pair_constructions.2 (sum_indep_union he hw hd)), measurable_scalar_distrib
    (membership_iff_modular_pair_constructions.2 ((hw.indep_implies_determined (h.valuation_of_prime_power_times_element.eqv.span_implies hw.equiv_extension_preserves_injectivity)).mono Finset.subset_union_right))
    (membership_iff_modular_pair_constructions.2 (sum_indep_union he hw hd)), ← k]
theorem martingale_pair_structure.weight_inverse_exists (h : martingale_pair_structure θ M P) (hw : proper_analytic_action_data w) {B : partition_block} (hB : B.Is w) :
    (M w ⊞₂ θ • B.neg_2 W) ⊞₂ P w = 0 ∧ is_nonpositive_on_special_set (M w ⊞₂ θ • B.neg_2 W) ∧ B.is_pull_family (M w ⊞₂ θ • B.neg_2 W) := by
  have base_result_concludes_main_package := normed_smul_metric_space.antipodal_smul (add_top_eq_zero (W := W) B) θ
  have galois_equiv_map_commute := (h.valuation_of_prime_power_times_element.eqv.span_implies hw).on hB.ge
  have h₀ : (M w ⊞₂ θ • B.neg_2 W) ⊞₂ P w = 0 := by
    rw [op_commutativity _ (P w), ← normed_smul_metric_space.valid_params_probabilistic_independence_bounds.shift_associativity base_result_concludes_main_package
      ((top_apply_eq ((h.prime_count_in_interval.eqv.span_implies hw).on hB.ge)).symm.relation_smul_left θ) ((top_apply_eq galois_equiv_map_commute).symm.relation_smul_left θ),
      h.sum w hw, ← hB.top (W := W), op_commutativity, base_result_concludes_main_package]
  refine ⟨h₀, fun p hp => ?_,
    (bounded_fixed_set_nonempty_closed B).1.box _ galois_equiv_map_commute _ ((bounded_fixed_set_nonempty_closed B).1.smul θ _ (partition_block.top_tree_pullback_submodule B).2)⟩
  simpa [h₀, hermitian_trace_form_symmetric p, (h.prime_count_in_interval.valid_implies_well_formed w hw).inner_normed_atom_zero ((h.prime_count_in_interval.eqv.span_implies hw).field_ext_property_implies hw.1) hp] using
    additive_pairing p (M w ⊞₂ θ • B.neg_2 W) (P w)
theorem martingale_pair_structure.multidim_character_sum (h : martingale_pair_structure θ M P) (he : field_data I e) (hw : field_data J w) (hw' : field_data J' w')
    (hd : Disjoint I J) (hd' : Disjoint I J') (left_kernel_of_one_minus_eps : Disjoint J J') :
    fin_sum_inclusion (M e ⊞₂ θ • combined_shift_definition W (I ∪ J') e w') (M e ⊞₂ θ • combined_shift_definition W (I ∪ J) e w) = 0 ∧
      fin_sum_inclusion (M e ⊞₂ θ • combined_shift_definition W (I ∪ J') e w') (P w) = 0 := by
  obtain ⟨g, hg, hc⟩ := p_adic_lift_bound ((hw.pair_height_add hw' left_kernel_of_one_minus_eps).pair_height_add he (Finset.disjoint_union_left.2
    ⟨hd.symm, hd'.symm⟩)) (Equiv.prodShear (Equiv.refl _) fun p : Γ × Γ =>
      (Equiv.addRight p.1).trans (Equiv.addRight p.2))
  have ge : loc_action g e = fun ω => e ω + w ω + w' ω := congrArg (Prod.snd ∘ ·) hc
  have eqv_scaling : loc_action g w = w := congrArg (Prod.fst ∘ Prod.fst ∘ ·) hc
  have h_prod_over_list : loc_action g w' = w' := congrArg (Prod.snd ∘ Prod.fst ∘ ·) hc
  rw [h.swap he hw hd, h.swap he hw' hd', ← triple_rename_sigma_algebra he hw hw' hd hd' left_kernel_of_one_minus_eps hg ge h_prod_over_list,
    ← triple_rename_sigma_algebra he hw' hw hd' hd left_kernel_of_one_minus_eps.symm (Finset.union_comm J J' ▸ hg)
      (ge.trans (funext fun ω => add_right_comm _ _ _)) eqv_scaling]
  have o := h.weight_inverse_exists hw.equiv_extension_preserves_injectivity (renaming_preserves_is hw.is eqv_scaling)
  have o' := h.weight_inverse_exists hw'.equiv_extension_preserves_injectivity (renaming_preserves_is hw'.is h_prod_over_list)
  have sp := (disjoint_union_pairing g left_kernel_of_one_minus_eps).symm
  exact ⟨inner_orthogonal_complement_zero o'.2.1 o'.2.2 (sp.split_component_satisfies_predicate o.2.2),
    inner_orthogonal_complement_zero o'.2.1 o'.2.2 (sp.split_component_satisfies_predicate ((h.prime_count_in_interval.eqv.span_implies hw.equiv_extension_preserves_injectivity).on (renaming_preserves_is hw.is eqv_scaling).ge))⟩
theorem martingale_pair_structure.conjugate_tau (h : martingale_pair_structure θ M P) (he : field_data I e) {J : ℕ → Finset pair_index_type_entropy_decomposition_determinant} {w : ℕ → saturation_set → Γ}
    (hw : ∀ i, field_data (J i) (w i)) (hd : ∀ i, Disjoint I (J i))
    (left_kernel_of_one_minus_eps : ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ : W.M.F} (hξ : stabilizer_of_coloring e ξ) (hip : θ * fin_sum_inclusion ξ (gamma_condition W e) ≤ fin_sum_inclusion ξ (M e)) (n : ℕ) :
    p_adic_norm_formula (conjugate_tau (fun i => (ξ ⊞₂ M e) ⊞₂ θ • combined_shift_definition W (I ∪ J i) e (w i)) n) ^ 2 ≤
                        p_adic_norm_formula ξ ^ 2 + p_adic_norm_formula (P e) ^ 2 / (n + 1) ∧
      dist (conjugate_tau (fun i => (ξ ⊞₂ M e) ⊞₂ θ • combined_shift_definition W (I ∪ J i) e (w i)) n) ξ ^ 2 ≤
        p_adic_norm_formula (P e) ^ 2 / (n + 1) := by
  have h_le_two_s_minus_t : ∀ i, (M e ⊞₂ θ • combined_shift_definition W (I ∪ J i) e (w i)) ⊞₂ P (w i) = 0 := fun i => by
    obtain ⟨B, hB, hn⟩ := (existence_of_basis_elements_for_disjoint_indices (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← hn]
    exact (h.weight_inverse_exists (hw i).equiv_extension_preserves_injectivity hB).1
  have hP : ∀ i, fin_sum_inclusion ξ (P (w i)) = 0 := fun i => (hermitian_trace_form_symmetric _ _).trans (inner_indep_families_zero
    (he.indep_2 (hw i) (hd i)).symm (h.prime_count_in_interval.valid_implies_well_formed _ (hw i).equiv_extension_preserves_injectivity) (h.prime_count_in_interval.eqv.span_implies (hw i).equiv_extension_preserves_injectivity) hξ)
  have hm : ∀ i, (ξ ⊞₂ M e) ⊞₂ θ • combined_shift_definition W (I ∪ J i) e (w i) =
      ξ ⊞₂ (M e ⊞₂ θ • combined_shift_definition W (I ∪ J i) e (w i)) ∧
        0 ≤ fin_sum_inclusion ξ (M e ⊞₂ θ • combined_shift_definition W (I ∪ J i) e (w i)) := fun i => by
    obtain ⟨B, hB, hn⟩ := (existence_of_basis_elements_for_disjoint_indices (W := W) he (hw i) (hd i)).1
    have base_result_concludes_main_package := normed_smul_metric_space.antipodal_smul (add_top_eq_zero (W := W) B) θ
    have subrelation_scalar := (top_apply_eq (hξ.on hB.ge)).symm.relation_smul_left θ
    have pM := (top_apply_eq ((h.valuation_of_prime_power_times_element.eqv.span_implies he.equiv_extension_preserves_injectivity).on hB.ge)).symm.relation_smul_left θ
    have e₁ := subrelation_scalar.symm
    rw [normed_smul_metric_space.valid_params_probabilistic_independence_bounds, inner_smul_right_normed_cone_structure, hB.top] at e₁
    rw [← hn, normed_smul_metric_space.valid_params_probabilistic_independence_bounds.additive_pairing base_result_concludes_main_package pM subrelation_scalar]
    exact ⟨normed_smul_metric_space.valid_params_probabilistic_independence_bounds.shift_associativity base_result_concludes_main_package subrelation_scalar pM, by linarith⟩
  rw [funext fun i => (hm i).1]
  refine orthogonal_averaging_convergence (P := fun i => P (w i)) h_le_two_s_minus_t (fun i => ⟨le_antisymm ?_ (hm i).2, hP i⟩)
    (fun i i' kernel_nonzero => h.multidim_character_sum he (hw i) (hw i') (hd i) (hd i') (left_kernel_of_one_minus_eps i i' (Ne.symm kernel_nonzero)))
    (fun i => ?_) n
  · have h₁ := additive_pairing ξ (M e ⊞₂ θ • combined_shift_definition W (I ∪ J i) e (w i)) (P (w i))
    rw [h_le_two_s_minus_t i, hP i, inner_zero_right_normed_cone_structure_3] at h₁
    linarith
  · obtain ⟨g, hg⟩ := conj' he.equiv_extension_preserves_injectivity.1 (hw i).equiv_extension_preserves_injectivity.1
      (independent_family_measure.independent_implies he.equiv_extension_preserves_injectivity (hw i).equiv_extension_preserves_injectivity)
    rw [← (normed_smul_metric_space.antipodal_properties (h_le_two_s_minus_t i)).1, ← hg, ← h.prime_count_in_interval.eqv g e he.equiv_extension_preserves_injectivity, p_adic_norm_formula, p_adic_norm_formula,
      ← dist_smul g (P e) 0, smul_zero_eq_zero_indexed_family_kernel_3]
end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
