module

public import Proofs.renaming_dependent_functions

import Proofs.agreement_on_index_sets

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

variable {Γ Δ Θ : Type}

namespace independent_family_measure

theorem is_iff_ker_eq_independent_family_measure_3 {J : Finset pair_index_type_entropy_decomposition_determinant} {E : saturation_set → Γ} :
    (partition_block.image_finset_under_embedding_dense_module_evaluation J).Is E ↔ Setoid.ker E = submodule_family_from_aux J := Iff.rfl

theorem is_implies_depends_on_independent_family_measure_3 {J : Finset pair_index_type_entropy_decomposition_determinant} {E : saturation_set → Γ} (h : (partition_block.image_finset_under_embedding_dense_module_evaluation J).Is E) : DependsOn E
    (J : Set pair_index_type_entropy_decomposition_determinant) := by
  intro x y hxy
  have existence_of_differentiable_determinant_function : (submodule_family_from_aux J) x y := funext fun n : J => hxy n n.2
  rwa [← is_iff_ker_eq_independent_family_measure_3.mp h] at existence_of_differentiable_determinant_function

theorem is_and_card_implies_surjective_independent_family_measure_3 [Fintype Γ] {J : Finset pair_index_type_entropy_decomposition_determinant} {E : saturation_set → Γ} (h : (partition_block.image_finset_under_embedding_dense_module_evaluation J).Is E)
    (card : Fintype.card (dependent_fin_family_type J) = Fintype.card Γ) : proper_analytic_action_data E := by
  let f : dependent_fin_family_type J → Γ := fun x => E (extend_2 J x)
  have hf : Function.Injective f := fun x y hxy => by
    have h_mem_t_2 : coordinate_projection_probabilistic_independence_bounds J (extend_2 J x) = coordinate_projection_probabilistic_independence_bounds J (extend_2 J y) := (is_iff_ker_eq_independent_family_measure_3.mp h ▸ hxy : submodule_family_from_aux J _ _)
    rwa [left_inverse_of, left_inverse_of] at h_mem_t_2
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, card⟩)
  have q_exists : E = fun ω => e (coordinate_projection_probabilistic_independence_bounds J ω) := funext fun ω => (depends_on_preserved_under (is_implies_depends_on_independent_family_measure_3 h) ω).symm
  exact q_exists ▸ equiv_preserves_valid_config (indep_finset_family J) e

theorem card_singleton_partition {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (dependent_fin_family_type {trace_JAJA q l}) = q := by
  simp; exact Nat.sub_add_cancel hq

theorem exists_disjoint_partition_of_cardinality (I : Finset pair_index_type_entropy_decomposition_determinant) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset pair_index_type_entropy_decomposition_determinant, Disjoint I J ∧ Fintype.card (dependent_fin_family_type J) = q := by
  rcases Nat.lt_or_ge q 2 with h | h
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp; omega⟩
  · exact ⟨{trace_JAJA q ((I.image Prod.snd).sup id + 1)}, Finset.disjoint_singleton_right.mpr fun hmem =>
      Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.snd hmem)),
      card_singleton_partition h _⟩

end independent_family_measure

theorem setup_instance_with_nezero_nat (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (E : saturation_set → Γ) (J : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I J ∧ proper_analytic_action_data E ∧ (partition_block.image_finset_under_embedding_dense_module_evaluation J).Is E := by
  obtain ⟨J, hIJ, hcard⟩ := independent_family_measure.exists_disjoint_partition_of_cardinality I (Fintype.card_pos (α := Γ))
  let e : independent_family_measure.dependent_fin_family_type J ≃ Γ := Fintype.equivOfCardEq hcard
  have his : (partition_block.image_finset_under_embedding_dense_module_evaluation J).Is fun ω => e (coordinate_projection_probabilistic_independence_bounds J ω) :=
    independent_family_measure.is_iff_ker_eq_independent_family_measure_3.mpr (by ext x y; exact e.injective.eq_iff)
  exact ⟨_, J, hIJ, independent_family_measure.is_and_card_implies_surjective_independent_family_measure_3 his hcard, his⟩

theorem integer_module_rank_bound (Γ : Type) [Fintype Γ] [Nonempty Γ] {Z : saturation_set → Δ} (h : Loc Z) :
    ∃ E : saturation_set → Γ, proper_analytic_action_data E ∧ Indep E Z := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨E, J, hIJ, hunif, his⟩ := setup_instance_with_nezero_nat Γ I
  exact ⟨E, hunif, indep_of_disjoint_index_sets (independent_family_measure.is_implies_depends_on_independent_family_measure_3 his) hI hIJ.symm⟩

namespace independent_family_measure

theorem card_filter_mul_eq_card_and {X : Type} [Fintype X]
    (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    holomorphic_function.probability_x (fun x : {x // p x} => q x) * holomorphic_function.probability_x p = holomorphic_function.probability_x fun x => q x ∧ p x := by
  classical
  have hpos := (Fintype.card_pos (α := { x // p x })).ne'
  unfold holomorphic_function.probability_x
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
    Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter p q).trans
      (Equiv.subtypeEquivRight fun _ => and_comm))]
  field_simp

private theorem probability_depends_on_restriction {Z : saturation_set → Δ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant))
    (P : Δ → Prop) :
    probability_x (fun ω => P (Z ω)) = holomorphic_function.probability_x fun x : dependent_fin_family_type I => P (Z (extend_2 I x)) := by
  rw [prob_eq_finite_sum fun ω ω' hh => congrArg P (h hh)]; unfold approx_probability; congr 1

private theorem setoid_ker_agree_on_predicate {p : pair_index_type_entropy_decomposition_determinant → Prop} {ω ω' : saturation_set} :
    Setoid.ker (fun (ω : saturation_set) (n : {n // p n}) => ω n) ω ω' ↔ ∀ n, p n → ω n = ω' n :=
  Setoid.ker_def.trans (funext_iff.trans ⟨fun h n hn => h ⟨n, hn⟩, fun h n => h n n.2⟩)

theorem exists_independent_complement_rename {Z' : saturation_set → Δ} {E : saturation_set → Θ} (h' : Loc Z') (hE : Loc E) (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (φ : Set.range E → saturation_set → Δ) (J : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I J ∧
        (∀ e, DependsOn (φ e) (J : Set pair_index_type_entropy_decomposition_determinant)) ∧
      ∀ e z, probability_x (fun ω => φ e ω = z) * probability_x (fun ω => E ω = e) = probability_x fun ω => Z' ω = z ∧ E ω = e := by
  classical
  have : Fintype (Set.range E) := (Loc.step_property_implies_finite_step_range hE).fintype
  obtain ⟨K, hK⟩ := Loc.pair_height_add h' hE
  have energy_eq : DependsOn E (K : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ h => congrArg Prod.snd (hK h)
  have _ : ∀ e : Set.range E, Nonempty {x : dependent_fin_family_type K // E (extend_2 K x) = e} :=
    fun ⟨_, ω, he⟩ => ⟨⟨coordinate_projection_probabilistic_independence_bounds K ω, (depends_on_preserved_under energy_eq ω).trans he⟩⟩
  obtain ⟨T, J, hIJ, hT, h_bilinear_action⟩ := setup_instance_with_nezero_nat
    ((e : Set.range E) → {x : dependent_fin_family_type K // E (extend_2 K x) = e}) I
  refine ⟨fun e ω => Z' (extend_2 K (T ω e).1), J, hIJ, fun e ω ω' h => congrArg
    (fun t => Z' (extend_2 K (t e).1)) (is_implies_depends_on_independent_family_measure_3 h_bilinear_action h), fun e z => ?_⟩
  rw [probability_of_preimage (((indep_pi_iff (E := fun α ω => T ω α)).1 hT).1 e)
      (fun x => Z' (extend_2 K x.1) = z),
    probability_depends_on_restriction energy_eq (· = e.1), probability_depends_on_restriction (Z := pair_height_add Z' E) hK (fun c => c.1 = z ∧ c.2 = e.1)]
  convert card_filter_mul_eq_card_and (fun x => E (extend_2 K x) = e.1) (fun x => Z' (extend_2 K x) = z) using 2

end independent_family_measure

theorem conditionally_independent.equiv_basis_exists {Z : saturation_set → Γ} {Z' : saturation_set → Δ} {E : saturation_set → Θ} (h : conditionally_independent Z Z' E)
    (hE : measurable_wrt E Z)
    {I : Finset pair_index_type_entropy_decomposition_determinant} (hI : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) : ∃ (g : equiv_relabeling_as_monodromy_matrix) (I₁ : Finset pair_index_type_entropy_decomposition_determinant),
        Disjoint I I₁ ∧
      loc_action g Z = Z ∧ measurable_wrt (loc_action g Z') (pair_height_add E (coordinate_projection_probabilistic_independence_bounds I₁)) := by
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, hZ', h_k_exists_3, h_nilpotent_2⟩ := h
  obtain ⟨φ, J, hIJ, h_subset_product_empty, hφ⟩ := independent_family_measure.exists_independent_complement_rename hZ' h_k_exists_3 I
  let Y : saturation_set → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY : measurable_wrt Y (pair_height_add E (coordinate_projection_probabilistic_independence_bounds J)) := fun ω ω' h => by
    have he : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst h)
    exact (congrArg (φ · ω) he).trans (h_subset_product_empty _ fun n hn => congrFun (congrArg Prod.snd h) ⟨n, hn⟩)
  suffices analyticity_hyp_2 : vector_disagreement_negligible (pair_height_add Z Z') (pair_height_add Z Y) by
    obtain ⟨g, hg, hg'⟩ := independent_family_measure.exists_equiv_pair (Loc.pair_height_add one_point_weighted_sum_probabilistic_independence_bounds hZ')
      (Loc.pair_height_add one_point_weighted_sum_probabilistic_independence_bounds (Loc.pair_relation_base (Loc.pair_height_add h_k_exists_3 (independent_family_measure.reindex_is_local J)) hY)) analyticity_hyp_2
    exact ⟨g, J, hIJ, hg, hg' ▸ hY⟩
  rintro ⟨a, z⟩
  obtain ⟨omega_singleton, rfl⟩ | ha := em (∃ ω, Z ω = a)
  swap
  · rw [independent_family_measure.probability_of_false_event fun ω h => ha ⟨ω, congrArg Prod.fst h⟩,
      independent_family_measure.probability_of_false_event fun ω h => ha ⟨ω, congrArg Prod.fst h⟩]
  set e : Set.range E := ⟨E omega_singleton, omega_singleton, rfl⟩
  have tau_im_bound : ∀ ω, Z ω = Z omega_singleton → Y ω = φ e ω :=
    fun ω h => congrArg (φ · ω) (Subtype.ext (hE ω omega_singleton h) : (⟨E ω, ω, rfl⟩ : Set.range E) = e)
  have hleft : (probability_x fun ω => pair_height_add Z Z' ω = (Z omega_singleton, z)) =
      probability_x fun ω => Z ω = Z omega_singleton ∧ Z' ω = z ∧ E ω = E omega_singleton := independent_family_measure.probability_congr fun ω =>
    ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h, hE ω omega_singleton (congrArg Prod.fst h)⟩,
      fun h => Prod.ext h.1 h.2.1⟩
  have hright : (probability_x fun ω => pair_height_add Z Y ω = (Z omega_singleton, z)) =
      (probability_x fun ω => Z ω = Z omega_singleton) * probability_x fun ω => φ e ω = z := by
    rw [← independent_family_measure.independent_events_factor (A := fun ω => Z ω = Z omega_singleton)
      (fun ω ω' h => congrArg (· = Z omega_singleton) (hI h)) (fun ω ω' h => congrArg (· = z) (h_subset_product_empty _ h)) hIJ]
    exact independent_family_measure.probability_congr fun ω => ⟨fun h => ⟨congrArg Prod.fst h,
      (tau_im_bound ω (congrArg Prod.fst h)).symm.trans (congrArg Prod.snd h)⟩,
        fun h => Prod.ext h.1 ((tau_im_bound ω h.1).trans h.2)⟩
  have h_pow_le_e : (probability_x fun ω => Z ω = Z omega_singleton) = probability_x fun ω => Z ω = Z omega_singleton ∧ E ω = E omega_singleton :=
    independent_family_measure.probability_congr fun ω => ⟨fun h => ⟨h, hE ω omega_singleton h⟩, And.left⟩
  rw [hleft, hright, h_pow_le_e]
  refine mul_right_cancel₀ (?_ : 0 < probability_x fun ω => E ω = E omega_singleton).ne' ?_
  · exact independent_family_measure.prob_positive_if_holds (Loc.comp h_k_exists_3 (· = E omega_singleton)) rfl
  rw [h_nilpotent_2, ← hφ e z, mul_assoc]

namespace independent_family_measure

theorem is_preserved_under_move {B : partition_block} {Z : saturation_set → Γ} (h : B.Is Z) (g : equiv_relabeling_as_monodromy_matrix) : (B.move g).Is (loc_action g Z) :=
  (ker_action_eq_move g Z).trans (congrArg _ h)

theorem preserved_under_move_independent_family_measure_2 {B : partition_block} {Z : saturation_set → Γ} (h : B.kernel_refines_block_move Z) (g : equiv_relabeling_as_monodromy_matrix) : (B.move g).kernel_refines_block_move (loc_action g Z) :=
  ((tree_node_tree_pullback_submodule.move_le_iff_le g.1).2 h).trans_eq (ker_action_eq_move g Z).symm

theorem preserved_under_move_independent_family_measure_3 {B : partition_block} {Z : saturation_set → Γ} (h : B.is_compatible_with Z) (g : equiv_relabeling_as_monodromy_matrix) :
    (B.move g).is_compatible_with (loc_action g Z) :=
  ⟨Loc.loc_action h.1 g, ((tree_node_tree_pullback_submodule.move_le_iff_le g.1).2 h.2).trans_eq (ker_action_eq_move g Z).symm⟩

theorem move_inverse_eq_default (B : partition_block) : B.move B.g⁻¹ = partition_block.image_finset_under_embedding_dense_module_evaluation B.I :=
  congrArg (fun g => (⟨g, B.I⟩ : partition_block)) (inv_mul_cancel B.g)

theorem disjoint_dependence_implies_independence {I J : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I J) {Z : saturation_set → Γ}
    (h : DependsOn Z (J : Set pair_index_type_entropy_decomposition_determinant)) :
    (partition_block.image_finset_under_embedding_dense_module_evaluation I).is_compatible_with Z :=
  ⟨⟨J, h⟩, fun {_ _} h' => Setoid.ker_def.2 (h fun n hn =>
    setoid_ker_agree_on_predicate.1 h' n (Finset.disjoint_right.1 hd hn))⟩

theorem sigma_algebra_disjoint_decomposition {I J : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I J) : identity_lift_in_equivalence_class I = submodule_family_from_aux J ⊓ identity_lift_in_equivalence_class (I ∪ J) := by
  ext ω ω'
  unfold identity_lift_in_equivalence_class submodule_family_from_aux
  rw [Setoid.inf_iff_and, setoid_ker_agree_on_predicate, setoid_ker_agree_on_predicate, setoid_ker_agree_on_predicate]
  refine ⟨fun h => ⟨fun n hn => h n (Finset.disjoint_right.1 hd hn),
    fun n hn => h n fun hI => hn (Finset.mem_union_left J hI)⟩, fun ⟨left_kernel_of_one_minus_eps, hIJ'⟩ n hn => ?_⟩
  exact if disjoint_not_mem : n ∈ J then left_kernel_of_one_minus_eps n disjoint_not_mem else hIJ' n (Finset.notMem_union.2 ⟨hn, disjoint_not_mem⟩)

private theorem range_implies_nonempty {Γ : Type} (Z : saturation_set → Γ) : Nonempty Γ :=
  ⟨Z fun n => ⟨0, lt_of_lt_of_le two_pos (class_with_size_at_least_two.two_le n)⟩⟩

private theorem shift_moves_on_finset_image_scaled_gamma_and_measure_construction_3 {g : Equiv.Perm saturation_set} {K : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g K) :
    tree_node_tree_pullback_submodule.move g (identity_lift_in_equivalence_class K) = identity_lift_in_equivalence_class K := by
  have e ω : identity_lift_in_equivalence_class K ω (g.symm ω) := by simpa using hg.1 (g.symm ω)
  exact Setoid.ext fun ω ω' => ⟨fun h => ((e ω).trans h).trans ((identity_lift_in_equivalence_class K).symm' (e ω')),
    fun h => ((identity_lift_in_equivalence_class K).symm' (e ω)).trans (h.trans (e ω'))⟩

private theorem default_block_is_of_renamed {B : partition_block} {Z : saturation_set → Γ} (h : B.Is Z) : (partition_block.image_finset_under_embedding_dense_module_evaluation B.I).Is
    (loc_action B.g⁻¹ Z) := by
  simpa [move_inverse_eq_default] using is_preserved_under_move h B.g⁻¹

theorem exists_rename_between_independent_blocks [Fintype Γ] {I J : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I J) {X Y : saturation_set → Γ}
    (hX : (partition_block.image_finset_under_embedding_dense_module_evaluation I).Is X) (hY : (partition_block.image_finset_under_embedding_dense_module_evaluation J).Is Y) (prob_indep_bound : proper_analytic_action_data X) (h_indep_8 : proper_analytic_action_data Y) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g Y = X ∧ (identity_lift_in_equivalence_class J).move g.1 = identity_lift_in_equivalence_class I := by
  obtain ⟨dX, imaginary_part_det⟩ := And.intro (is_implies_depends_on_independent_family_measure_3 hX) (is_implies_depends_on_independent_family_measure_3 hY)
  obtain ⟨g, hg, e⟩ := conj (span_depends_on imaginary_part_det dX)
    ((span_depends_on dX imaginary_part_det).mono (Finset.coe_subset.2 (Finset.union_comm I J).le))
    (measurable_pair_preservation (indep_of_disjoint_index_sets imaginary_part_det dX hd.symm) (indep_of_disjoint_index_sets dX imaginary_part_det hd)
      (independent_implies h_indep_8 prob_indep_bound) (independent_implies prob_indep_bound h_indep_8))
  have teichmuller_lift_zero_teichmuller_lift_aggregation : loc_action g X = Y := funext fun ω => congrArg Prod.snd (congrFun e ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun e ω), ?_⟩
  rw [sigma_algebra_disjoint_decomposition hd.symm, show ∀ A B : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant, tree_node_tree_pullback_submodule.move (↑g) (A ⊓ B) =
    tree_node_tree_pullback_submodule.move ↑g A ⊓ tree_node_tree_pullback_submodule.move ↑g B from fun _ _ => Setoid.ext fun _ _ => Iff.rfl,
    ← is_iff_ker_eq_independent_family_measure_3.1 hX, ← ker_action_eq_move, teichmuller_lift_zero_teichmuller_lift_aggregation, is_iff_ker_eq_independent_family_measure_3.1 hY, shift_moves_on_finset_image_scaled_gamma_and_measure_construction_3 hg, Finset.union_comm J I,
    ← sigma_algebra_disjoint_decomposition hd]

theorem exists_move_preserving_invariant [Fintype Γ] {B B' : partition_block} {X Y : saturation_set → Γ} (hX : B.Is X)
    (hY : B'.Is Y) (prob_indep_bound : proper_analytic_action_data X)
    (h_indep_8 : proper_analytic_action_data Y) : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g Y = X ∧ (B'.move g).block_to_move_alt = B.block_to_move_alt := by
  have := independent_family_measure.range_implies_nonempty X
  obtain ⟨E, K, hK, sub_zero_one, hE⟩ := setup_instance_with_nezero_nat Γ (B.I ∪ B'.I)
  obtain ⟨g₁, e₁, c₁⟩ := exists_rename_between_independent_blocks (Finset.disjoint_union_left.1 hK).2.symm
    hE (default_block_is_of_renamed hY) sub_zero_one (proper_analytic_action_data.loc_action h_indep_8 B'.g⁻¹)
  obtain ⟨g₂, e₂, c₂⟩ := exists_rename_between_independent_blocks (Finset.disjoint_union_left.1 hK).1
    (default_block_is_of_renamed hX) hE (proper_analytic_action_data.loc_action prob_indep_bound B.g⁻¹) sub_zero_one
  refine ⟨B.g * g₂ * g₁ * B'.g⁻¹, ?_, ?_⟩
  · simp only [group_action_composition_probabilistic_independence_bounds, e₁, e₂, rename_involutive]
  · change tree_node_tree_pullback_submodule.move (↑(B.g * g₂ * g₁ * B'.g⁻¹ * B'.g)) (identity_lift_in_equivalence_class B'.I) = tree_node_tree_pullback_submodule.move (↑B.g) (identity_lift_in_equivalence_class B.I)
    rw [inv_mul_cancel_right, ← c₂, ← c₁]; rfl

theorem union_eq_inf (I J : Finset pair_index_type_entropy_decomposition_determinant) : submodule_family_from_aux (I ∪ J) = submodule_family_from_aux I ⊓ submodule_family_from_aux J := by
  ext ω ω'
  unfold submodule_family_from_aux
  simp only [Setoid.inf_iff_and, Setoid.ker_def, funext_iff, Subtype.forall, Finset.mem_union,
    or_imp, forall_and]

end independent_family_measure

theorem Indep.dep_surjective_index {Z : saturation_set → Γ} {Z' : saturation_set → Δ}
    (h : Indep Z Z') : ∃ B : partition_block, B.kernel_refines_block_move Z ∧ B.is_compatible_with Z' := by
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, hZ', -⟩ := id h
  obtain ⟨g₁, I₁, -, h₁⟩ := independent_family_measure.local_implies_disjoint_dependent one_point_weighted_sum_probabilistic_independence_bounds ∅
  obtain ⟨g₂, I₂, hI, h₂⟩ := independent_family_measure.local_implies_disjoint_dependent hZ' I₁
  have hi := indep_of_disjoint_index_sets h₁ h₂ hI
  obtain ⟨g, e₁, e₂⟩ := independent_family_measure.exists_equiv_pair (Loc.pair_height_add hi.1 hi.2.1) (Loc.pair_height_add one_point_weighted_sum_probabilistic_independence_bounds hZ')
    (independent_family_measure.measurable_pair_preservation hi h (independent_family_measure.loc_implies_measurable_transform one_point_weighted_sum_probabilistic_independence_bounds g₁)
      (independent_family_measure.loc_implies_measurable_transform hZ' g₂))
  have h_main_implication_6 : (partition_block.image_finset_under_embedding_dense_module_evaluation I₁).kernel_refines_block_move (probabilistic_independence_bounds.loc_action g₁ Z) := fun _ _ hω => h₁ fun i hi =>
      congrFun hω ⟨i, hi⟩
  exact ⟨partition_block.move g (partition_block.image_finset_under_embedding_dense_module_evaluation I₁), e₁ ▸ independent_family_measure.preserved_under_move_independent_family_measure_2 h_main_implication_6 g,
    e₂ ▸ independent_family_measure.preserved_under_move_independent_family_measure_3 (independent_family_measure.disjoint_dependence_implies_independence hI h₂) g⟩

theorem proper_analytic_action_data.dep_surjective_index [Fintype Γ] {E : saturation_set → Γ} {Z : saturation_set → Δ} (hE : proper_analytic_action_data E) (h : Indep E Z) :
    ∃ B : partition_block, B.Is E ∧ B.is_compatible_with Z := by
  obtain ⟨h_log_bound_5, ⟨I, hI⟩, -⟩ := id h
  have := independent_family_measure.range_implies_nonempty E
  obtain ⟨E₀, J, hIJ, h_disjoint_surj_3, left_kernel_of_one_minus_eps⟩ := setup_instance_with_nezero_nat Γ I
  have corrected_q_module_map := independent_family_measure.is_implies_depends_on_independent_family_measure_3 left_kernel_of_one_minus_eps
  obtain ⟨g, e₁, e₂⟩ := independent_family_measure.exists_equiv_pair (Loc.pair_height_add ⟨J, corrected_q_module_map⟩ ⟨I, hI⟩) (Loc.pair_height_add h_log_bound_5 ⟨I, hI⟩)
    (independent_family_measure.measurable_pair_preservation (indep_of_disjoint_index_sets corrected_q_module_map hI hIJ.symm) h
      (independent_family_measure.independent_implies h_disjoint_surj_3 hE) fun _ => rfl)
  exact ⟨partition_block.move g (partition_block.image_finset_under_embedding_dense_module_evaluation J), e₁ ▸ independent_family_measure.is_preserved_under_move left_kernel_of_one_minus_eps g,
    e₂ ▸ independent_family_measure.preserved_under_move_independent_family_measure_3 (independent_family_measure.disjoint_dependence_implies_independence hIJ.symm hI) g⟩

theorem partition_block.splitting_lemma_surjective_hom [Fintype Γ] [Fintype Δ] {B : partition_block} {E : saturation_set → Γ} {E' : saturation_set → Δ}
    (h : B.Is (pair_height_add E E'))
    (hu : proper_analytic_action_data (pair_height_add E E')) : ∃ B₁ B₂, B.matrix_split_data B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  obtain ⟨_, _⟩ : Nonempty Γ ∧ Nonempty Δ :=
      ⟨independent_family_measure.range_implies_nonempty E, independent_family_measure.range_implies_nonempty E'⟩
  obtain ⟨E₁, J₁, -, u₁, h₁⟩ := setup_instance_with_nezero_nat Γ ∅
  obtain ⟨E₂, J₂, left_kernel_of_one_minus_eps, sum_problem_instance_parameters, h₂⟩ := setup_instance_with_nezero_nat Δ J₁
  have h₁₂ : (partition_block.image_finset_under_embedding_dense_module_evaluation (J₁ ∪ J₂)).Is (pair_height_add E₁ E₂) := by
    rw [independent_family_measure.is_iff_ker_eq_independent_family_measure_3, independent_family_measure.union_eq_inf,
      ← independent_family_measure.is_iff_ker_eq_independent_family_measure_3.1 h₁, ← independent_family_measure.is_iff_ker_eq_independent_family_measure_3.1 h₂]
    exact Setoid.ext fun _ _ => Prod.ext_iff
  have u₁₂ := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨u₁, sum_problem_instance_parameters, indep_of_disjoint_index_sets
    (independent_family_measure.is_implies_depends_on_independent_family_measure_3 h₁) (independent_family_measure.is_implies_depends_on_independent_family_measure_3 h₂) left_kernel_of_one_minus_eps⟩
  obtain ⟨g, e, c⟩ := independent_family_measure.exists_move_preserving_invariant h h₁₂ hu u₁₂
  have e₁ : loc_action g E₁ = E := funext fun ω => congrArg Prod.fst (congrFun e ω)
  have e₂ : loc_action g E₂ = E' := funext fun ω => congrArg Prod.snd (congrFun e ω)
  exact ⟨_, _, ⟨g * 1, J₁, J₂, left_kernel_of_one_minus_eps, rfl, rfl, rfl, rfl,
    h ▸ e ▸ independent_family_measure.is_preserved_under_move h₁₂ g, c.symm⟩,
    e₁ ▸ independent_family_measure.is_preserved_under_move h₁ g, e₂ ▸ independent_family_measure.is_preserved_under_move h₂ g⟩

theorem partition_block.Is.unit_avoidance_subset {B : partition_block} {Z : saturation_set → Γ} (h : B.Is Z) : Loc Z := by
  rw [← independent_family_measure.rename_involutive B.g Z]
  exact Loc.loc_action ⟨B.I, independent_family_measure.is_implies_depends_on_independent_family_measure_3 (independent_family_measure.default_block_is_of_renamed h)⟩ B.g

private theorem size_of {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : class_with_size_at_least_two.size (trace_JAJA q k) = q :=
  show q - 2 + 2 = q by omega

theorem is_probabilistic_independence_bounds_3 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : (partition_block.image_finset_under_embedding_dense_module_evaluation {trace_JAJA q l}).Is (submodule_finite_support_basis q l) := by
  refine independent_family_measure.is_iff_ker_eq_independent_family_measure_3.2 (Setoid.ext fun ω ω' => ?_)
  unfold submodule_family_from_aux
  simp [submodule_finite_support_basis, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (size_of hq _)), Fin.val_inj]

private theorem is_indexed_family {q : ℕ} (hq : 2 ≤ q) {σ : Type} [Fintype σ] (i : σ ↪ ℕ) :
    (partition_block.image_finset_under_embedding_dense_module_evaluation (Finset.univ.image fun α => trace_JAJA q (i α))).Is fun ω α => submodule_finite_support_basis q (i α) ω := by
  refine independent_family_measure.is_iff_ker_eq_independent_family_measure_3.2 (Setoid.ext fun ω ω' => ?_)
  unfold submodule_family_from_aux
  simp [submodule_finite_support_basis, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (size_of hq _)), Fin.val_inj]

theorem slice_preserves_validity {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    proper_analytic_action_data fun ω α => submodule_finite_support_basis q (i α) ω := by
  refine independent_family_measure.is_and_card_implies_surjective_independent_family_measure_3 (is_indexed_family hq i) ?_
  simp only [Fintype.card_pi, ZMod.card, Fintype.card_fin]
  rw [Finset.prod_coe_sort _ class_with_size_at_least_two.size,
    Finset.prod_image (g := fun α => trace_JAJA q (i α)) fun _ _ _ _ h => i.injective (Prod.mk.inj h).2]
  simp [size_of hq]

theorem partition_block.exists_vanishing_index {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] {B : partition_block}
    {E : σ → saturation_set → ZMod q} (hB : B.Is fun ω α => E α ω) (hE : proper_analytic_action_data fun ω α => E α ω) (i : σ ↪ ℕ) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, (∀ α, loc_action g (submodule_finite_support_basis q (i α)) = E α) ∧
      (partition_block.mk g (Finset.univ.image fun α => trace_JAJA q (i α))).block_to_move_alt = B.block_to_move_alt := by
  obtain ⟨g, hg, hcov⟩ := independent_family_measure.exists_move_preserving_invariant hB (is_indexed_family hq i) hE
      (slice_preserves_validity hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, by
      simpa [partition_block.move, partition_block.image_finset_under_embedding_dense_module_evaluation] using hcov⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
