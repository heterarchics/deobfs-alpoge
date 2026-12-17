module

public import Proofs.congruence_renaming
import Proofs.index_agreement_congruence

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable {Γ Δ Θ : Type}

namespace independent_family_measure
theorem is_iff_ker_eq_independent_family_measure_2 {J : Finset pair_index_type_entropy_decomposition_determinant} {E : product_finite_type → Γ} : (partition_block.identity_basis J).Is E ↔ Setoid.ker E = submodule_family_from_aux J := Iff.rfl

theorem is_implies_depends_on_independent_family_measure_2 {J : Finset pair_index_type_entropy_decomposition_determinant} {E : product_finite_type → Γ} (h : (partition_block.identity_basis J).Is E) : DependsOn E (J : Set pair_index_type_entropy_decomposition_determinant) :=
  depends_on_iff_ker_containment.2 (is_iff_ker_eq_independent_family_measure_2.1 h).ge

theorem is_and_card_implies_surjective_independent_family_measure_2 [Fintype Γ] {J : Finset pair_index_type_entropy_decomposition_determinant} {E : product_finite_type → Γ} (h : (partition_block.identity_basis J).Is E)
    (card : Fintype.card (dependent_fin_family_type J) = Fintype.card Γ) : proper_analytic_action_data E := by
  have inj : Function.Injective fun x => E (embedding_difference_extension J x) := fun x y e => by
    have : submodule_family_from_aux J (embedding_difference_extension J x) (embedding_difference_extension J y) := (is_iff_ker_eq_independent_family_measure_2.1 h).le e
    exact (reindex_roundtrip J x).symm.trans (Eq.trans this (reindex_roundtrip J y))
  have := measurable_comp_equiv (image_preserves_automorphic_data J) (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, card⟩))
  simpa only [Equiv.ofBijective_apply, depends_on_reindex_eq (is_implies_depends_on_independent_family_measure_2 h)] using this

theorem singleton_construction_card_eq_q {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (dependent_fin_family_type {valuation_subring_not_mem_iff q l}) = q := by
  rw [Fintype.card_pi, Finset.prod_coe_sort {valuation_subring_not_mem_iff q l} fun n => Fintype.card (Fin (class_with_size_at_least_two.size n)),
    Finset.prod_singleton, Fintype.card_fin]
  exact Nat.sub_add_cancel hq

theorem exists_disjoint_card_q (I : Finset pair_index_type_entropy_decomposition_determinant) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset pair_index_type_entropy_decomposition_determinant, Disjoint I J ∧ Fintype.card (dependent_fin_family_type J) = q := by
  rcases (Nat.succ_le_of_lt hq).eq_or_lt with rfl | hq
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp⟩
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨{valuation_subring_not_mem_iff q l}, Finset.disjoint_singleton_right.2 fun h => hl (Finset.mem_image_of_mem Prod.snd h),
    singleton_construction_card_eq_q hq l⟩
end independent_family_measure

theorem exists_disjoint_surjective_is (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (E : product_finite_type → Γ) (J : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I J ∧ proper_analytic_action_data E ∧ (partition_block.identity_basis J).Is E := by
  obtain ⟨J, hd, card⟩ := independent_family_measure.exists_disjoint_card_q I (Fintype.card_pos (α := Γ))
  let e := Fintype.equivOfCardEq card
  exact ⟨fun ω => e (prime_homogeneity_conjecture J ω), J, hd, independent_family_measure.measurable_comp_equiv (image_preserves_automorphic_data J) e, Setoid.ext fun _ _ => e.injective.eq_iff⟩

theorem integer_module_rank_bound (Γ : Type) [Fintype Γ] [Nonempty Γ] {Z : product_finite_type → Δ} (h : Loc Z) :
    ∃ E : product_finite_type → Γ, proper_analytic_action_data E ∧ Indep E Z :=
  let ⟨I, hI⟩ := h
  let ⟨E, _, hd, hE, left_kernel_of_one_minus_eps⟩ := exists_disjoint_surjective_is Γ I
  ⟨E, hE, indep_of_disjoint_supports_probabilistic_independence_bounds (independent_family_measure.is_implies_depends_on_independent_family_measure_2 left_kernel_of_one_minus_eps) hI hd.symm⟩

namespace independent_family_measure
theorem card_product_rule {X : Type} [Fintype X] (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    holomorphic_function.probability_x (fun x : {x // p x} => q x) * holomorphic_function.probability_x p = holomorphic_function.probability_x fun x => q x ∧ p x := by
  classical
  have pos : (Fintype.card {x // p x} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold holomorphic_function.probability_x
  rw [← Fintype.card_subtype p, div_mul_div_cancel₀ pos]
  congr 2
  exact Finset.card_bij (fun x _ => x.1) (fun x hx => by simpa [x.2] using hx) (fun _ _ _ _ => Subtype.ext)
    fun x hx => by simpa [and_comm] using hx

theorem exists_factorization_local_maps {Z' : product_finite_type → Δ} {E : product_finite_type → Θ} (h' : Loc Z') (hE : Loc E) (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (φ : Set.range E → product_finite_type → Δ) (J : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I J ∧ (∀ e, DependsOn (φ e) (J : Set pair_index_type_entropy_decomposition_determinant)) ∧
      ∀ e z, probability_x (fun ω => φ e ω = z) * probability_x (fun ω => E ω = e) = probability_x fun ω => Z' ω = z ∧ E ω = e := by
  classical
  obtain ⟨K, hK', hK⟩ := loc_common_support h' hE
  have := hE.delta_bounded_finite_range.fintype
  let fib : Set.range E → Type := fun e => {x : dependent_fin_family_type K // E (embedding_difference_extension K x) = e}
  have : ∀ e, Nonempty (fib e) := fun ⟨_, ω, e⟩ => ⟨⟨prime_homogeneity_conjecture K ω, (depends_on_reindex_eq hK ω).trans e⟩⟩
  obtain ⟨T, J, hd, hT, left_kernel_of_one_minus_eps⟩ := exists_disjoint_surjective_is (∀ e, fib e) I
  refine ⟨fun e ω => Z' (embedding_difference_extension K (T ω e).1), J, hd,
    fun e => depends_on_composition (is_implies_depends_on_independent_family_measure_2 left_kernel_of_one_minus_eps) (relation_composition_right T fun t => Z' (embedding_difference_extension K (t e).1)), fun e z => ?_⟩
  rw [uniform_variable_measure_eq_counting ((indep_pi_family_iff (E := fun e ω => T ω e)).1 hT |>.1 e) fun x => Z' (embedding_difference_extension K x.1) = z,
    depends_on_measure_eq_finite_sum (depends_on_composition hK (relation_composition_right E (· = e.1))),
    depends_on_measure_eq_finite_sum (I := K) fun ω ω' eq => congrArg₂ (fun a b => a = z ∧ b = e.1) (hK' eq) (hK eq)]
  exact card_product_rule (fun x => E (embedding_difference_extension K x) = e) fun x => Z' (embedding_difference_extension K x) = z
end independent_family_measure

theorem conditionally_independent.exists_equiv_of_measurable {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {E : product_finite_type → Θ} (h : conditionally_independent Z Z' E) (hE : measurable_wrt E Z)
    {I : Finset pair_index_type_entropy_decomposition_determinant} (hI : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) : ∃ (g : equiv_relabeling_as_monodromy_matrix) (I₁ : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I I₁ ∧
      loc_rename g Z = Z ∧ measurable_wrt (loc_rename g Z') (computable_pair_computable_function_closure_5_2 E (prime_homogeneity_conjecture I₁)) := by
  obtain ⟨morphism_evaluation_at_points, hZ', h_applied_3, cond⟩ := h
  obtain ⟨φ, J, hd, dep, law⟩ := independent_family_measure.exists_factorization_local_maps hZ' h_applied_3 I
  let Y : product_finite_type → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY : measurable_wrt Y (computable_pair_computable_function_closure_5_2 E (prime_homogeneity_conjecture J)) := fun ω ω' e => by
    have e₁ : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst e)
    simp only [Y, e₁]
    exact dep _ (theta_non_degenerate.agrees_on_finset_iff.1 (congrArg Prod.snd e))
  have equiv_centers : vector_disagreement_negligible (computable_pair_computable_function_closure_5_2 Z Z') (computable_pair_computable_function_closure_5_2 Z Y) := fun ⟨c, z⟩ => by
    simp only [Prod.mk.injEq]
    by_cases hc : ∃ omega_singleton, Z omega_singleton = c
    swap
    · rw [independent_family_measure.measure_of_false fun ω hω => hc ⟨ω, hω.1⟩, independent_family_measure.measure_of_false fun ω hω => hc ⟨ω, hω.1⟩]
    obtain ⟨omega_singleton, rfl⟩ := hc
    have e₁ : probability_x (fun ω => Z ω = Z omega_singleton ∧ Z' ω = z) = probability_x fun ω => Z ω = Z omega_singleton ∧ Z' ω = z ∧ E ω = E omega_singleton :=
      independent_family_measure.prob_congr_modular_update_probability_2 fun ω => and_congr_right fun e => (and_iff_left (hE _ _ e)).symm
    have e₂ : probability_x (fun ω => Z ω = Z omega_singleton ∧ E ω = E omega_singleton) = probability_x fun ω => Z ω = Z omega_singleton :=
      independent_family_measure.prob_congr_modular_update_probability_2 fun ω => and_iff_left_of_imp (hE _ _)
    have e₃ : probability_x (fun ω => Z ω = Z omega_singleton ∧ Y ω = z) = probability_x fun ω => Z ω = Z omega_singleton ∧ φ ⟨E omega_singleton, omega_singleton, rfl⟩ ω = z :=
      independent_family_measure.prob_congr_modular_update_probability_2 fun ω => and_congr_right fun e => by
        have : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E omega_singleton, omega_singleton, rfl⟩ := Subtype.ext (hE _ _ e)
        simp only [Y, this]
    refine mul_right_cancel₀ (independent_family_measure.card_pos_of_mem (A := fun ω => E ω = E omega_singleton) (h_applied_3.comp (· = E omega_singleton)) rfl).ne' ?_
    rw [e₁, cond, e₂, e₃, (indep_of_disjoint_supports_probabilistic_independence_bounds hI (dep _) hd).2.2, mul_assoc, law]
  obtain ⟨g, hg, hg'⟩ := independent_family_measure.congruence_pair_local (morphism_evaluation_at_points.computable_pair_computable_function_closure_5_2 hZ') (morphism_evaluation_at_points.computable_pair_computable_function_closure_5_2 ((h_applied_3.computable_pair_computable_function_closure_5_2 (independent_family_measure.reindex_is_local J)).pair_is_dependent hY)) equiv_centers
  exact ⟨g, J, hd, hg, hg' ▸ hY⟩

namespace independent_family_measure
theorem is_invariant_under_move {B : partition_block} {Z : product_finite_type → Γ} (h : B.Is Z) (g : equiv_relabeling_as_monodromy_matrix) : (B.move g).Is (loc_rename g Z) :=
  congrArg (tree_node_tree_pullback_submodule.move g.1) h
theorem invariant_under_move_independent_family_measure_2 {B : partition_block} {Z : product_finite_type → Γ} (h : B.kernel_refines_block_move Z) (g : equiv_relabeling_as_monodromy_matrix) : (B.move g).kernel_refines_block_move (loc_rename g Z) :=
  theta_non_degenerate.move_monotone_index_renaming_agreement_2 g.1 h
theorem invariant_under_move_independent_family_measure_3 {B : partition_block} {Z : product_finite_type → Γ} (h : B.is_compatible_with Z) (g : equiv_relabeling_as_monodromy_matrix) : (B.move g).is_compatible_with (loc_rename g Z) :=
  ⟨h.1.loc_rename g, theta_non_degenerate.move_monotone_index_renaming_agreement_2 g.1 h.2⟩
theorem move_inverse_gives_base (B : partition_block) : B.move B.g⁻¹ = partition_block.identity_basis B.I := by
  rw [partition_block.move, inv_mul_cancel, partition_block.identity_basis]

theorem depends_on_implies_measurable {I J : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I J) {Z : product_finite_type → Γ} (h : DependsOn Z (J : Set pair_index_type_entropy_decomposition_determinant)) :
    (partition_block.identity_basis I).is_compatible_with Z :=
  ⟨⟨J, h⟩, fun _ _ e => h fun n hn => theta_non_degenerate.agree_off_iff.1 e n (Finset.disjoint_right.1 hd hn)⟩

theorem sigma_alg_disjoint_decomposition {I J : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I J) : sqrt_2 I = submodule_family_from_aux J ⊓ sqrt_2 (I ∪ J) := by
  refine le_antisymm (le_inf ?_ (theta_non_degenerate.agree_off_monotone Finset.subset_union_left)) ?_
  · exact fun _ _ e => theta_non_degenerate.agrees_on_finset_iff.2 fun n hn => theta_non_degenerate.agree_off_iff.1 e n (Finset.disjoint_right.1 hd hn)
  · rw [← Finset.union_sdiff_cancel_left hd]
    simpa using theta_non_degenerate.meet_agree_on_complement_le_agree_off (I := I) (I' := I ∪ J)

theorem exists_measure_preserving_map_disjoint [Fintype Γ] {I J : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I J) {X Y : product_finite_type → Γ}
    (hX : (partition_block.identity_basis I).Is X) (hY : (partition_block.identity_basis J).Is Y) (prob_indep_bound : proper_analytic_action_data X) (h_indep_4 : proper_analytic_action_data Y) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_rename g Y = X ∧ (sqrt_2 J).move g.1 = sqrt_2 I := by
  have dX := is_implies_depends_on_independent_family_measure_2 hX
  have imaginary_part_det := is_implies_depends_on_independent_family_measure_2 hY
  have ind := indep_of_disjoint_supports_probabilistic_independence_bounds dX imaginary_part_det hd
  obtain ⟨g, multi_poly_index_map, hg⟩ := conj (Finset.union_comm J I ▸ depends_on_pair_union imaginary_part_det dX) (depends_on_pair_union dX imaginary_part_det)
    (independent_pair_equivalence ind.symm ind (sigma_finite_independence_unique h_indep_4 prob_indep_bound) (sigma_finite_independence_unique prob_indep_bound h_indep_4))
  have hXY : loc_rename g X = Y := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), ?_⟩
  rw [sigma_alg_disjoint_decomposition hd.symm, tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_2, Finset.union_comm J I, multi_poly_index_map.perm_moves_index_set.2, ← is_iff_ker_eq_independent_family_measure_2.1 hX, ← rename_ker_eq_move, hXY,
    is_iff_ker_eq_independent_family_measure_2.1 hY, ← sigma_alg_disjoint_decomposition hd]

theorem exists_measure_preserving_map_blocks [Fintype Γ] {B B' : partition_block} {X Y : product_finite_type → Γ} (hX : B.Is X) (hY : B'.Is Y) (prob_indep_bound : proper_analytic_action_data X)
    (h_indep_4 : proper_analytic_action_data Y) : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_rename g Y = X ∧ (B'.move g).val_compatibility = B.val_compatibility := by
  have : Nonempty Γ := ⟨X 0⟩
  obtain ⟨E, J, hd, sub_zero_one, hE⟩ := exists_disjoint_surjective_is Γ (B.I ∪ B'.I)
  rw [Finset.disjoint_union_left] at hd
  obtain ⟨g, hg, cg⟩ := exists_measure_preserving_map_disjoint hd.1 (move_inverse_gives_base B ▸ is_invariant_under_move hX B.g⁻¹) hE (prob_indep_bound.loc_rename _) sub_zero_one
  obtain ⟨k, hk, pair_eliminate⟩ := exists_measure_preserving_map_disjoint hd.2.symm hE (move_inverse_gives_base B' ▸ is_invariant_under_move hY B'.g⁻¹) sub_zero_one (h_indep_4.loc_rename _)
  refine ⟨B.g * (g * (k * B'.g⁻¹)), ?_, ?_⟩
  · rw [rename_mul, rename_mul, rename_mul, hk, hg, rename_inv]
  · change tree_node_tree_pullback_submodule.move B.g.1 (tree_node_tree_pullback_submodule.move g.1 (tree_node_tree_pullback_submodule.move k.1 (B'.move B'.g⁻¹).val_compatibility)) = _
    rw [move_inverse_gives_base]
    exact congrArg (tree_node_tree_pullback_submodule.move B.g.1) ((congrArg (tree_node_tree_pullback_submodule.move g.1) pair_eliminate).trans cg)

theorem complement_of_union (I J : Finset pair_index_type_entropy_decomposition_determinant) : submodule_family_from_aux (I ∪ J) = submodule_family_from_aux I ⊓ submodule_family_from_aux J :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, theta_non_degenerate.agrees_on_finset_iff, Finset.forall_mem_union]
end independent_family_measure

theorem Indep.indep_exists_block {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') : ∃ B : partition_block, B.kernel_refines_block_move Z ∧ B.is_compatible_with Z' := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨k, J, hd, left_kernel_of_one_minus_eps⟩ := independent_family_measure.local_dependency_renaming h.2.1 I
  have ind := indep_of_disjoint_supports_probabilistic_independence_bounds hI left_kernel_of_one_minus_eps hd
  obtain ⟨g, hg, hg'⟩ := independent_family_measure.congruence_pair_local (ind.1.computable_pair_computable_function_closure_5_2 ind.2.1) (h.1.computable_pair_computable_function_closure_5_2 h.2.1)
    (independent_family_measure.independent_pair_equivalence ind h (fun _ => rfl) (independent_family_measure.local_transform_preserves_independence h.2.1 k))
  have on : (partition_block.identity_basis I).kernel_refines_block_move Z := depends_on_iff_ker_containment.1 hI
  exact ⟨(partition_block.identity_basis I).move g, hg ▸ independent_family_measure.invariant_under_move_independent_family_measure_2 on g, hg' ▸ independent_family_measure.invariant_under_move_independent_family_measure_3 (independent_family_measure.depends_on_implies_measurable hd left_kernel_of_one_minus_eps) g⟩

theorem proper_analytic_action_data.indep_exists_block [Fintype Γ] {E : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : proper_analytic_action_data E) (h : Indep E Z) :
    ∃ B : partition_block, B.Is E ∧ B.is_compatible_with Z := by
  have : Nonempty Γ := ⟨E 0⟩
  obtain ⟨I, hI⟩ := h.2.1
  obtain ⟨E₀, J, hd, u₀, left_kernel_of_one_minus_eps⟩ := exists_disjoint_surjective_is Γ I
  have ind := indep_of_disjoint_supports_probabilistic_independence_bounds (independent_family_measure.is_implies_depends_on_independent_family_measure_2 left_kernel_of_one_minus_eps) hI hd.symm
  obtain ⟨g, hg, hg'⟩ := independent_family_measure.congruence_pair_local (ind.1.computable_pair_computable_function_closure_5_2 ind.2.1) (h.1.computable_pair_computable_function_closure_5_2 h.2.1)
    (independent_family_measure.independent_pair_equivalence ind h (independent_family_measure.sigma_finite_independence_unique u₀ hE) fun _ => rfl)
  exact ⟨(partition_block.identity_basis J).move g, hg ▸ independent_family_measure.is_invariant_under_move left_kernel_of_one_minus_eps g, hg' ▸ independent_family_measure.invariant_under_move_independent_family_measure_3 (independent_family_measure.depends_on_implies_measurable hd.symm hI) g⟩

theorem partition_block.exists_of_x [Fintype Γ] [Fintype Δ] {B : partition_block} {E : product_finite_type → Γ} {E' : product_finite_type → Δ} (h : B.Is (computable_pair_computable_function_closure_5_2 E E'))
    (hu : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) : ∃ B₁ B₂, B.matrix_split_data B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  have : Nonempty Γ := ⟨E 0⟩
  have : Nonempty Δ := ⟨E' 0⟩
  obtain ⟨Y, J, -, h_indep_4, hY⟩ := exists_disjoint_surjective_is Γ ∅
  obtain ⟨Y', J', hd, h_disjoint_surj, hY'⟩ := exists_disjoint_surjective_is Δ J
  have h_is_shifted : (partition_block.identity_basis (J ∪ J')).Is (computable_pair_computable_function_closure_5_2 Y Y') := by
    rw [independent_family_measure.is_iff_ker_eq_independent_family_measure_2, independent_family_measure.complement_of_union, ← independent_family_measure.is_iff_ker_eq_independent_family_measure_2.1 hY, ← independent_family_measure.is_iff_ker_eq_independent_family_measure_2.1 hY']
    exact Setoid.ext fun _ _ => Prod.ext_iff
  obtain ⟨g, hg, val_compatibility⟩ := independent_family_measure.exists_measure_preserving_map_blocks h h_is_shifted hu
    (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h_indep_4, h_disjoint_surj, indep_of_disjoint_supports_probabilistic_independence_bounds (independent_family_measure.is_implies_depends_on_independent_family_measure_2 hY) (independent_family_measure.is_implies_depends_on_independent_family_measure_2 hY') hd⟩)
  have e : loc_rename g Y = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have e' : loc_rename g Y' = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  exact ⟨⟨g, J⟩, ⟨g, J'⟩, ⟨g, J, J', hd, rfl, rfl, rfl, rfl, h.symm.trans (hg ▸ independent_family_measure.is_invariant_under_move h_is_shifted g), val_compatibility.symm⟩,
    e ▸ independent_family_measure.is_invariant_under_move hY g, e' ▸ independent_family_measure.is_invariant_under_move hY' g⟩

theorem partition_block.Is.implies_loc {B : partition_block} {Z : product_finite_type → Γ} (h : B.Is Z) : Loc Z :=
  ((independent_family_measure.reindex_is_local B.I).loc_rename B.g).pair_is_dependent fun _ _ e => Eq.ge h e

theorem specific_block_is_configuration {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : (partition_block.identity_basis {valuation_subring_not_mem_iff q l}).Is (coeff_in_W_of_sum_mem q l) := by
  have lt : ∀ ω : product_finite_type, (ω (valuation_subring_not_mem_iff q l) : ℕ) < q := fun ω => (ω (valuation_subring_not_mem_iff q l)).2.trans_eq (Nat.sub_add_cancel hq)
  refine independent_family_measure.is_iff_ker_eq_independent_family_measure_2.2 (Setoid.ext fun ω ω' => ?_)
  rw [theta_non_degenerate.agrees_on_finset_iff, Setoid.ker_def, coeff_in_W_of_sum_mem, coeff_in_W_of_sum_mem, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω),
    Nat.mod_eq_of_lt (lt ω'), Fin.val_inj]
  simp

theorem well_behaved_via_embedding {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    proper_analytic_action_data fun ω α => coeff_in_W_of_sum_mem q (i α) ω :=
  indep_pi_family_iff.2 ⟨fun _ => independent_family_measure.is_and_card_implies_surjective_independent_family_measure_2 (specific_block_is_configuration hq _) ((independent_family_measure.singleton_construction_card_eq_q hq _).trans (ZMod.card q).symm),
    independent_family_measure.independent_families_are_independent (fun α => independent_family_measure.is_implies_depends_on_independent_family_measure_2 (specific_block_is_configuration hq (i α))) fun _ _ ne =>
      Finset.disjoint_singleton.2 fun e => ne (i.injective (congrArg Prod.snd e))⟩

theorem partition_block.exists_represents_zero_val {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] {B : partition_block}
    {E : σ → product_finite_type → ZMod q} (hB : B.Is fun ω α => E α ω) (hE : proper_analytic_action_data fun ω α => E α ω) (i : σ ↪ ℕ) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, (∀ α, loc_rename g (coeff_in_W_of_sum_mem q (i α)) = E α) ∧
      (partition_block.mk g (Finset.univ.image fun α => valuation_subring_not_mem_iff q (i α))).val_compatibility = B.val_compatibility := by
  have names : (partition_block.identity_basis (Finset.univ.image fun α => valuation_subring_not_mem_iff q (i α))).Is fun ω α => coeff_in_W_of_sum_mem q (i α) ω := by
    refine independent_family_measure.is_iff_ker_eq_independent_family_measure_2.2 (Setoid.ext fun ω ω' => ?_)
    rw [theta_non_degenerate.agrees_on_finset_iff, Finset.forall_mem_image, Setoid.ker_def, funext_iff]
    refine forall_congr' fun α => ?_
    have := Setoid.ext_iff.1 (independent_family_measure.is_iff_ker_eq_independent_family_measure_2.1 (specific_block_is_configuration hq (i α))) ω ω'
    rw [theta_non_degenerate.agrees_on_finset_iff] at this
    simpa using this
  obtain ⟨g, hg, val_compatibility⟩ := independent_family_measure.exists_measure_preserving_map_blocks hB names hE (well_behaved_via_embedding hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, val_compatibility⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
