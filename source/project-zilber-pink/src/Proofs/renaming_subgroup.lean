module
public import Proofs.size_index_type_instances
import Proofs.family_renaming_embedding
import Proofs.involutive_renaming_permutation

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false

section valuation_linear_combination_transcendence
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N]

theorem Renaming.mono {g : Equiv.Perm (coordinate_function_space N)} {I I' : Finset N} (h : Renaming g I) (le : I ⊆ I') :
    Renaming g I' := nonzero_eval_subtype.renaming_superset h le
theorem Renaming.mul {g h : Equiv.Perm (coordinate_function_space N)} {I : Finset N} (hg : Renaming g I) (hh : Renaming h I) :
    Renaming (g * h) I :=
  ⟨fun ω => (identity_lift_in_equivalence_class I).trans (hg.1 (h ω)) (hh.1 ω), fun _ _ e => hg.2 _ _ (hh.2 _ _ e)⟩
theorem Renaming.action_preserves_membership {g : Equiv.Perm (coordinate_function_space N)} {I : Finset N} (hg : Renaming g I) : Renaming g⁻¹ I :=
  renaming_permutation_actions.rename_symm_is_renaming hg
theorem Renaming.one_2 (I : Finset N) : Renaming (1 : Equiv.Perm (coordinate_function_space N)) I :=
  ⟨fun ω => (identity_lift_in_equivalence_class I).refl' ω, fun _ _ e => e⟩
theorem is_renaming_perm.mul {g h : Equiv.Perm (coordinate_function_space N)} (hg : is_renaming_perm g) (hh : is_renaming_perm h) :
    is_renaming_perm (g * h) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hh
  exact ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (left_kernel_of_one_minus_eps.mono Finset.subset_union_right)⟩

def renaming_subgroup (I : Finset N) : Subgroup (Equiv.Perm (coordinate_function_space N)) where
  carrier := {g | Renaming g I}
  mul_mem' := Renaming.mul
  one_mem' := Renaming.one_2 I
  inv_mem' := Renaming.action_preserves_membership

def exists_renaming_subgroup (N : Type) [class_with_size_at_least_two N] [DecidableEq N] : Subgroup (Equiv.Perm (coordinate_function_space N)) where
  carrier := {g | is_renaming_perm g}
  mul_mem' := is_renaming_perm.mul
  one_mem' := ⟨∅, Renaming.one_2 ∅⟩
  inv_mem' := fun ⟨I, h⟩ => ⟨I, h.action_preserves_membership⟩

theorem renaming_set_finite (I : Finset N) : Finite (renaming_subgroup I) :=
  Finite.of_injective (fun g : renaming_subgroup I => renaming_permutation_actions.renaming_atom_equiv (g.2 : Renaming g.1 I))
    fun a b h => Subtype.ext (renaming_permutation_actions.rename_map_determines_renaming a.2 b.2 (congrArg DFunLike.coe h))
theorem exists_renaming_subgroup.subgroup_closure_finite (s : Finset (exists_renaming_subgroup N)) : Finite (Subgroup.closure (s : Set (exists_renaming_subgroup N))) := by
  choose J left_kernel_of_one_minus_eps using fun g : exists_renaming_subgroup N => (g.2 : ∃ I : Finset N, Renaming g.1 I)
  let H : Subgroup (exists_renaming_subgroup N) := (renaming_subgroup (s.biUnion J)).comap (exists_renaming_subgroup N).subtype
  have hle : Subgroup.closure (s : Set (exists_renaming_subgroup N)) ≤ H :=
    (Subgroup.closure_le H).2 fun g hg => (left_kernel_of_one_minus_eps g).mono (Finset.subset_biUnion_of_mem J hg)
  have : Finite H := @Finite.of_injective _ _ (renaming_set_finite _) (fun g : H => (⟨g.1.1, g.2⟩ : renaming_subgroup (s.biUnion J)))
    fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : renaming_subgroup (s.biUnion J) => x.1) h))
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
theorem frame_sum_equiv_move (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (class_with_size_at_least_two.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m => ω m) n :=
  ⟨renaming_permutation_actions.renaming_ordinal_equiv I e, renaming_permutation_actions.perm_induced_renaming e, fun ω n => congrFun (renaming_permutation_actions.perm_rename_extract e ω) n⟩

theorem tree_node_tree_pullback_submodule.move_identity (Y : tree_node_tree_pullback_submodule N) : Y.move 1 = Y := Setoid.ext fun _ _ => Iff.rfl
theorem tree_node_tree_pullback_submodule.move_mul (g h : Equiv.Perm (coordinate_function_space N)) (Y : tree_node_tree_pullback_submodule N) : Y.move (g * h) = (Y.move h).move g :=
  Setoid.ext fun _ _ => Iff.rfl
theorem tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_3 (g : Equiv.Perm (coordinate_function_space N)) (Y Y' : tree_node_tree_pullback_submodule N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g :=
  (nonzero_eval_subtype.move_order_equiv g).map_inf Y Y'
theorem tree_node_tree_pullback_submodule.move_sup_distributes (g : Equiv.Perm (coordinate_function_space N)) (Y Y' : tree_node_tree_pullback_submodule N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (nonzero_eval_subtype.move_order_equiv g).map_sup Y Y'
theorem tree_node_tree_pullback_submodule.move_le_iff_le (g : Equiv.Perm (coordinate_function_space N)) {Y Y' : tree_node_tree_pullback_submodule N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (nonzero_eval_subtype.move_order_equiv g).le_iff_le
theorem Renaming.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2 {g : Equiv.Perm (coordinate_function_space N)} {I : Finset N} (h : Renaming g I) :
    (submodule_family_from_aux I).move g = submodule_family_from_aux I ∧ (identity_lift_in_equivalence_class I).move g = identity_lift_in_equivalence_class I :=
  ⟨nonzero_eval_subtype.renaming_fixes_agree_on h (renaming_permutation_actions.rename_symm_is_renaming h), nonzero_eval_subtype.renaming_fixes_agree_outside_index_renaming_agreement (renaming_permutation_actions.rename_symm_is_renaming h)⟩
theorem Renaming.move_fixes_disjoint_support {g : Equiv.Perm (coordinate_function_space N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I') : Y.move g = Y := by
  have k : ∀ a, Y (g.symm a) a := fun a => hY (renaming_permutation_actions.disjoint_update_order hd ((renaming_permutation_actions.rename_symm_is_renaming h).1 a))
  exact Setoid.ext fun a b => ⟨fun e => Y.trans (Y.symm (k a)) (Y.trans e (k b)),
    fun e => Y.trans (k a) (Y.trans e (Y.symm (k b)))⟩
theorem Renaming.renaming_preserves_measure {g : Equiv.Perm (coordinate_function_space N)} {I : Finset N} (h : Renaming g I) {Y : tree_node_tree_pullback_submodule N}
    (hY : Y.is_pull_family I) : (Y.move g).is_pull_family I ∧ matrix_eq_entrywise I (Y.move g) = matrix_eq_entrywise I Y :=
  ⟨fun a b e => hY ((renaming_permutation_actions.rename_symm_is_renaming h).2 a b e), renaming_permutation_actions.renaming_preserves_measure h hY⟩
theorem path_x.move_identity (x : path_x N) : x.move 1 = x := funext fun t => tree_node_tree_pullback_submodule.move_identity (x t)
theorem path_x.move_mul (g h : Equiv.Perm (coordinate_function_space N)) (x : path_x N) : x.move (g * h) = (x.move h).move g :=
  funext fun t => tree_node_tree_pullback_submodule.move_mul g h (x t)

open Classical in
def fiber_count_entropy_decomposition_determinant {α : Type} (I : Finset N) (f : coordinate_function_space N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (class_with_size_at_least_two.size (n : N)) => f (extend_2 I b) = a).card
theorem equiv_basis_exists {α : Type} (I : Finset N) (f f' : coordinate_function_space N → α) (hf : tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker f) I)
    (hf' : tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker f') I) (h : ∀ a, fiber_count_entropy_decomposition_determinant I f a = fiber_count_entropy_decomposition_determinant I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  unfold fiber_count_entropy_decomposition_determinant at h
  obtain ⟨e, he⟩ := renaming_permutation_actions.fiber_card_permutation_existence (fun b => f (extend_2 I b)) (fun b => f' (extend_2 I b))
    fun a => by convert h a
  refine ⟨renaming_permutation_actions.renaming_ordinal_equiv I e, renaming_permutation_actions.perm_induced_renaming e, fun ω => ?_⟩
  have h₁ : submodule_family_from_aux I (renaming_permutation_actions.renaming_ordinal_equiv I e ω) (extend_2 I (e (renaming_permutation_actions.injective_reindex I ω))) :=
    renaming_permutation_actions.equiv_iff_same_projection.2 (by rw [renaming_permutation_actions.perm_rename_extract, renaming_permutation_actions.embed_extract])
  exact (hf' h₁).trans ((he _).trans (hf (renaming_permutation_actions.embed_extract_roundtrip ω)))
theorem size_preserving_perm_gives_renaming (σ : Equiv.Perm N) (hσ : ∀ n, class_with_size_at_least_two.size (σ n) = class_with_size_at_least_two.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (submodule_family_from_aux I).move g = submodule_family_from_aux (I.image σ) ∧ (identity_lift_in_equivalence_class I).move g = identity_lift_in_equivalence_class (I.image σ) :=
  ⟨renaming_permutation_actions.perm_action_on_bounded_functions σ hσ, renaming_permutation_actions.identity_outside_finset_is_renaming hσ hS, renaming_permutation_actions.perm_action_eval_at_sigma hσ,
    fun I => ⟨renaming_permutation_actions.move_image_finset_renaming hσ I, renaming_permutation_actions.move_image_finset_alt hσ I⟩⟩
end valuation_linear_combination_transcendence

theorem predicate_mul_composition (Z : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) {g h : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans (hg (h.1 ω)) (hh ω)
theorem unit_inverse_in_set (Z : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) {g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  have k := hg (g.1.symm ω)
  rw [Equiv.apply_symm_apply] at k
  exact Z.symm k
def lift_matrix_invariance (Z : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) : Subgroup (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => predicate_mul_composition Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => unit_inverse_in_set Z hg

theorem v_exists_g_symmetry (J A : Finset pair_index_type_entropy_decomposition_determinant) : ∃ σ : Equiv.Perm pair_index_type_entropy_decomposition_determinant, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := renaming_permutation_actions.v_exists_g_symmetry J A

def pair_index_type_entropy_decomposition_determinant.pair_shift (c : ℕ) (n : pair_index_type_entropy_decomposition_determinant) : pair_index_type_entropy_decomposition_determinant := (n.1, Nat.pair c n.2)
theorem pair_index_type_entropy_decomposition_determinant.bool_inj_injective {c c' : ℕ} {n n' : pair_index_type_entropy_decomposition_determinant} (h : pair_index_type_entropy_decomposition_determinant.pair_shift c n = pair_index_type_entropy_decomposition_determinant.pair_shift c' n') : c = c' ∧ n = n' := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact ⟨(Nat.pair_eq_pair.1 h₂).1, Prod.ext h₁ (Nat.pair_eq_pair.1 h₂).2⟩
def pair_index_type_entropy_decomposition_determinant.lift_zmod_equidistribution_approximation (c : ℕ) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) : coordinate_function_space pair_index_type_entropy_decomposition_determinant := fun n => ω (pair_index_type_entropy_decomposition_determinant.pair_shift c n)
def pair_index_type_entropy_decomposition_determinant.kernel_at_c (c : ℕ) : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant := Setoid.ker fun (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : {n // ∀ m, pair_index_type_entropy_decomposition_determinant.pair_shift c m ≠ n}) => ω n
def path_x.support_image (c : ℕ) (x : path_x pair_index_type_entropy_decomposition_determinant) : path_x pair_index_type_entropy_decomposition_determinant := fun t =>
  if t ≤ 0 then Setoid.comap (pair_index_type_entropy_decomposition_determinant.lift_zmod_equidistribution_approximation c) (x t) ⊓ pair_index_type_entropy_decomposition_determinant.kernel_at_c c else Setoid.comap (pair_index_type_entropy_decomposition_determinant.lift_zmod_equidistribution_approximation c) (x t)

private theorem comap_finset_image_identity (c : ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) :
    Setoid.comap (pair_index_type_entropy_decomposition_determinant.lift_zmod_equidistribution_approximation c) (identity_lift_in_equivalence_class I) ⊓ pair_index_type_entropy_decomposition_determinant.kernel_at_c c = identity_lift_in_equivalence_class (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) := by
  ext a b
  refine ⟨fun ⟨h₁, h₂⟩ => nonzero_eval_subtype.mask_eq_zero_iff.2 fun m hm => ?_, fun h => ⟨nonzero_eval_subtype.mask_eq_zero_iff.2 fun n hn => ?_, ?_⟩⟩
  · rcases em (∃ n, pair_index_type_entropy_decomposition_determinant.pair_shift c n = m) with ⟨n, rfl⟩ | hc
    · exact nonzero_eval_subtype.mask_eq_zero_iff.1 h₁ n fun hn => hm (Finset.mem_image_of_mem _ hn)
    · exact congrFun h₂ ⟨m, fun n e => hc ⟨n, e⟩⟩
  · refine nonzero_eval_subtype.mask_eq_zero_iff.1 h _ fun hm => ?_
    obtain ⟨_, hn', e⟩ := Finset.mem_image.1 hm
    exact hn ((pair_index_type_entropy_decomposition_determinant.bool_inj_injective e).2 ▸ hn')
  · exact funext fun m => nonzero_eval_subtype.mask_eq_zero_iff.1 h m.1 fun hm => by
      obtain ⟨n, -, e⟩ := Finset.mem_image.1 hm
      exact m.2 n e

theorem exists_move_matching_shifted_image (c : ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) : ∃ g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant,
    (submodule_family_from_aux I).move g.1 = submodule_family_from_aux (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) ∧ (identity_lift_in_equivalence_class I).move g.1 = identity_lift_in_equivalence_class (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) ∧
      ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path I → x.support_image c = x.move g.1 := by
  obtain ⟨σ, S, h_growth_3, h_cov_result, h_sigma_in_s⟩ := renaming_permutation_actions.exists_extension_inj_on_finset I (pair_index_type_entropy_decomposition_determinant.pair_shift c)
    (fun a _ b _ e => (pair_index_type_entropy_decomposition_determinant.bool_inj_injective e).2) fun _ _ => rfl
  have hσ : ∀ n, class_with_size_at_least_two.size (σ n) = class_with_size_at_least_two.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [h_growth_3]
  obtain ⟨g, hg, h_succ_embedding, h_sum_bound_8⟩ := size_preserving_perm_gives_renaming σ hσ S h_sigma_in_s
  have hasFDeriv_im_of_hasDerivAt : I.image σ = I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c) := Finset.image_congr fun n hn => h_cov_result n hn
  obtain ⟨h_move_eq_2, hoff⟩ := h_sum_bound_8 I
  rw [hasFDeriv_im_of_hasDerivAt] at h_move_eq_2 hoff
  have key : ∀ a, submodule_family_from_aux I (g.symm a) (pair_index_type_entropy_decomposition_determinant.lift_zmod_equidistribution_approximation c a) := fun a => nonzero_eval_subtype.agree_on_set_iff.2 fun n hn => Fin.ext <| by
    have k := h_succ_embedding (g.symm a) n
    rw [Equiv.apply_symm_apply, h_cov_result n hn] at k
    exact k.symm
  have sigma_property : ∀ R : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant, R.is_pull_family I → Setoid.comap (pair_index_type_entropy_decomposition_determinant.lift_zmod_equidistribution_approximation c) R = R.move g := fun R hR =>
    Setoid.ext fun a b => (renaming_permutation_actions.boundary_relation_iff hR (key a) (key b)).symm
  refine ⟨⟨g, S, hg⟩, h_move_eq_2, hoff, fun x hx => funext fun t => ?_⟩
  show (if t ≤ 0 then _ else _) = tree_node_tree_pullback_submodule.move g (x t)
  split_ifs with ht
  · have hR : (x.mv_coeff_divisibility I t).is_pull_family I := show submodule_family_from_aux I ≤ x t ⊔ submodule_family_from_aux I from le_sup_right
    have hc : ∀ A B : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant, Setoid.comap (pair_index_type_entropy_decomposition_determinant.lift_zmod_equidistribution_approximation c) (A ⊓ B) =
        Setoid.comap (pair_index_type_entropy_decomposition_determinant.lift_zmod_equidistribution_approximation c) A ⊓ Setoid.comap (pair_index_type_entropy_decomposition_determinant.lift_zmod_equidistribution_approximation c) B := fun _ _ => Setoid.ext fun _ _ => Iff.rfl
    rw [hx.neg t ht, tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_3, hoff, hc, inf_assoc, comap_finset_image_identity, sigma_property _ hR]
  · exact sigma_property _ (hx.pos t (lt_of_not_ge ht))
end entropy_decomposition_determinant
