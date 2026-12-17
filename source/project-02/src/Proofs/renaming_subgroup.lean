module

public import Proofs.size_index_type_instances
import Proofs.family_restriction_projection
import Proofs.transposition_swap_involution

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false

section not_algebraically_independent_wrt_bound
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N]

theorem Renaming.mono {g : Equiv.Perm (coordinate_function_space N)} {I I' : Finset N} (h : Renaming g I) (le : I ⊆ I') :
    Renaming g I' := nonzero_eval_subtype.renaming_subset_extension h le
theorem Renaming.mul {g h : Equiv.Perm (coordinate_function_space N)} {I : Finset N} (hg : Renaming g I) (hh : Renaming h I) :
    Renaming (g * h) I :=
  ⟨fun ω => (sqrt_2 I).trans (hg.1 (h ω)) (hh.1 ω), fun _ _ e => hg.2 _ _ (hh.2 _ _ e)⟩
theorem Renaming.one_inv_x {g : Equiv.Perm (coordinate_function_space N)} {I : Finset N} (hg : Renaming g I) : Renaming g⁻¹ I :=
  renaming_permutation_actions.renaming_symm_is_renaming hg
theorem Renaming.multiset_nil (I : Finset N) : Renaming (1 : Equiv.Perm (coordinate_function_space N)) I :=
  ⟨fun _ => (sqrt_2 I).refl' _, fun _ _ h => h⟩
theorem is_renaming_perm.mul {g h : Equiv.Perm (coordinate_function_space N)} (hg : is_renaming_perm g) (hh : is_renaming_perm h) :
    is_renaming_perm (g * h) :=
  let ⟨I, hI⟩ := hg
  let ⟨J, left_kernel_of_one_minus_eps⟩ := hh
  ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (left_kernel_of_one_minus_eps.mono Finset.subset_union_right)⟩

def renaming_subgroup (I : Finset N) : Subgroup (Equiv.Perm (coordinate_function_space N)) where
  carrier := {g | Renaming g I}
  mul_mem' := Renaming.mul
  one_mem' := Renaming.multiset_nil I
  inv_mem' := Renaming.one_inv_x

def exists_renaming_subgroup (N : Type) [class_with_size_at_least_two N] [DecidableEq N] : Subgroup (Equiv.Perm (coordinate_function_space N)) where
  carrier := {g | is_renaming_perm g}
  mul_mem' := is_renaming_perm.mul
  one_mem' := ⟨∅, Renaming.multiset_nil ∅⟩
  inv_mem' := fun ⟨I, h⟩ => ⟨I, h.one_inv_x⟩

theorem renaming_subgroup_finite_entropy_decomposition_determinant (I : Finset N) : Finite (renaming_subgroup I) :=
  Finite.of_injective (fun g : renaming_subgroup I => renaming_permutation_actions.renaming_atom_action I g.1) fun g g' e =>
    Subtype.ext (renaming_permutation_actions.renaming_unique_from_atom_action g.2 g'.2 e)
theorem exists_renaming_subgroup.exists_renaming_closure_finite (s : Finset (exists_renaming_subgroup N)) : Finite (Subgroup.closure (s : Set (exists_renaming_subgroup N))) := by
  choose I hI using fun g : exists_renaming_subgroup N => (g.2 : is_renaming_perm g.1)
  have le : Subgroup.closure (s : Set (exists_renaming_subgroup N)) ≤ (renaming_subgroup (s.sup I)).subgroupOf (exists_renaming_subgroup N) :=
    (Subgroup.closure_le _).2 fun g hg => (hI g).mono (Finset.le_sup (f := I) hg)
  have := renaming_subgroup_finite_entropy_decomposition_determinant (s.sup I)
  exact Finite.of_injective (fun g : Subgroup.closure (s : Set (exists_renaming_subgroup N)) => (⟨g.1.1, le g.2⟩ : renaming_subgroup (s.sup I)))
    fun g g' e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
theorem renaming_exists_move (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (class_with_size_at_least_two.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m => ω m) n :=
  ⟨renaming_permutation_actions.renaming_ordinal_equiv I e, renaming_permutation_actions.perm_induces_renaming e, fun ω n => congrFun (renaming_permutation_actions.perm_action_commutes_with_eval e ω) n⟩

theorem tree_node_tree_pullback_submodule.move_one_eq_id_alt (Y : tree_node_tree_pullback_submodule N) : Y.move 1 = Y := rfl
theorem tree_node_tree_pullback_submodule.move_mul (g h : Equiv.Perm (coordinate_function_space N)) (Y : tree_node_tree_pullback_submodule N) : Y.move (g * h) = (Y.move h).move g := rfl
theorem tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_2 (g : Equiv.Perm (coordinate_function_space N)) (Y Y' : tree_node_tree_pullback_submodule N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g := rfl
theorem tree_node_tree_pullback_submodule.move_sup_distributes (g : Equiv.Perm (coordinate_function_space N)) (Y Y' : tree_node_tree_pullback_submodule N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (nonzero_eval_subtype.move_order_equiv g).map_sup Y Y'
theorem tree_node_tree_pullback_submodule.move_le_iff_le (g : Equiv.Perm (coordinate_function_space N)) {Y Y' : tree_node_tree_pullback_submodule N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (nonzero_eval_subtype.move_order_equiv g).le_iff_le
theorem Renaming.perm_moves_index_set {g : Equiv.Perm (coordinate_function_space N)} {I : Finset N} (h : Renaming g I) :
    (submodule_family_from_aux I).move g = submodule_family_from_aux I ∧ (sqrt_2 I).move g = sqrt_2 I :=
  ⟨nonzero_eval_subtype.move_fixes_agree_on h h.one_inv_x, nonzero_eval_subtype.rename_eval_eq_self h.one_inv_x⟩
theorem Renaming.move_disjoint_support_trivial {g : Equiv.Perm (coordinate_function_space N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I') : Y.move g = Y := by
  ext a b
  exact renaming_permutation_actions.fixes_congr_of_eq_data hY (renaming_permutation_actions.disjoint_update_order hd (h.one_inv_x.1 a)) (renaming_permutation_actions.disjoint_update_order hd (h.one_inv_x.1 b))
theorem Renaming.move_preserves_measure {g : Equiv.Perm (coordinate_function_space N)} {I : Finset N} (h : Renaming g I) {Y : tree_node_tree_pullback_submodule N}
    (hY : Y.is_pull_family I) : (Y.move g).is_pull_family I ∧ transition_coefficient_transition_coefficients I (Y.move g) = transition_coefficient_transition_coefficients I Y :=
  ⟨h.perm_moves_index_set.1.ge.trans ((tree_node_tree_pullback_submodule.move_le_iff_le g).2 hY), renaming_permutation_actions.move_preserves_measure h hY⟩
theorem path_2.move_one_eq_id_alt (x : path_2 N) : x.move 1 = x := rfl
theorem path_2.move_mul (g h : Equiv.Perm (coordinate_function_space N)) (x : path_2 N) : x.move (g * h) = (x.move h).move g := rfl

open Classical in
def fiber_count_entropy_decomposition_determinant {α : Type} (I : Finset N) (f : coordinate_function_space N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (class_with_size_at_least_two.size (n : N)) => f (cast_succ_2 I b) = a).card
theorem derivation_conjugation_existence {α : Type} (I : Finset N) (f f' : coordinate_function_space N → α) (hf : tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker f) I)
    (hf' : tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker f') I) (h : ∀ a, fiber_count_entropy_decomposition_determinant I f a = fiber_count_entropy_decomposition_determinant I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  obtain ⟨e, he⟩ := renaming_permutation_actions.fiber_card_permutation_exists (fun b => f (cast_succ_2 I b)) (fun b => f' (cast_succ_2 I b)) h
  refine ⟨renaming_permutation_actions.renaming_ordinal_equiv I e, renaming_permutation_actions.perm_induces_renaming e, fun ω => ?_⟩
  have h₁ : f' (cast_succ_2 I (renaming_permutation_actions.restrict_embedding_to_smaller_subalgebra I (renaming_permutation_actions.renaming_ordinal_equiv I e ω))) = f' (renaming_permutation_actions.renaming_ordinal_equiv I e ω) :=
    hf' (renaming_permutation_actions.lift_proj_related_to_omega _)
  have h₂ : f (cast_succ_2 I (renaming_permutation_actions.restrict_embedding_to_smaller_subalgebra I ω)) = f ω := hf (renaming_permutation_actions.lift_proj_related_to_omega _)
  rw [← h₁, renaming_permutation_actions.perm_action_commutes_with_eval, he, h₂]
theorem size_preserving_perm_gives_renaming (σ : Equiv.Perm N) (hσ : ∀ n, class_with_size_at_least_two.size (σ n) = class_with_size_at_least_two.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (submodule_family_from_aux I).move g = submodule_family_from_aux (I.image σ) ∧ (sqrt_2 I).move g = sqrt_2 (I.image σ) :=
  ⟨renaming_permutation_actions.perm_action_on_bounded_functions σ hσ, renaming_permutation_actions.perm_action_is_renaming hσ hS, renaming_permutation_actions.perm_action_eval_at_sigma hσ,
    fun I => ⟨renaming_permutation_actions.move_commutes_with_image_renaming_permutation_actions_2 hσ I, renaming_permutation_actions.move_commutes_with_image_renaming_permutation_actions_3 hσ I⟩⟩
end not_algebraically_independent_wrt_bound

theorem pred_composition_mul (Z : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) {g h : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans' (hg _) (hh ω)
theorem stab_of_U_inv (Z : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) {g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  simpa using Z.symm' (hg (g.1⁻¹ ω))
def stab_u (Z : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) : Subgroup (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => pred_composition_mul Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => stab_of_U_inv Z hg

theorem exists_perm_disjoint_image (J A : Finset pair_index_type_entropy_decomposition_determinant) : ∃ σ : Equiv.Perm pair_index_type_entropy_decomposition_determinant, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := renaming_permutation_actions.exists_perm_disjoint_image J A

def pair_index_type_entropy_decomposition_determinant.pair_shift (c : ℕ) (n : pair_index_type_entropy_decomposition_determinant) : pair_index_type_entropy_decomposition_determinant := (n.1, Nat.pair c n.2)
theorem pair_index_type_entropy_decomposition_determinant.pair_shift_injective {c c' : ℕ} {n n' : pair_index_type_entropy_decomposition_determinant} (h : pair_index_type_entropy_decomposition_determinant.pair_shift c n = pair_index_type_entropy_decomposition_determinant.pair_shift c' n') : c = c' ∧ n = n' := by
  obtain ⟨hc, h₂⟩ := Nat.pair_eq_pair.1 (congrArg Prod.snd h :)
  exact ⟨hc, Prod.ext (congrArg Prod.fst h :) h₂⟩
def pair_index_type_entropy_decomposition_determinant.residue_map_abbrev (c : ℕ) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) : coordinate_function_space pair_index_type_entropy_decomposition_determinant := fun n => ω (pair_index_type_entropy_decomposition_determinant.pair_shift c n)
def pair_index_type_entropy_decomposition_determinant.kernel_at_c (c : ℕ) : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant := Setoid.ker fun (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : {n // ∀ m, pair_index_type_entropy_decomposition_determinant.pair_shift c m ≠ n}) => ω n
def path_2.indicator_embed (c : ℕ) (x : path_2 pair_index_type_entropy_decomposition_determinant) : path_2 pair_index_type_entropy_decomposition_determinant := fun t =>
  if t ≤ 0 then Setoid.comap (pair_index_type_entropy_decomposition_determinant.residue_map_abbrev c) (x t) ⊓ pair_index_type_entropy_decomposition_determinant.kernel_at_c c else Setoid.comap (pair_index_type_entropy_decomposition_determinant.residue_map_abbrev c) (x t)
private theorem comap_kernel_eq_image (c : ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) :
    Setoid.comap (pair_index_type_entropy_decomposition_determinant.residue_map_abbrev c) (sqrt_2 I) ⊓ pair_index_type_entropy_decomposition_determinant.kernel_at_c c = sqrt_2 (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) := by
  ext a b
  constructor
  · rintro ⟨h₁, h₂⟩
    refine nonzero_eval_subtype.agree_off_iff.2 fun n hn => ?_
    by_cases copy : ∃ m, pair_index_type_entropy_decomposition_determinant.pair_shift c m = n
    · obtain ⟨m, rfl⟩ := copy
      exact nonzero_eval_subtype.agree_off_iff.1 h₁ m fun hm => hn (Finset.mem_image_of_mem _ hm)
    · exact congrFun h₂ ⟨n, fun m hm => copy ⟨m, hm⟩⟩
  · intro h
    refine ⟨nonzero_eval_subtype.agree_off_iff.2 fun m hm => nonzero_eval_subtype.agree_off_iff.1 h (pair_index_type_entropy_decomposition_determinant.pair_shift c m) fun mem => ?_,
      funext fun n => nonzero_eval_subtype.agree_off_iff.1 h n fun mem => ?_⟩
    · obtain ⟨m', hm', e⟩ := Finset.mem_image.1 mem
      exact hm ((pair_index_type_entropy_decomposition_determinant.pair_shift_injective e).2 ▸ hm')
    · obtain ⟨m, -, e⟩ := Finset.mem_image.1 mem
      exact n.2 m e

theorem exists_move_preserving_setoids (c : ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) : ∃ g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant,
    (submodule_family_from_aux I).move g.1 = submodule_family_from_aux (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) ∧ (sqrt_2 I).move g.1 = sqrt_2 (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) ∧
      ∀ x : path_2 pair_index_type_entropy_decomposition_determinant, x.is_valid_path I → x.indicator_embed c = x.move g.1 := by
  obtain ⟨σ, S, keep, sigma_property, fix⟩ :=
    renaming_permutation_actions.exists_perm_extending_inj_on I (pair_index_type_entropy_decomposition_determinant.pair_shift c) (fun _ _ _ _ e => (pair_index_type_entropy_decomposition_determinant.pair_shift_injective e).2) fun _ _ => rfl
  obtain ⟨g, hg, ratio_map, sieve_swap_invariance⟩ := size_preserving_perm_gives_renaming σ (fun n => congrArg (· + 2) (keep n)) S fix
  have image : I.image σ = I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c) := Finset.image_congr sigma_property
  have agree (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) : submodule_family_from_aux I (pair_index_type_entropy_decomposition_determinant.residue_map_abbrev c ω) (g.symm ω) :=
    nonzero_eval_subtype.agrees_on_finset_iff.2 fun n hn => Fin.ext <| by
      rw [← ratio_map (g.symm ω) n, g.apply_symm_apply]
      exact renaming_permutation_actions.val_congr_on_support ω (sigma_property n hn).symm
  have comap_eq {Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (hY : Y.is_pull_family I) : Setoid.comap (pair_index_type_entropy_decomposition_determinant.residue_map_abbrev c) Y = Y.move g := by
    ext a b
    exact renaming_permutation_actions.fixes_congr_of_eq_data hY (agree a) (agree b)
  refine ⟨⟨g, S, hg⟩, image ▸ (sieve_swap_invariance I).1, image ▸ (sieve_swap_invariance I).2, fun x hx => funext fun t => ?_⟩
  change path_2.indicator_embed c x t = tree_node_tree_pullback_submodule.move g (x t)
  rcases le_or_gt t 0 with ht | ht
  · rw [path_2.indicator_embed, ite_eq_left ht, hx.neg t ht, tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_2, (sieve_swap_invariance I).2, image, ← comap_kernel_eq_image,
      ← comap_eq (Y := x.mv_to_adjoin I t) le_sup_right, ← inf_assoc]
    rfl
  · rw [path_2.indicator_embed, ite_eq_right ht.not_ge, comap_eq (hx.pos t ht)]

end entropy_decomposition_determinant
