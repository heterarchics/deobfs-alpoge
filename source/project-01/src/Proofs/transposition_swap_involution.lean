module

public import Proofs.index_agreement_congruence

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.renaming_permutation_actions
open theta_non_degenerate
set_option linter.unusedSectionVars false

section Swap
variable {α : Type} [DecidableEq α] [Nonempty α] {J : Finset α} {f : α → α}

def transposition_swap (J : Finset α) (f : α → α) (n : α) : α :=
  if n ∈ J then f n else if n ∈ J.image f then Function.invFunOn f J n else n

theorem transposition_swap_on_J {n : α} (hn : n ∈ J) : transposition_swap J f n = f n := ite_eq_left hn

theorem transposition_swap_outside {n : α} (hn : n ∉ J ∪ J.image f) : transposition_swap J f n = n := by
  rw [Finset.notMem_union] at hn
  rw [transposition_swap, ite_eq_right hn.1, ite_eq_right hn.2]

theorem transposition_swap_inverse_on_image (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) {n : α} (hn : n ∈ J) :
    transposition_swap J f (f n) = n := by
  have mem := Finset.mem_image_of_mem f hn
  rw [transposition_swap, ite_eq_right (Finset.disjoint_left.1 hd mem), ite_eq_left mem]
  exact hf.leftInvOn_invFunOn hn

theorem renaming_apply_involutive (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) :
    Function.Involutive (transposition_swap J f) := by
  intro n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [transposition_swap_on_J hn, transposition_swap_inverse_on_image hf hd hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [transposition_swap_inverse_on_image hf hd hm, transposition_swap_on_J hm]
  · rw [transposition_swap_outside hn, transposition_swap_outside hn]

theorem label_preserving_involution_exists_renaming_permutation_actions_2 {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  refine ⟨(renaming_apply_involutive hf hd).toPerm, fun n => ?_, Equiv.ext (renaming_apply_involutive hf hd),
    fun n hn => transposition_swap_on_J hn, fun n hn => transposition_swap_outside hn⟩
  change label (transposition_swap J f n) = label n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [transposition_swap_on_J hn, hl n hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [transposition_swap_inverse_on_image hf hd hm, hl m hm]
  · rw [transposition_swap_outside hn]

end Swap

section group_action_on_matroid
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {σ : Equiv.Perm N}

theorem perm_symm_preserves_size (hσ : ∀ n, class_with_size_at_least_two.size (σ n) = class_with_size_at_least_two.size n) (n : N) :
    class_with_size_at_least_two.size (σ.symm n) = class_with_size_at_least_two.size n := by
  rw [← hσ, σ.apply_symm_apply]

theorem cast_respects_equality (ω : coordinate_function_space N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by rw [h]

def perm_action_on_bounded_functions (σ : Equiv.Perm N) (hσ : ∀ n, class_with_size_at_least_two.size (σ n) = class_with_size_at_least_two.size n) : Equiv.Perm (coordinate_function_space N) where
  toFun ω n := (ω (σ.symm n)).cast (perm_symm_preserves_size hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n => Fin.ext (cast_respects_equality ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n => Fin.ext (cast_respects_equality ω (σ.apply_symm_apply n))

variable (hσ : ∀ n, class_with_size_at_least_two.size (σ n) = class_with_size_at_least_two.size n)

theorem perm_action_eval_at_sigma (ω : coordinate_function_space N) (n : N) : (perm_action_on_bounded_functions σ hσ ω (σ n) : ℕ) = ω n :=
  cast_respects_equality ω (σ.symm_apply_apply n)

theorem perm_action_symm_eq_iff {a b : coordinate_function_space N} {n : N} :
    (perm_action_on_bounded_functions σ hσ).symm a n = (perm_action_on_bounded_functions σ hσ).symm b n ↔ a (σ n) = b (σ n) :=
  (Fin.cast_injective (hσ n)).eq_iff

theorem perm_action_is_renaming {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (perm_action_on_bounded_functions σ hσ) S := by
  refine ⟨fun ω => agree_off_iff.2 fun n hn => Fin.ext ?_, fun ω ω' e => agrees_on_finset_iff.2 fun n hn => ?_⟩
  · exact cast_respects_equality ω (σ.symm_apply_eq.2 (hS n hn).symm)
  · have mem : σ.symm n ∈ S := by
      by_contra out
      have := hS _ out
      rw [σ.apply_symm_apply] at this
      exact out (this ▸ hn)
    exact congrArg (Fin.cast (perm_symm_preserves_size hσ n)) (agrees_on_finset_iff.1 e _ mem)

theorem move_commutes_with_image_renaming_permutation_actions_2 (I : Finset N) : (submodule_family_from_aux I).move (perm_action_on_bounded_functions σ hσ) = submodule_family_from_aux (I.image σ) := by
  ext a b
  simp only [move_iff_symm, agrees_on_finset_iff, perm_action_symm_eq_iff, Finset.forall_mem_image]

theorem move_commutes_with_image_renaming_permutation_actions_3 (I : Finset N) : (sqrt_2 I).move (perm_action_on_bounded_functions σ hσ) = sqrt_2 (I.image σ) := by
  ext a b
  simp only [move_iff_symm, agree_off_iff, perm_action_symm_eq_iff]
  rw [σ.surjective.forall (p := fun n => n ∉ I.image σ → a n = b n)]
  simp only [σ.injective.mem_finset_image]

end group_action_on_matroid

instance : Nonempty pair_index_type_entropy_decomposition_determinant := ⟨(0, 0)⟩

theorem exists_perm_disjoint_image (J A : Finset pair_index_type_entropy_decomposition_determinant) : ∃ σ : Equiv.Perm pair_index_type_entropy_decomposition_determinant, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  let B := (A ∪ J).sup (fun n => n.2) + 1
  let f : pair_index_type_entropy_decomposition_determinant → pair_index_type_entropy_decomposition_determinant := fun n => (n.1, n.2 + B)
  have exists_independent_single_family : Disjoint (J.image f) (A ∪ J) := by
    refine Finset.disjoint_left.2 fun n hn hn' => ?_
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    have : m.2 + B ≤ (A ∪ J).sup fun n => n.2 := Finset.le_sup (f := fun n : pair_index_type_entropy_decomposition_determinant => n.2) hn'
    omega
  have inj : Set.InjOn f J := fun m _ n _ e =>
    Prod.ext (congrArg Prod.fst e :) (Nat.add_right_cancel (congrArg Prod.snd e :))
  obtain ⟨σ, keep, involution_is_involutive_involution_properties, perm_extend_by_identity, fix⟩ := label_preserving_involution_exists_renaming_permutation_actions_2 (fun n : pair_index_type_entropy_decomposition_determinant => n.1) inj
    (exists_independent_single_family.mono_right Finset.subset_union_right) fun _ _ => rfl
  have image : J.image σ = J.image f := Finset.image_congr perm_extend_by_identity
  exact ⟨σ, keep, involution_is_involutive_involution_properties, image ▸ exists_independent_single_family, image ▸ fix⟩

theorem exists_perm_extending_inj_on (I : Finset pair_index_type_entropy_decomposition_determinant) (f : pair_index_type_entropy_decomposition_determinant → pair_index_type_entropy_decomposition_determinant) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm pair_index_type_entropy_decomposition_determinant) (S : Finset pair_index_type_entropy_decomposition_determinant), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨σ, keep, involution_is_involutive_involution_properties, exists_independent_single_family, fix⟩ := exists_perm_disjoint_image I (I.image f)
  have back (n) : σ (σ n) = n := congrArg (fun e : Equiv.Perm pair_index_type_entropy_decomposition_determinant => e n) involution_is_involutive_involution_properties
  have image : (I.image σ).image (f ∘ σ) = I.image f := by
    rw [Finset.image_image]
    exact Finset.image_congr fun n _ => congrArg f (back n)
  have inj : Set.InjOn (f ∘ σ) (I.image σ : Finset pair_index_type_entropy_decomposition_determinant) := by
    intro m hm n hn e
    obtain ⟨m, hm', rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
    simp only [Function.comp_apply, back] at e
    rw [hf hm' hn' e]
  obtain ⟨τ, h_tau_10, -, perm_extend_by_identity, fix'⟩ := label_preserving_involution_exists_renaming_permutation_actions_2 (fun n : pair_index_type_entropy_decomposition_determinant => n.1) inj
    (image ▸ (exists_independent_single_family.mono_right Finset.subset_union_left).symm) fun n hn => by
      obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
      rw [Function.comp_apply, back, hl n hn', keep]
  refine ⟨τ * σ, (I ∪ I.image σ) ∪ (I.image σ ∪ (I.image σ).image (f ∘ σ)), fun n => ?_, fun n hn => ?_,
    fun n hn => ?_⟩
  · exact (h_tau_10 _).trans (keep n)
  · rw [Equiv.Perm.mul_apply, perm_extend_by_identity _ (Finset.mem_image_of_mem σ hn), Function.comp_apply, back]
  · rw [Finset.notMem_union] at hn
    rw [Equiv.Perm.mul_apply, fix n hn.1, fix' n hn.2]

end entropy_decomposition_determinant.renaming_permutation_actions
