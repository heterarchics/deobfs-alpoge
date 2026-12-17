module
public import Proofs.agreement_on_index_sets

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.renaming_permutation_actions
open nonzero_eval_subtype
set_option linter.unusedSectionVars false

section Swap
variable {α : Type} [DecidableEq α] [Nonempty α] {J : Finset α} {f : α → α}

def transposition_swap (J : Finset α) (f : α → α) (n : α) : α :=
  if n ∈ J then f n else if n ∈ J.image f then Function.invFunOn f J n else n

theorem transposition_on_J {n : α} (hn : n ∈ J) : transposition_swap J f n = f n := by
  simp only [transposition_swap, hn, ↓reduceIte]

theorem transposition_outside_J {n : α} (hn : n ∉ J ∪ J.image f) : transposition_swap J f n = n := by
  simp_all [transposition_swap]

theorem transposition_involves_on_image (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) {n : α} (hn : n ∈ J) :
    transposition_swap J f (f n) = n := by
  have hasFDeriv_im_of_hasDerivAt := Finset.mem_image_of_mem f hn
  simp only [transposition_swap, Finset.disjoint_left.1 hd hasFDeriv_im_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt, ↓reduceIte]
  exact hf.leftInvOn_invFunOn hn

theorem transposition_is_involutive (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) :
    Function.Involutive (transposition_swap J f) := by
  intro n
  by_cases h₁ : n ∈ J
  · rw [transposition_on_J h₁, transposition_involves_on_image hf hd h₁]
  by_cases h₂ : n ∈ J.image f
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h₂
    rw [transposition_involves_on_image hf hd hm, transposition_on_J hm]
  simp [transposition_outside_J, h₁, h₂]

theorem label_preserving_involution_exists_renaming_permutation_actions_3 {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  have hi := transposition_is_involutive hf hd
  refine ⟨hi.toPerm _, fun n => ?_, Equiv.ext fun n => hi n, fun n hn => transposition_on_J hn,
    fun n hn => transposition_outside_J hn⟩
  show label (transposition_swap J f n) = label n
  by_cases h₁ : n ∈ J
  · rw [transposition_on_J h₁, hl n h₁]
  by_cases h₂ : n ∈ J.image f
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h₂
    rw [transposition_involves_on_image hf hd hm, hl m hm]
  simp [transposition_outside_J, h₁, h₂]

end Swap

section group_action_on_matroid
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {σ : Equiv.Perm N}

theorem size_preserved_by_symm_renaming (hσ : ∀ n, class_with_size_at_least_two.size (σ n) = class_with_size_at_least_two.size n) (n : N) :
    class_with_size_at_least_two.size (σ.symm n) = class_with_size_at_least_two.size n :=
  (hσ (σ.symm n)).symm.trans (congrArg class_with_size_at_least_two.size (σ.apply_symm_apply n))

theorem eq_implies_coeq_eq (ω : coordinate_function_space N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by subst h; rfl

def perm_action_on_bounded_functions (σ : Equiv.Perm N) (hσ : ∀ n, class_with_size_at_least_two.size (σ n) = class_with_size_at_least_two.size n) : Equiv.Perm (coordinate_function_space N) where
  toFun ω n := (ω (σ.symm n)).cast (size_preserved_by_symm_renaming hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n => Fin.ext (eq_implies_coeq_eq ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n => Fin.ext (eq_implies_coeq_eq ω (σ.apply_symm_apply n))

variable (hσ : ∀ n, class_with_size_at_least_two.size (σ n) = class_with_size_at_least_two.size n)

theorem perm_action_eval_at_sigma (ω : coordinate_function_space N) (n : N) : (perm_action_on_bounded_functions σ hσ ω (σ n) : ℕ) = ω n :=
  eq_implies_coeq_eq ω (σ.symm_apply_apply n)

theorem inverse_renaming_apply_iff {a b : coordinate_function_space N} {n : N} :
    (perm_action_on_bounded_functions σ hσ).symm a n = (perm_action_on_bounded_functions σ hσ).symm b n ↔ a (σ n) = b (σ n) := by
  simp only [Fin.ext_iff]; rfl

theorem identity_outside_finset_is_renaming {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (perm_action_on_bounded_functions σ hσ) S := by
  refine ⟨fun ω => mask_eq_zero_iff.2 fun n hn => Fin.ext (show (ω (σ.symm n) : ℕ) = ω n from
    eq_implies_coeq_eq ω (σ.symm_apply_eq.2 (hS n hn).symm)), fun ω ω' e => agree_on_set_iff.2 fun n hn => ?_⟩
  have hm : σ.symm n ∈ S := by_contra fun h => h ((by simpa using hS _ h : n = σ.symm n) ▸ hn)
  exact Fin.ext (show (ω (σ.symm n) : ℕ) = ω' (σ.symm n) by rw [agree_on_set_iff.1 e _ hm])

theorem move_image_finset_renaming (I : Finset N) : (submodule_family_from_aux I).move (perm_action_on_bounded_functions σ hσ) = submodule_family_from_aux (I.image σ) := by
  ext a b
  rw [move_iff_symm, agree_on_set_iff, agree_on_set_iff, Finset.forall_mem_image]
  simp only [inverse_renaming_apply_iff hσ]

theorem move_image_finset_alt (I : Finset N) : (identity_lift_in_equivalence_class I).move (perm_action_on_bounded_functions σ hσ) = identity_lift_in_equivalence_class (I.image σ) := by
  ext a b
  rw [move_iff_symm, mask_eq_zero_iff, mask_eq_zero_iff]
  simp only [inverse_renaming_apply_iff hσ, ← σ.forall_congr_right (q := fun m => m ∉ I.image σ → a m = b m),
    σ.injective.mem_finset_image]

end group_action_on_matroid

instance : Nonempty pair_index_type_entropy_decomposition_determinant := inferInstanceAs (Nonempty (ℕ × ℕ))

theorem v_exists_g_symmetry (J A : Finset pair_index_type_entropy_decomposition_determinant) : ∃ σ : Equiv.Perm pair_index_type_entropy_decomposition_determinant, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ, ∀ y ∈ A ∪ J, (y : ℕ × ℕ).2 ≤ S :=
    ⟨_, fun y hy => Finset.le_sup (f := fun n : pair_index_type_entropy_decomposition_determinant => (n : ℕ × ℕ).2) hy⟩
  let f : pair_index_type_entropy_decomposition_determinant → pair_index_type_entropy_decomposition_determinant := fun n => ((n : ℕ × ℕ).1, (n : ℕ × ℕ).2 + S + 1)
  have hd : Disjoint (J.image f) (A ∪ J) := Finset.disjoint_left.2 fun z hz h_indexed_eq => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
    simpa [f] using hS _ h_indexed_eq
  obtain ⟨σ, hl, h_involution, left_kernel_of_one_minus_eps, hout⟩ := label_preserving_involution_exists_renaming_permutation_actions_3 (fun n : pair_index_type_entropy_decomposition_determinant => (n : ℕ × ℕ).1)
    fun x _ y _ h => by
      have := Prod.ext_iff.1 h
      exact Prod.ext this.1 (by simp only [f] at this; omega)
    (hd.mono_right Finset.subset_union_right) fun _ _ => rfl
  have h_zero_locus_prop : J.image σ = J.image f := Finset.image_congr fun n hn => left_kernel_of_one_minus_eps n hn
  exact ⟨σ, hl, h_involution, h_zero_locus_prop ▸ hd, h_zero_locus_prop ▸ hout⟩

theorem exists_extension_inj_on_finset (I : Finset pair_index_type_entropy_decomposition_determinant) (f : pair_index_type_entropy_decomposition_determinant → pair_index_type_entropy_decomposition_determinant) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm pair_index_type_entropy_decomposition_determinant) (S : Finset pair_index_type_entropy_decomposition_determinant), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨τ, equiv_witness, tau_in_coset, h_mid, tau_in_identities⟩ := v_exists_g_symmetry I (I ∪ I.image f)
  have hτ : ∀ n, τ (τ n) = n := DFunLike.congr_fun tau_in_coset
  have hg : Set.InjOn (fun n => f (τ n)) (I.image τ) := by
    simp only [Finset.coe_image, Set.InjOn, Set.forall_mem_image, hτ]
    exact fun a ha b hb h => congrArg τ (hf ha hb h)
  have hasFDeriv_im_of_hasDerivAt : (I.image τ).image (fun n => f (τ n)) = I.image f := by
    simp [Finset.image_image, Function.comp_def, hτ]
  have hgd := hasFDeriv_im_of_hasDerivAt ▸ (h_mid.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)).symm
  have hgl : ∀ n ∈ I.image τ, (f (τ n)).1 = n.1 := by
    simpa [Finset.forall_mem_image, hτ, equiv_witness] using hl
  obtain ⟨ρ, rho_witness, -, h_prod_le_j, rho_zero_eq⟩ := label_preserving_involution_exists_renaming_permutation_actions_3 (fun n : pair_index_type_entropy_decomposition_determinant => (n : ℕ × ℕ).1) hg hgd hgl
  refine ⟨ρ * τ, I ∪ I.image τ ∪ I.image f, fun n => (rho_witness (τ n)).trans (equiv_witness n), fun n hn => ?_,
    fun n hn => ?_⟩
  · simp [h_prod_le_j _ (Finset.mem_image_of_mem τ hn), hτ]
  simp only [Finset.mem_union, not_or] at hn
  rw [Equiv.Perm.mul_apply, tau_in_identities n (by simp [hn]), rho_zero_eq n (by simp [hasFDeriv_im_of_hasDerivAt, hn])]

end entropy_decomposition_determinant.renaming_permutation_actions
