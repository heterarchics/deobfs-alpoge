module
public import Proofs.renaming_subgroup
public import Proofs.involutive_renaming_permutation
public import Proofs.family_renaming_embedding
public import Proofs.lattice_weight_antitone
public import Proofs.matroid_submodule_lattice

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.shift_renaming_support_properties

open entropy_decomposition_determinant

universe u

section local_data_modular_frame_parameters

theorem agree_on_finset {I : Finset pair_index_type_entropy_decomposition_determinant} {a b : coordinate_function_space pair_index_type_entropy_decomposition_determinant} : rescaled_eta I a b ↔ ∀ n ∈ I, a n = b n := by
  unfold rescaled_eta
  rw [Setoid.ker_def]
  exact ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

theorem agree_outside_finset {I : Finset pair_index_type_entropy_decomposition_determinant} {a b : coordinate_function_space pair_index_type_entropy_decomposition_determinant} : sqrt_2 I a b ↔ ∀ n ∉ I, a n = b n := by
  unfold sqrt_2
  rw [Setoid.ker_def]
  exact ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

variable {σ : Equiv.Perm pair_index_type_entropy_decomposition_determinant} {s : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)}

theorem shift_symm_apply_x (hs : ∀ (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant), (s ω (σ n) : ℕ) = ω n) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant) :
    (s.symm ω n : ℕ) = ω (σ n) := by
  have := hs (s.symm ω) n
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem shift_apply_eq (hs : ∀ (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant), (s ω (σ n) : ℕ) = ω n) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (m : pair_index_type_entropy_decomposition_determinant) :
    (s ω m : ℕ) = ω (σ.symm m) :=
  (renaming_permutation_actions.eq_implies_coeq_eq (s ω) (σ.apply_symm_apply m)).symm.trans (hs ω (σ.symm m))

theorem move_eq_shift_on_support {I : Finset pair_index_type_entropy_decomposition_determinant} {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path I)
    (hs : ∀ (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant), (s ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = pair_index_type_entropy_decomposition_determinant.pair_shift 0 n) :
    x.support_image 0 = x.move s := by
  have h_move_eq_2 : ∀ ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant, rescaled_eta I (s.symm ω) (pair_index_type_entropy_decomposition_determinant.lift_to_power 0 ω) := fun ω =>
    agree_on_finset.2 fun n hn => Fin.ext ((shift_symm_apply_x hs ω n).trans (renaming_permutation_actions.eq_implies_coeq_eq ω (hσ n hn)))
  have hoff : ∀ ω ω' : coordinate_function_space pair_index_type_entropy_decomposition_determinant,
      sqrt_2 I (s.symm ω) (s.symm ω') ↔ ∀ m ∉ I.image (pair_index_type_entropy_decomposition_determinant.pair_shift 0), ω m = ω' m := by
    intro ω ω'
    rw [agree_outside_finset]
    constructor
    · intro h m hm
      have hn : σ.symm m ∉ I := fun hn =>
        hm (Finset.mem_image.2 ⟨_, hn, by rw [← hσ _ hn, σ.apply_symm_apply]⟩)
      have e := congrArg Fin.val (h _ hn)
      rw [shift_symm_apply_x hs, shift_symm_apply_x hs] at e
      exact Fin.ext ((renaming_permutation_actions.eq_implies_coeq_eq ω (σ.apply_symm_apply m)).symm.trans
        (e.trans (renaming_permutation_actions.eq_implies_coeq_eq ω' (σ.apply_symm_apply m))))
    · intro h n hn
      have hm : σ n ∉ I.image (pair_index_type_entropy_decomposition_determinant.pair_shift 0) := by
        intro hm
        obtain ⟨k, hk, val_transform_under_rational_map⟩ := Finset.mem_image.1 hm
        rw [← hσ k hk] at val_transform_under_rational_map
        obtain rfl := σ.injective val_transform_under_rational_map
        exact hn hk
      exact Fin.ext ((shift_symm_apply_x hs ω n).trans ((congrArg Fin.val (h _ hm)).trans (shift_symm_apply_x hs ω' n).symm))
  have h_indicator_eval : ∀ ω ω' : coordinate_function_space pair_index_type_entropy_decomposition_determinant, (sqrt_2 I (pair_index_type_entropy_decomposition_determinant.lift_to_power 0 ω) (pair_index_type_entropy_decomposition_determinant.lift_to_power 0 ω') ∧ pair_index_type_entropy_decomposition_determinant.kernel_at_c 0 ω ω') ↔
      ∀ m ∉ I.image (pair_index_type_entropy_decomposition_determinant.pair_shift 0), ω m = ω' m := by
    intro ω ω'
    rw [agree_outside_finset]
    unfold pair_index_type_entropy_decomposition_determinant.kernel_at_c
    rw [Setoid.ker_def]
    constructor
    · rintro ⟨h, h'⟩ m hm
      by_cases hc : ∃ k, pair_index_type_entropy_decomposition_determinant.pair_shift 0 k = m
      · obtain ⟨k, rfl⟩ := hc
        exact h k fun hk => hm (Finset.mem_image_of_mem _ hk)
      · push_neg at hc
        exact congrFun h' ⟨m, hc⟩
    · intro h
      refine ⟨fun n hn => h _ fun hm => hn ?_, funext fun m => h _ fun hm => ?_⟩
      · obtain ⟨k, hk, val_transform_under_rational_map⟩ := Finset.mem_image.1 hm
        rw [(pair_index_type_entropy_decomposition_determinant.shift_pair_injective val_transform_under_rational_map).2] at hk
        exact hk
      · obtain ⟨k, -, val_transform_under_rational_map⟩ := Finset.mem_image.1 hm
        exact m.2 k val_transform_under_rational_map
  funext t
  by_cases ht : t ≤ 0
  · have hY : tree_node_tree_pullback_submodule.is_pull_family (x.for_large_Z_power I t) I := by
      show rescaled_eta I ≤ x t ⊔ rescaled_eta I
      exact le_sup_right
    simp only [path_x.support_image, path_x.move, if_pos ht]
    rw [hx.neg t ht, show ∀ Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant, tree_node_tree_pullback_submodule.move s Y = Setoid.comap s.symm Y from fun _ => rfl]
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.inf_iff_and, Setoid.comap_rel]
    rw [← renaming_permutation_actions.boundary_relation_iff hY (h_move_eq_2 ω) (h_move_eq_2 ω'), hoff, and_assoc, h_indicator_eval]
  · have hY : tree_node_tree_pullback_submodule.is_pull_family (x t) I := hx.pos t (not_le.1 ht)
    simp only [path_x.support_image, path_x.move, if_neg ht]
    rw [show ∀ Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant, tree_node_tree_pullback_submodule.move s Y = Setoid.comap s.symm Y from fun _ => rfl]
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.comap_rel]
    exact (renaming_permutation_actions.boundary_relation_iff hY (h_move_eq_2 ω) (h_move_eq_2 ω')).symm

theorem renaming_composition_shift_renaming_support_properties {I S₀ S₁ : Finset pair_index_type_entropy_decomposition_determinant} {σ' : Equiv.Perm pair_index_type_entropy_decomposition_determinant} {s' : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)}
    (hs : ∀ (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant), (s ω (σ n) : ℕ) = ω n)
    (hs' : ∀ (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant), (s' ω (σ' n) : ℕ) = ω n) (hI : ∀ n ∈ I, σ' n = σ n)
    (h_regulator_bound : ∀ n ∉ S₀, σ n = n) (hS₁ : ∀ n ∉ S₁, σ' n = n) : Renaming (s⁻¹ * s') ((S₀ ∪ S₁) \ I) := by
  have complex_sign_to_zmod2 : ∀ (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant), (((s⁻¹ * s') ω) n : ℕ) = ω (σ'.symm (σ n)) := fun ω n =>
    (shift_symm_apply_x hs (s' ω) n).trans (shift_apply_eq hs' ω (σ n))
  have hπ : ∀ n ∉ (S₀ ∪ S₁) \ I, σ'.symm (σ n) = n := by
    intro n hn
    by_cases hnI : n ∈ I
    · rw [← hI n hnI, Equiv.symm_apply_apply]
    · have hn' : n ∉ S₀ ∪ S₁ := fun h => hn (Finset.mem_sdiff.2 ⟨h, hnI⟩)
      rw [h_regulator_bound n (fun h => hn' (Finset.mem_union_left _ h)), Equiv.symm_apply_eq,
        hS₁ n (fun h => hn' (Finset.mem_union_right _ h))]
  have hinj : Function.Injective fun n => σ'.symm (σ n) := fun a b h => σ.injective (σ'.symm.injective h)
  refine ⟨fun ω => agree_outside_finset.2 fun n hn => Fin.ext ((complex_sign_to_zmod2 ω n).trans (renaming_permutation_actions.eq_implies_coeq_eq ω (hπ n hn))),
    fun ω ω' h => agree_on_finset.2 fun n hn => ?_⟩
  have left_kernel_of_one_minus_eps : σ'.symm (σ n) ∈ (S₀ ∪ S₁) \ I := by
    by_contra hc
    have e : σ'.symm (σ n) = n := hinj (hπ _ hc)
    rw [e] at hc
    exact hc hn
  exact Fin.ext ((complex_sign_to_zmod2 ω n).trans ((congrArg Fin.val (agree_on_finset.1 h _ left_kernel_of_one_minus_eps)).trans (complex_sign_to_zmod2 ω' n).symm))

theorem conjugate_renaming {I' : Finset pair_index_type_entropy_decomposition_determinant} {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)}
    (hs : ∀ (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant), (s ω (σ n) : ℕ) = ω n) (hg : Renaming g I') :
    Renaming (s⁻¹ * g * s) (I'.image σ.symm) := by
  have complex_sign_to_zmod2 : ∀ (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant), (((s⁻¹ * g * s) ω) n : ℕ) = g (s ω) (σ n) := fun ω n =>
    shift_symm_apply_x hs (g (s ω)) n
  refine ⟨fun ω => agree_outside_finset.2 fun n hn => Fin.ext ?_, fun ω ω' h => agree_on_finset.2 fun n hn => Fin.ext ?_⟩
  · have nonunit_preservation : σ n ∉ I' := fun h => hn (Finset.mem_image.2 ⟨σ n, h, σ.symm_apply_apply n⟩)
    rw [complex_sign_to_zmod2, agree_outside_finset.1 (hg.1 (s ω)) _ nonunit_preservation, hs]
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    have h_minor_smul : rescaled_eta I' (s ω) (s ω') := agree_on_finset.2 fun k hk => Fin.ext (by
      rw [shift_apply_eq hs, shift_apply_eq hs]
      exact congrArg Fin.val (agree_on_finset.1 h _ (Finset.mem_image_of_mem _ hk)))
    rw [complex_sign_to_zmod2, complex_sign_to_zmod2, σ.apply_symm_apply, agree_on_finset.1 (hg.2 _ _ h_minor_smul) m hm]

end local_data_modular_frame_parameters

theorem span_monotone_in_submodule_span_decomposition_and_domain_preservation {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {𝒰 𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ 𝒱)
    {ι : Type} [Fintype ι] {S : M.Sub ι} (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι S) : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒱 ι S := by
  induction hS with
  | gen hU => exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen (h hU)
  | bot ι => exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot ι
  | inf _ _ ih_result_2 sub_equiv_mapped_2 => exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf ih_result_2 sub_equiv_mapped_2
  | sup _ _ ih_result_2 sub_equiv_mapped_2 => exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sup ih_result_2 sub_equiv_mapped_2
  | map t _ ih => exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map t ih
  | comap t _ ih => exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap t ih

theorem exists_shift_extending_finset (I : Finset pair_index_type_entropy_decomposition_determinant) : ∃ (σ : Equiv.Perm pair_index_type_entropy_decomposition_determinant) (s : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (S : Finset pair_index_type_entropy_decomposition_determinant),
    (∀ (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant), (s.1 ω (σ n) : ℕ) = ω n) ∧ (∀ n ∈ I, σ n = pair_index_type_entropy_decomposition_determinant.pair_shift 0 n) ∧
      ∀ n ∉ S, σ n = n := by
  obtain ⟨σ, S, hl, hI, hS⟩ := renaming_permutation_actions.exists_extension_inj_on_finset I (pair_index_type_entropy_decomposition_determinant.pair_shift 0)
    (fun a _ b _ h => (pair_index_type_entropy_decomposition_determinant.shift_pair_injective h).2) (fun n _ => rfl)
  have hσ : ∀ n, class_with_size_at_least_two.size (σ n) = class_with_size_at_least_two.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [hl n]
  exact ⟨σ, ⟨renaming_permutation_actions.perm_action_on_bounded_functions σ hσ, (⟨S, renaming_permutation_actions.identity_outside_finset_is_renaming hσ hS⟩ : is_renaming_perm (renaming_permutation_actions.perm_action_on_bounded_functions σ hσ))⟩, S,
    renaming_permutation_actions.perm_action_eval_at_sigma hσ, hI, hS⟩

end spectral_character_approximation.matroid_extension.shift_renaming_support_properties
