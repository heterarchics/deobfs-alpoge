module
public import Proofs.empty_module_10

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.divisor_weight_renamings

structure perm_preserves_agreement_sets (g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) (I B : Finset pair_index_type_entropy_decomposition_determinant) : Prop where
  sieve_swap_invariance : (submodule_family_from_aux I).move g = submodule_family_from_aux B
  h_move_eq : (identity_lift_in_equivalence_class I).move g = identity_lift_in_equivalence_class B

private theorem agree_on_set_iff {I : Finset pair_index_type_entropy_decomposition_determinant} {ω ω' : coordinate_function_space pair_index_type_entropy_decomposition_determinant} : submodule_family_from_aux I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

private theorem mask_eq_zero_iff {I : Finset pair_index_type_entropy_decomposition_determinant} {ω ω' : coordinate_function_space pair_index_type_entropy_decomposition_determinant} : identity_lift_in_equivalence_class I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

namespace perm_preserves_agreement_sets
variable {g g' : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {I B B' : Finset pair_index_type_entropy_decomposition_determinant}

theorem mul (h' : perm_preserves_agreement_sets g' B B') (h : perm_preserves_agreement_sets g I B) : perm_preserves_agreement_sets (g' * g) I B' :=
  ⟨by rw [tree_node_tree_pullback_submodule.move_mul, h.sieve_swap_invariance, h'.sieve_swap_invariance], by rw [tree_node_tree_pullback_submodule.move_mul, h.h_move_eq, h'.h_move_eq]⟩

theorem action_preserves_membership (h : perm_preserves_agreement_sets g I B) : perm_preserves_agreement_sets g⁻¹ B I :=
  ⟨by rw [← h.sieve_swap_invariance, ← tree_node_tree_pullback_submodule.move_mul, inv_mul_cancel, tree_node_tree_pullback_submodule.move_identity],
    by rw [← h.h_move_eq, ← tree_node_tree_pullback_submodule.move_mul, inv_mul_cancel, tree_node_tree_pullback_submodule.move_identity]⟩

theorem step_eval_is_monotone (h : perm_preserves_agreement_sets g I B) {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path I) : (x.move g).is_valid_path B :=
  hx.move h.sieve_swap_invariance h.h_move_eq

theorem agree_on_iff_agree_on_I (h : perm_preserves_agreement_sets g I B) {ω ω' : coordinate_function_space pair_index_type_entropy_decomposition_determinant} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← agree_on_set_iff, ← agree_on_set_iff, ← h.sieve_swap_invariance]
  show submodule_family_from_aux I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
end perm_preserves_agreement_sets

private theorem move_eq_of_symm_agree {B : Finset pair_index_type_entropy_decomposition_determinant} {g g' : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)}
    (h₁ : ∀ ω, submodule_family_from_aux B (g.symm ω) (g'.symm ω)) (h₂ : (identity_lift_in_equivalence_class B).move g = (identity_lift_in_equivalence_class B).move g')
    {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path B) : x.move g = x.move g' := by
  have key : ∀ Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant, submodule_family_from_aux B ≤ Y → Y.move g = Y.move g' := fun Y hY => by
    ext a b
    show Y (g.symm a) (g.symm b) ↔ Y (g'.symm a) (g'.symm b)
    exact ⟨fun e => Y.trans (Y.symm (hY (h₁ a))) (Y.trans e (hY (h₁ b))),
      fun e => Y.trans (hY (h₁ a)) (Y.trans e (Y.symm (hY (h₁ b))))⟩
  funext t
  show tree_node_tree_pullback_submodule.move g (x t) = tree_node_tree_pullback_submodule.move g' (x t)
  by_cases ht : t ≤ 0
  · rw [hx.neg t ht, tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_3, tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_3, h₂, key (x.mv_coeff_divisibility B t) le_sup_right]
  · exact key _ (hx.pos t (not_le.1 ht))

section Swap
variable {u : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {B B' : Finset pair_index_type_entropy_decomposition_determinant}

private def transposition_swap (u : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) (B B' : Finset pair_index_type_entropy_decomposition_determinant) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) : coordinate_function_space pair_index_type_entropy_decomposition_determinant :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem swap_eq_u_on_B_prime {n : pair_index_type_entropy_decomposition_determinant} (hn : n ∈ B') (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) :
    transposition_swap u B B' ω n = u ω n := by simp [transposition_swap, hn]

private theorem swap_eq_u_inv_on_B (hd : Disjoint B B') {n : pair_index_type_entropy_decomposition_determinant} (hn : n ∈ B) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) :
    transposition_swap u B B' ω n = u⁻¹ ω n := by simp [transposition_swap, hn, Finset.disjoint_left.1 hd hn]

private theorem swap_eq_id_outside {n : pair_index_type_entropy_decomposition_determinant} (hn : n ∉ B) (hn' : n ∉ B') (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) :
    transposition_swap u B B' ω n = ω n := by simp [transposition_swap, hn, hn']

private theorem transposition_is_involutive (hu : perm_preserves_agreement_sets u B B') (hd : Disjoint B B') :
    Function.Involutive (transposition_swap u B B') := by
  intro ω
  funext n
  by_cases h' : n ∈ B'
  · rw [swap_eq_u_on_B_prime h', hu.agree_on_iff_agree_on_I.2 (fun m hm => swap_eq_u_inv_on_B hd hm ω) n h',
      ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  · by_cases h : n ∈ B
    · rw [swap_eq_u_inv_on_B hd h, hu.action_preserves_membership.agree_on_iff_agree_on_I.2 (fun m hm => swap_eq_u_on_B_prime hm ω) n h,
        ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    · rw [swap_eq_id_outside h h', swap_eq_id_outside h h']

theorem perm_preserves_agreement_sets.frame_sum_equiv_move (hu : perm_preserves_agreement_sets u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path B → x.move h = x.move u := by
  have hi := transposition_is_involutive hu hd
  refine ⟨⟨transposition_swap u B B', transposition_swap u B B', hi, hi⟩, ⟨fun ω => ?_, fun ω ω' hω => ?_⟩,
    fun x hx => move_eq_of_symm_agree (fun ω => ?_) ?_ hx⟩
  · show identity_lift_in_equivalence_class (B ∪ B') (transposition_swap u B B' ω) ω
    refine mask_eq_zero_iff.2 fun n hn => ?_
    rw [Finset.mem_union, not_or] at hn
    exact swap_eq_id_outside hn.1 hn.2 ω
  · show submodule_family_from_aux (B ∪ B') (transposition_swap u B B' ω) (transposition_swap u B B' ω')
    have h_omega_ge_half := agree_on_set_iff.1 hω
    refine agree_on_set_iff.2 fun n hn => ?_
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [swap_eq_u_inv_on_B hd hn, swap_eq_u_inv_on_B hd hn]
      exact hu.action_preserves_membership.agree_on_iff_agree_on_I.2 (fun m hm => h_omega_ge_half m (Finset.mem_union_right _ hm)) n hn
    · rw [swap_eq_u_on_B_prime hn, swap_eq_u_on_B_prime hn]
      exact hu.agree_on_iff_agree_on_I.2 (fun m hm => h_omega_ge_half m (Finset.mem_union_left _ hm)) n hn
  · exact agree_on_set_iff.2 fun n hn => swap_eq_u_inv_on_B hd hn ω
  · rw [hu.h_move_eq]
    ext a b
    show identity_lift_in_equivalence_class B (transposition_swap u B B' a) (transposition_swap u B B' b) ↔ identity_lift_in_equivalence_class B' a b
    rw [mask_eq_zero_iff, mask_eq_zero_iff]
    constructor
    · intro h n hn
      by_cases hB : n ∈ B
      · refine hu.agree_on_iff_agree_on_I.1 (fun m hm => ?_) n hB
        rw [← swap_eq_u_on_B_prime hm, ← swap_eq_u_on_B_prime hm]
        exact h m (Finset.disjoint_right.1 hd hm)
      · simpa only [swap_eq_id_outside hB hn] using h n hB
    · intro h n hn
      by_cases hB' : n ∈ B'
      · rw [swap_eq_u_on_B_prime hB', swap_eq_u_on_B_prime hB']
        exact hu.agree_on_iff_agree_on_I.2 (fun m hm => h m (Finset.disjoint_left.1 hd hm)) n hB'
      · rw [swap_eq_id_outside hn hB', swap_eq_id_outside hn hB']
        exact h n hB'
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {B B' : A → Finset pair_index_type_entropy_decomposition_determinant}

private theorem exists_renaming_pairwise_disjoint (hu : ∀ a ∈ s, perm_preserves_agreement_sets (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.one_2 _, by simp⟩
  | insert b s hb ih =>
    obtain ⟨h₁, hr₁, hm₁⟩ := ih (fun a ha => hu a (Finset.mem_insert_of_mem ha))
      (fun a ha => hd a (Finset.mem_insert_of_mem ha)) (hs.subset (by simp))
    obtain ⟨h₀, hr₀, hm₀⟩ := (hu b (Finset.mem_insert_self b s)).frame_sum_equiv_move
      (hd b (Finset.mem_insert_self b s))
    have hdis : Disjoint (B b ∪ B' b) (s.biUnion fun a => B a ∪ B' a) := by
      refine (Finset.disjoint_biUnion_right _ _ _).2 fun a ha =>
        hs (by simp) (by simp [ha]) fun e => hb (e ▸ ha)
    refine ⟨h₁ * h₀, ?_, fun a ha x hx => ?_⟩
    · rw [Finset.biUnion_insert]
      exact (hr₁.mono Finset.subset_union_right).mul (hr₀.mono Finset.subset_union_left)
    rw [path_x.move_mul]
    obtain rfl | ha := Finset.mem_insert.1 ha
    · rw [hm₀ x hx]
      exact ((hu a (Finset.mem_insert_self a s)).step_eval_is_monotone hx).move_fixes_disjoint_support hr₁
        (hdis.symm.mono_right Finset.subset_union_right)
    · rw [hx.move_fixes_disjoint_support hr₀ (hdis.mono_right
        (Finset.subset_union_left.trans (Finset.subset_biUnion_of_mem (fun a => B a ∪ B' a) ha))), hm₁ a ha x hx]

theorem exists_renaming_from_disjoint_families (hu : ∀ a ∈ s, perm_preserves_agreement_sets (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, is_renaming_perm h ∧ ∀ a ∈ s, ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path (B a) → x.move h = x.move (u a) := by
  classical
  obtain ⟨σ, hσ, -, approximation_bound_2, hfix⟩ := entropy_decomposition_determinant.v_exists_g_symmetry (s.biUnion B) (s.biUnion B')
  obtain ⟨w, hw, -, h_wm_formula⟩ := size_preserving_perm_gives_renaming σ (fun n => congrArg (· + 2) (hσ n)) _ hfix
  have hC : ∀ a ∈ s, (B a).image σ ⊆ (s.biUnion B).image σ := fun a ha =>
    Finset.image_subset_image (Finset.subset_biUnion_of_mem B ha)
  have hwc : ∀ a, perm_preserves_agreement_sets w (B a) ((B a).image σ) := fun a => ⟨(h_wm_formula _).1, (h_wm_formula _).2⟩
  have entropy_dual_neg : ∀ a ∈ s, ∀ b ∈ s, Disjoint ((B a).image σ) (B' b) := fun a ha b hb =>
    (approximation_bound_2.mono (hC a ha) Finset.subset_union_left).mono_right (Finset.subset_biUnion_of_mem B' hb)
  obtain ⟨h₂, hr₂, hm₂⟩ := exists_renaming_pairwise_disjoint (u := fun a => u a * w⁻¹)
    (B := fun a => (B a).image σ) (B' := B') (fun a ha => (hu a ha).mul (hwc a).action_preserves_membership)
    (fun a ha => entropy_dual_neg a ha a ha) (fun a ha b hb hab => by
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨?_, entropy_dual_neg a ha b hb⟩,
        Finset.disjoint_union_right.2 ⟨(entropy_dual_neg b hb a ha).symm, hB' ha hb hab⟩⟩
      exact (Finset.disjoint_image σ.injective).2 (hB ha hb hab))
  refine ⟨h₂ * w, is_renaming_perm.mul ⟨_, hr₂⟩ ⟨_, hw⟩, fun a ha x hx => ?_⟩
  rw [path_x.move_mul, hm₂ a ha _ ((hwc a).step_eval_is_monotone hx), ← path_x.move_mul, inv_mul_cancel_right]

def is_renaming_on (φ : path_x pair_index_type_entropy_decomposition_determinant → path_x pair_index_type_entropy_decomposition_determinant) (I B : Finset pair_index_type_entropy_decomposition_determinant) : Prop :=
  ∃ g, is_renaming_perm g ∧ perm_preserves_agreement_sets g I B ∧ ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path I → φ x = x.move g

namespace is_renaming_on
variable {φ φ' : path_x pair_index_type_entropy_decomposition_determinant → path_x pair_index_type_entropy_decomposition_determinant} {I B B' : Finset pair_index_type_entropy_decomposition_determinant} {x : path_x pair_index_type_entropy_decomposition_determinant}

theorem step_eval_is_monotone (h : is_renaming_on φ I B) (hx : x.is_valid_path I) : (φ x).is_valid_path B :=
  let ⟨_, _, hc, hφ⟩ := h
  hφ x hx ▸ hc.step_eval_is_monotone hx

theorem norm (h : is_renaming_on φ I B) (hx : x.is_valid_path I) : (φ x).norm = x.norm :=
  let ⟨_, hg, _, hφ⟩ := h
  hφ x hx ▸ path_x.exact_normal_structure.norm_perm_invariant_admissible_path_inner_product_3 ⟨I, hx⟩ hg

theorem comp (h' : is_renaming_on φ' B B') (h : is_renaming_on φ I B) : is_renaming_on (fun x => φ' (φ x)) I B' := by
  obtain ⟨g, hg, hc, hφ⟩ := h
  obtain ⟨g', hg', hc', hφ'⟩ := h'
  refine ⟨g' * g, hg'.mul hg, hc'.mul hc, fun x hx => ?_⟩
  show φ' (φ x) = _
  rw [hφ x hx, hφ' _ (hc.step_eval_is_monotone hx), path_x.move_mul]
end is_renaming_on

theorem shift_is_isomorphism (c : ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) : is_renaming_on (path_x.support_image c) I (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := exists_move_matching_shifted_image c I
  exact ⟨g.1, g.2, ⟨h₁, h₂⟩, h₃⟩

theorem move_preserves_relation {m : ℕ} (c : decomposition_data_entropy_decomposition_determinant m) (j : Fin m) (k : Fin (c.q j)) :
    is_renaming_on (path_x.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.sieve_swap_invariance j k, c.h_move_eq j k⟩, fun _ _ => rfl⟩

theorem exists_renaming_matching_isos {I : A → Finset pair_index_type_entropy_decomposition_determinant} {φ φ' : A → path_x pair_index_type_entropy_decomposition_determinant → path_x pair_index_type_entropy_decomposition_determinant}
    (h : ∀ a ∈ s, is_renaming_on (φ a) (I a) (B a)) (h' : ∀ a ∈ s, is_renaming_on (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, is_renaming_perm g ∧ ∀ a ∈ s, ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path (I a) → (φ a x).move g = φ' a x := by
  simp only [is_renaming_on] at h h'
  choose! g hg using h
  choose! g' hg' using h'
  obtain ⟨k, hk, final_assembly_result⟩ := exists_renaming_from_disjoint_families (u := fun a => g' a * (g a)⁻¹)
    (fun a ha => (hg' a ha).2.1.mul (hg a ha).2.1.action_preserves_membership) hB hB'
  refine ⟨k, hk, fun a ha x hx => ?_⟩
  rw [(hg a ha).2.2 x hx, final_assembly_result a ha _ ((hg a ha).2.1.step_eval_is_monotone hx), ← path_x.move_mul, inv_mul_cancel_right, (hg' a ha).2.2 x hx]

end entropy_decomposition_determinant.divisor_weight_renamings
