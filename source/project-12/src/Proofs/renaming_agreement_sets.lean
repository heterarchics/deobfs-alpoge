module

public import Proofs.empty_module_23

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.divisor_weight_renamings

private theorem agrees_on_finset_iff {I : Finset pair_index_type_entropy_decomposition_determinant} {ω ω' : coordinate_function_space pair_index_type_entropy_decomposition_determinant} : setoid_ker_on_subset I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

private theorem agree_off_iff {I : Finset pair_index_type_entropy_decomposition_determinant} {ω ω' : coordinate_function_space pair_index_type_entropy_decomposition_determinant} : sqrt_2 I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

structure perm_preserves_agreement_sets (g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) (I B : Finset pair_index_type_entropy_decomposition_determinant) : Prop where
  coprime_quadruple_derivative_nonzero : (setoid_ker_on_subset I).move g = setoid_ker_on_subset B
  h_move_eq : (sqrt_2 I).move g = sqrt_2 B

namespace perm_preserves_agreement_sets
variable {g g' : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {I B B' : Finset pair_index_type_entropy_decomposition_determinant}

theorem mul (h' : perm_preserves_agreement_sets g' B B') (h : perm_preserves_agreement_sets g I B) : perm_preserves_agreement_sets (g' * g) I B' :=
  ⟨by rw [tree_node_tree_pullback_submodule.move_mul, h.coprime_quadruple_derivative_nonzero, h'.coprime_quadruple_derivative_nonzero], by rw [tree_node_tree_pullback_submodule.move_mul, h.h_move_eq, h'.h_move_eq]⟩

theorem mem_inv_x (h : perm_preserves_agreement_sets g I B) : perm_preserves_agreement_sets g⁻¹ B I :=
  ⟨by rw [← h.coprime_quadruple_derivative_nonzero, ← tree_node_tree_pullback_submodule.move_mul, inv_mul_cancel, tree_node_tree_pullback_submodule.move_one_eq_id_alt],
    by rw [← h.h_move_eq, ← tree_node_tree_pullback_submodule.move_mul, inv_mul_cancel, tree_node_tree_pullback_submodule.move_one_eq_id_alt]⟩

theorem simple_adapted_is_adapted (h : perm_preserves_agreement_sets g I B) {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path I) : (x.move g).is_valid_path B := hx.move h.coprime_quadruple_derivative_nonzero h.h_move_eq

theorem renaming_ext_iff (h : perm_preserves_agreement_sets g I B) {ω ω' : coordinate_function_space pair_index_type_entropy_decomposition_determinant} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← agrees_on_finset_iff, ← agrees_on_finset_iff, ← h.coprime_quadruple_derivative_nonzero]
  change setoid_ker_on_subset I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [g.symm_apply_apply, g.symm_apply_apply]
end perm_preserves_agreement_sets

section Swap
variable {u : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {B B' : Finset pair_index_type_entropy_decomposition_determinant}

private def transposition_swap (u : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) (B B' : Finset pair_index_type_entropy_decomposition_determinant) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) : coordinate_function_space pair_index_type_entropy_decomposition_determinant :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem renaming_apply_on_Bprime {n : pair_index_type_entropy_decomposition_determinant} (hn : n ∈ B') (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) : transposition_swap u B B' ω n = u ω n :=
  ite_eq_left hn

private theorem renaming_apply_on_B (hd : Disjoint B B') {n : pair_index_type_entropy_decomposition_determinant} (hn : n ∈ B) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) :
    transposition_swap u B B' ω n = u⁻¹ ω n := by
  rw [transposition_swap, ite_eq_right (Finset.disjoint_left.1 hd hn), ite_eq_left hn]

private theorem renaming_apply_outside {n : pair_index_type_entropy_decomposition_determinant} (hn : n ∉ B) (hn' : n ∉ B') (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) :
    transposition_swap u B B' ω n = ω n := by
  rw [transposition_swap, ite_eq_right hn', ite_eq_right hn]

private theorem renaming_apply_involutive (hu : perm_preserves_agreement_sets u B B') (hd : Disjoint B B') :
    Function.Involutive (transposition_swap u B B') := fun ω => funext fun n => by
  by_cases hn' : n ∈ B'
  · rw [renaming_apply_on_Bprime hn', hu.renaming_ext_iff.2 (fun m hm => renaming_apply_on_B hd hm ω) n hn']
    simp
  by_cases hn : n ∈ B
  · rw [renaming_apply_on_B hd hn, hu.mem_inv_x.renaming_ext_iff.2 (fun m hm => renaming_apply_on_Bprime hm ω) n hn]
    simp
  · rw [renaming_apply_outside hn hn', renaming_apply_outside hn hn']

theorem perm_preserves_agreement_sets.renaming_exists_move (hu : perm_preserves_agreement_sets u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path B → x.move h = x.move u := by
  have inv := renaming_apply_involutive hu hd
  have on : ∀ Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant, Y.is_pull_family B → Y.move inv.toPerm = Y.move u := fun Y hY => by
    have of_target : ∀ ω, Y (transposition_swap u B B' ω) (u⁻¹ ω) := fun ω => hY (agrees_on_finset_iff.2 fun n hn => renaming_apply_on_B hd hn ω)
    ext ω ω'
    exact ⟨fun e => Y.trans' (Y.symm' (of_target ω)) (Y.trans' e (of_target ω')),
      fun e => Y.trans' (of_target ω) (Y.trans' e (Y.symm' (of_target ω')))⟩
  have away : (sqrt_2 B).move inv.toPerm = sqrt_2 B' := by
    ext ω ω'
    change sqrt_2 B (transposition_swap u B B' ω) (transposition_swap u B B' ω') ↔ _
    rw [agree_off_iff, agree_off_iff]
    refine ⟨fun e n hn' => ?_, fun e n hn => ?_⟩
    · by_cases hn : n ∈ B
      · refine hu.renaming_ext_iff.1 (fun m hm => ?_) n hn
        simpa only [renaming_apply_on_Bprime hm] using e m (Finset.disjoint_right.1 hd hm)
      · simpa only [renaming_apply_outside hn hn'] using e n hn
    · by_cases hn' : n ∈ B'
      · rw [renaming_apply_on_Bprime hn', renaming_apply_on_Bprime hn']
        exact hu.renaming_ext_iff.2 (fun m hm => e m (Finset.disjoint_left.1 hd hm)) n hn'
      · rw [renaming_apply_outside hn hn', renaming_apply_outside hn hn', e n hn']
  refine ⟨inv.toPerm, ⟨fun ω => agree_off_iff.2 fun n hn => ?_, fun ω ω' e => agrees_on_finset_iff.2 fun n hn => ?_⟩, fun x hx => ?_⟩
  · rw [Finset.notMem_union] at hn
    exact renaming_apply_outside hn.1 hn.2 ω
  · rw [agrees_on_finset_iff] at e
    change transposition_swap u B B' ω n = transposition_swap u B B' ω' n
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [renaming_apply_on_B hd hn, renaming_apply_on_B hd hn]
      exact hu.mem_inv_x.renaming_ext_iff.2 (fun m hm => e m (Finset.mem_union_right _ hm)) n hn
    · rw [renaming_apply_on_Bprime hn, renaming_apply_on_Bprime hn]
      exact hu.renaming_ext_iff.2 (fun m hm => e m (Finset.mem_union_left _ hm)) n hn
  · funext t
    rcases le_or_gt t 0 with ht | ht
    · rw [path_x.move, path_x.move, hx.neg t ht, tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_2, tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_2, away, hu.h_move_eq,
        on (x.mv_to_adjoin B t) le_sup_right]
    · exact on _ (hx.pos t ht)
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {B B' : A → Finset pair_index_type_entropy_decomposition_determinant}

private theorem pairwise_disjoint_renaming_exists (hu : ∀ a ∈ s, perm_preserves_agreement_sets (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.one_2 _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, multi_poly_index_map, e⟩ := ih (fun b hb => hu b (Finset.mem_insert_of_mem hb))
      (fun b hb => hd b (Finset.mem_insert_of_mem hb)) (hs.subset (by simp))
    obtain ⟨h₀, h_renaming, e₀⟩ := (hu a (Finset.mem_insert_self _ _)).renaming_exists_move (hd a (Finset.mem_insert_self _ _))
    have reduced_matrix_construction : ∀ b ∈ s, Disjoint (B a ∪ B' a) (B b ∪ B' b) := fun b hb =>
      hs (by simp) (by simp [hb]) fun eq => ha (eq ▸ hb)
    rw [Finset.biUnion_insert]
    refine ⟨h₀ * h, (h_renaming.mono Finset.subset_union_left).mul (multi_poly_index_map.mono Finset.subset_union_right), fun b hb x hx => ?_⟩
    rw [path_x.move_mul]
    rcases Finset.mem_insert.1 hb with rfl | hb'
    · rw [hx.move_disjoint_support_trivial multi_poly_index_map, e₀ x hx]
      exact (Finset.disjoint_biUnion_left _ _ _).2 fun c hc => (reduced_matrix_construction c hc).symm.mono_right Finset.subset_union_left
    · rw [e b hb' x hx]
      exact ((hu b hb).simple_adapted_is_adapted hx).move_disjoint_support_trivial h_renaming ((reduced_matrix_construction b hb').mono_right Finset.subset_union_right)

theorem pairwise_disjoint_renaming_exists_v2 (hu : ∀ a ∈ s, perm_preserves_agreement_sets (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, is_renaming_perm h ∧ ∀ a ∈ s, ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path (B a) → x.move h = x.move (u a) := by
  obtain ⟨σ, size, -, exists_independent_single_family, fix⟩ := exists_perm_disjoint_image (s.biUnion B') (s.biUnion B)
  obtain ⟨τ, multi_poly_index_map, -, carry⟩ := size_preserving_perm_gives_renaming σ (fun n => congrArg (· + 2) (size n)) _ fix
  have reduced_matrix_construction : ∀ a ∈ s, ∀ b ∈ s, Disjoint (B a) ((B' b).image σ) := fun a ha b hb =>
    exists_independent_single_family.symm.mono ((Finset.subset_biUnion_of_mem B ha).trans Finset.subset_union_left)
      (Finset.image_subset_image (Finset.subset_biUnion_of_mem B' hb))
  obtain ⟨h, h_disjoint_renaming, e⟩ := pairwise_disjoint_renaming_exists (u := fun a => τ * u a) (B' := fun a => (B' a).image σ)
    (fun a ha => perm_preserves_agreement_sets.mul ⟨(carry _).1, (carry _).2⟩ (hu a ha)) (fun a ha => reduced_matrix_construction a ha a ha)
    fun a ha b hb ne => Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_right.2 ⟨hB ha hb ne, reduced_matrix_construction a ha b hb⟩, Finset.disjoint_union_right.2
        ⟨(reduced_matrix_construction b hb a ha).symm, (Finset.disjoint_image σ.injective).2 (hB' ha hb ne)⟩⟩
  refine ⟨τ⁻¹ * h, is_renaming_perm.mul ⟨_, multi_poly_index_map.mem_inv_x⟩ ⟨_, h_disjoint_renaming⟩, fun a ha x hx => ?_⟩
  rw [path_x.move_mul, e a ha x hx, ← path_x.move_mul, inv_mul_cancel_left]

def is_renaming_on (φ : path_x pair_index_type_entropy_decomposition_determinant → path_x pair_index_type_entropy_decomposition_determinant) (I B : Finset pair_index_type_entropy_decomposition_determinant) : Prop :=
  ∃ g, is_renaming_perm g ∧ perm_preserves_agreement_sets g I B ∧ ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path I → φ x = x.move g

namespace is_renaming_on
variable {φ φ' : path_x pair_index_type_entropy_decomposition_determinant → path_x pair_index_type_entropy_decomposition_determinant} {I B B' : Finset pair_index_type_entropy_decomposition_determinant} {x : path_x pair_index_type_entropy_decomposition_determinant}

theorem simple_adapted_is_adapted (h : is_renaming_on φ I B) (hx : x.is_valid_path I) : (φ x).is_valid_path B :=
  let ⟨_, _, carry, e⟩ := h
  e x hx ▸ carry.simple_adapted_is_adapted hx

theorem norm (h : is_renaming_on φ I B) (hx : x.is_valid_path I) : (φ x).norm = x.norm :=
  let ⟨_, multi_poly_index_map, _, e⟩ := h
  e x hx ▸ path_x.exact_normal_structure.norm_perm_invariant_admissible_path_inner_product_2 ⟨I, hx⟩ multi_poly_index_map

theorem comp (h' : is_renaming_on φ' B B') (h : is_renaming_on φ I B) : is_renaming_on (fun x => φ' (φ x)) I B' :=
  let ⟨g, multi_poly_index_map, carry, e⟩ := h
  let ⟨g', separation_reindex, h_bound_30, e'⟩ := h'
  ⟨g' * g, separation_reindex.mul multi_poly_index_map, h_bound_30.mul carry, fun x hx => by
    rw [path_x.move_mul, ← e x hx, ← e' _ (h.simple_adapted_is_adapted hx)]⟩
end is_renaming_on

theorem shift_is_renaming (c : ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) : is_renaming_on (path_x.indicator_embed c) I (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) :=
  let ⟨g, setoid_ker_on_subset, off, e⟩ := exists_move_preserving_setoids c I
  ⟨g.1, g.2, ⟨setoid_ker_on_subset, off⟩, e⟩

theorem move_preserves_relation {m : ℕ} (c : decomposition_data_entropy_decomposition_determinant m) (j : Fin m) (k : Fin (c.q j)) :
    is_renaming_on (path_x.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.coprime_quadruple_derivative_nonzero j k, c.h_move_eq j k⟩, fun _ _ => rfl⟩

theorem exists_global_move_for_pairwise_disjoint {I : A → Finset pair_index_type_entropy_decomposition_determinant} {φ φ' : A → path_x pair_index_type_entropy_decomposition_determinant → path_x pair_index_type_entropy_decomposition_determinant}
    (h : ∀ a ∈ s, is_renaming_on (φ a) (I a) (B a)) (h' : ∀ a ∈ s, is_renaming_on (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, is_renaming_perm g ∧ ∀ a ∈ s, ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path (I a) → (φ a x).move g = φ' a x := by
  choose! g _ carry e using h
  choose! g' _ h_bound_30 e' using h'
  obtain ⟨r, multi_poly_index_map, hr⟩ := pairwise_disjoint_renaming_exists_v2 (u := fun a => g' a * (g a)⁻¹)
    (fun a ha => (h_bound_30 a ha).mul (carry a ha).mem_inv_x) hB hB'
  refine ⟨r, multi_poly_index_map, fun a ha x hx => ?_⟩
  rw [e a ha x hx, hr a ha _ ((carry a ha).simple_adapted_is_adapted hx), ← path_x.move_mul, inv_mul_cancel_right, e' a ha x hx]

end entropy_decomposition_determinant.divisor_weight_renamings
