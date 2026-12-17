module
public import Proofs.assignment_update_restriction

@[expose] public section

noncomputable section
namespace spectral_character_approximation.matrix_word_data.renaming_permutation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

structure renaming_fixes_and_preserves (g : equiv_relabeling_as_monodromy_matrix) (I I' : Finset pair_index_type_entropy_decomposition_determinant) : Prop where
  reindex_2 : Renaming g.1 (I ∪ I')
  keep : ∀ ω, ∀ n ∈ I, g.1 ω n = ω n

variable {g : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant}

theorem renaming_fixes_and_preserves.renaming_inv_fixes_I (h : renaming_fixes_and_preserves g I I') (ω : product_finite_type) : ∀ n ∈ I, g.1.symm ω n = ω n := by
  intro n hn
  have e := h.keep (g.1.symm ω) n hn
  rw [Equiv.apply_symm_apply] at e
  exact e.symm

theorem renaming_fixes_and_preserves.renaming_moves_outside_I_union (h : renaming_fixes_and_preserves g I I') (ω : product_finite_type) {n : pair_index_type_entropy_decomposition_determinant} (hn : n ∉ I ∪ I') : g.1 ω n = ω n :=
  agree_outside_finset.1 (h.reindex_2.1 ω) n hn

theorem renaming_fixes_and_preserves.congr (h : renaming_fixes_and_preserves g I I') {ω ω' : product_finite_type} (hω : ∀ n ∈ I ∪ I', ω n = ω' n) :
    ∀ n ∈ I ∪ I', g.1 ω n = g.1 ω' n :=
  agree_on_finset.1 (h.reindex_2.2 ω ω' (agree_on_finset.2 hω))

theorem renaming_fixes_and_preserves.congruence_symmetric (h : renaming_fixes_and_preserves g I I') {ω ω' : product_finite_type} (hω : ∀ n ∈ I ∪ I', ω n = ω' n) :
    ∀ n ∈ I ∪ I', g.1.symm ω n = g.1.symm ω' n :=
  agree_on_finset.1 (h.reindex_2.renaming_inv.2 ω ω' (agree_on_finset.2 hω))

def shift_erase (h : renaming_fixes_and_preserves g I I') (ω : product_finite_type) : Equiv.Perm (indexed_finite_family I') where
  toFun x := coordinate_projection_probabilistic_independence_bounds I' (g.1 (fin_sum_concat I' ω x))
  invFun x := coordinate_projection_probabilistic_independence_bounds I' (g.1.symm (fin_sum_concat I' ω x))
  left_inv x := by
    have e : ∀ n ∈ I ∪ I', fin_sum_concat I' ω (coordinate_projection_probabilistic_independence_bounds I' (g.1 (fin_sum_concat I' ω x))) n = g.1 (fin_sum_concat I' ω x) n := by
      intro n hn
      by_cases h' : n ∈ I'
      · rw [update_inside_gives_new_value _ _ h']
        rfl
      · have hI : n ∈ I := (Finset.mem_union.1 hn).resolve_right h'
        rw [update_outside_unchanged _ _ h', h.keep _ n hI, update_outside_unchanged _ _ h']
    funext m
    have e' := h.congruence_symmetric e m.1 (Finset.mem_union_right _ m.2)
    show g.1.symm (fin_sum_concat I' ω (coordinate_projection_probabilistic_independence_bounds I' (g.1 (fin_sum_concat I' ω x)))) m.1 = x m
    rw [e', Equiv.symm_apply_apply, update_inside_gives_new_value _ _ m.2]
  right_inv x := by
    have e : ∀ n ∈ I ∪ I', fin_sum_concat I' ω (coordinate_projection_probabilistic_independence_bounds I' (g.1.symm (fin_sum_concat I' ω x))) n = g.1.symm (fin_sum_concat I' ω x) n := by
      intro n hn
      by_cases h' : n ∈ I'
      · rw [update_inside_gives_new_value _ _ h']
        rfl
      · have hI : n ∈ I := (Finset.mem_union.1 hn).resolve_right h'
        rw [update_outside_unchanged _ _ h', h.renaming_inv_fixes_I _ n hI, update_outside_unchanged _ _ h']
    funext m
    have e' := h.congr e m.1 (Finset.mem_union_right _ m.2)
    show g.1 (fin_sum_concat I' ω (coordinate_projection_probabilistic_independence_bounds I' (g.1.symm (fin_sum_concat I' ω x)))) m.1 = x m
    rw [e', Equiv.apply_symm_apply, update_inside_gives_new_value _ _ m.2]

theorem renaming_fixes_and_preserves.restriction_eval_at_index (h : renaming_fixes_and_preserves g I I') (ω : product_finite_type) : coordinate_projection_probabilistic_independence_bounds I' (g.1 ω) = shift_erase h ω (coordinate_projection_probabilistic_independence_bounds I' ω) := by
  show coordinate_projection_probabilistic_independence_bounds I' (g.1 ω) = coordinate_projection_probabilistic_independence_bounds I' (g.1 (fin_sum_concat I' ω (coordinate_projection_probabilistic_independence_bounds I' ω)))
  rw [update_with_restriction_is_identity]

theorem renaming_fixes_and_preserves.restriction_well_defined (h : renaming_fixes_and_preserves g I I') {ω ω' : product_finite_type} (hω : ∀ n ∈ I, ω n = ω' n) : shift_erase h ω = shift_erase h ω' := by
  ext x m
  have e : ∀ n ∈ I ∪ I', fin_sum_concat I' ω x n = fin_sum_concat I' ω' x n := by
    intro n hn
    by_cases h' : n ∈ I'
    · rw [update_inside_gives_new_value _ _ h', update_inside_gives_new_value _ _ h']
    · rw [update_outside_unchanged _ _ h', update_outside_unchanged _ _ h']
      exact hω n ((Finset.mem_union.1 hn).resolve_right h')
  exact congrArg Fin.val (h.congr e m.1 (Finset.mem_union_right _ m.2))

theorem renaming_fixes_and_preserves.evaluation_decomposition_renaming_permutation (h : renaming_fixes_and_preserves g I I') (ω : product_finite_type) : g.1 ω = fin_sum_concat I' ω (shift_erase h ω (coordinate_projection_probabilistic_independence_bounds I' ω)) := by
  funext n
  by_cases h' : n ∈ I'
  · rw [update_inside_gives_new_value _ _ h', ← h.restriction_eval_at_index]
    rfl
  · rw [update_outside_unchanged _ _ h']
    by_cases hI : n ∈ I
    · exact h.keep ω n hI
    · exact h.renaming_moves_outside_I_union ω (by simp [hI, h'])

theorem exists_disjoint_complement {Γ : Type} {T : product_finite_type → Γ} (hT : (partition_block.identity_basis I).Is T) (hg : loc_action g T = T) :
    ∃ I' : Finset pair_index_type_entropy_decomposition_determinant, Disjoint I I' ∧ renaming_fixes_and_preserves g I I' := by
  obtain ⟨S, hS⟩ := (show is_renaming_perm g.1 from g.2)
  refine ⟨S \ I, Finset.disjoint_sdiff, ⟨hS.mono fun n hn => ?_, ?_⟩⟩
  · by_cases h : n ∈ I <;> simp [h, hn]
  · intro ω n hn
    have hk : Setoid.ker T = rescaled_eta I := independent_family_measure.is_iff_ker_eq_independent_family_measure_3.1 hT
    have e : T (g.1 ω) = T ω := by
      have := congrFun hg (g.1 ω)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
      exact this.symm
    have hf : (rescaled_eta I) (g.1 ω) ω := by
      rw [← hk]
      exact e
    exact agree_on_finset.1 hf n hn

theorem renaming_fixes_and_preserves.conj (hg : renaming_fixes_and_preserves g I I') (hI : Disjoint I I') {e : equiv_relabeling_as_monodromy_matrix} {I₂ : Finset pair_index_type_entropy_decomposition_determinant} (he : related_by_perm_on_finset e I' I₂)
    (hd : Disjoint I₂ (I ∪ I')) : renaming_fixes_and_preserves (e * g * e) I I₂ := by
  obtain ⟨τ, hτ, hinv, h_zero_locus_prop, hfix⟩ := he
  have heR := (show related_by_perm_on_finset e I' I₂ from ⟨τ, hτ, hinv, h_zero_locus_prop, hfix⟩).renaming
  have hE : ∀ (ω : product_finite_type) (n : pair_index_type_entropy_decomposition_determinant), e.1 ω n = ω (apply_perm_at_index τ n) := fun ω n => by
    rw [hτ, ← independent_family_measure.perm_self_inverse_independent_family_measure_3 hinv, independent_family_measure.perm_symm_apply_eq]
  have hee : ∀ (ω : product_finite_type) (n : pair_index_type_entropy_decomposition_determinant), e.1 ω (apply_perm_at_index τ n) = ω n := fun ω n => by
    rw [← hE (e.1 ω) n]
    exact congrArg (fun f : equiv_relabeling_as_monodromy_matrix => f.1 ω n) heR.2
  have hoff : ∀ (ω : product_finite_type) (n : pair_index_type_entropy_decomposition_determinant), n ∉ I' ∪ I₂ → e.1 ω n = ω n := fun ω n hn => agree_outside_finset.1 (heR.1.1 ω) n hn
  have hI₂ : ∀ n ∈ I', apply_perm_at_index τ n ∈ I₂ := fun n hn => h_zero_locus_prop ▸ Finset.mem_image_of_mem _ hn
  have hI₁ : ∀ n ∈ I₂, apply_perm_at_index τ n ∈ I' := fun n hn => by
    rw [← h_zero_locus_prop] at hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    rw [hinv]
    exact hk
  have hnI : ∀ n ∈ I, n ∉ I' ∪ I₂ := fun n hn h => by
    rcases Finset.mem_union.1 h with h | h
    · exact Finset.disjoint_left.1 hI hn h
    · exact Finset.disjoint_left.1 hd h (Finset.mem_union_left _ hn)
  have hmul : ∀ ω : product_finite_type, (e * g * e).1 ω = e.1 (g.1 (e.1 ω)) := fun ω => rfl
  refine ⟨renaming_from_conditions (fun ω n hn => ?_) (fun ω ω' h n hn => ?_), fun ω n hn => ?_⟩
  · rw [hmul]
    have hn₂ : n ∉ I₂ := fun h => hn (Finset.mem_union_right _ h)
    have h_infinite_place_3 : n ∉ I := fun h => hn (Finset.mem_union_left _ h)
    by_cases h₁ : n ∈ I'
    · have hm : apply_perm_at_index τ n ∉ I ∪ I' := Finset.disjoint_left.1 hd (hI₂ n h₁)
      rw [hE, hg.renaming_moves_outside_I_union _ hm, hee]
    · have hn' : n ∉ I' ∪ I₂ := by simp [h₁, hn₂]
      rw [hoff _ n hn', hg.renaming_moves_outside_I_union  _ (by simp [h_infinite_place_3, h₁]), hoff _ n hn']
  · have h1 : ∀ k ∈ I ∪ I', e.1 ω k = e.1 ω' k := by
      intro k hk
      rcases Finset.mem_union.1 hk with hk | hk
      · rw [hoff _ k (hnI k hk), hoff _ k (hnI k hk)]
        exact h k (Finset.mem_union_left _ hk)
      · rw [hE, hE]
        exact h _ (Finset.mem_union_right _ (hI₂ k hk))
    have h2 := hg.congr h1
    rw [hmul, hmul]
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [hoff _ n (hnI n hn), hoff _ n (hnI n hn)]
      exact h2 n (Finset.mem_union_left _ hn)
    · rw [hE, hE]
      exact h2 _ (Finset.mem_union_right _ (hI₁ n hn))
  · rw [hmul, hoff _ n (hnI n hn), hg.keep _ n hn, hoff _ n (hnI n hn)]

end spectral_character_approximation.matrix_word_data.renaming_permutation
