import Proofs.sl2_triple_lie_algebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT
open Matrix almost_complex_lattice_automorphic.Lie LieAlgebra LieModule LieSubalgebra Finset
open almost_complex_lattice_automorphic.E (commute_int_cast_ad fiber_image_set_finite_branch_covering)

theorem opaque_composition_claim (gaussian_sum_modulus : abelian_or_exceptional_root_system) (product_height : m_property) : E.main_lie_classification_prop := by
  intro 𝔤 _ _ _ _ H r b 𝔰 _ _ _ _ H' r' b' f 𝓜 f_i_nonzero vanishing_condition_set hM ⟨x₀, m₀, c₀⟩ modified_derivative_sequence
  classical
  have proper_subgroup_existence := injective_map_on_simple_algebra f_i_nonzero
  replace vanishing_condition_set : ∀ z ∈ H', f z ∈ H := fun z m => vanishing_condition_set ⟨z, m, rfl⟩
  have := b.isLieAbelian_cartan
  have ad_orthogonality : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0 := fun x u y v => congrArg Subtype.val (trivial_lie_zero H H ⟨x, u⟩ ⟨y, v⟩)
  obtain ⟨I, _, B, w, W⟩ := exists_weight_data b
  obtain ⟨J, _, B', w', W'⟩ := exists_weight_data b'
  choose z a using fun x : 𝓜 => normalizer_element_has_weight (b' := b') proper_subgroup_existence (hM _ x.2).2.2 fun z m => ad_orthogonality _ (hM _ x.2).1 _ (vanishing_condition_set z m)
  choose q q_bracket_bound pm_identity using fun x => (a x).min (b' := b') proper_subgroup_existence (hM _ x.2).2.1
  choose p p1 p2 using fun x : 𝓜 => local_chart_independence_structure.min (b' := b) (f := LieHom.id) (z := ⟨x, (hM _ x.2).1⟩) (fun _ _ => id) (fun _ => rfl)
    (hM _ x.2).2.1
  replace modified_derivative_sequence : ¬ Ab b'.A (Set.range q) := fun ⟨ϖ, m, t⟩ => modified_derivative_sequence ⟨ϖ, m, fun μ ⟨x, k, l⟩ => t μ ⟨⟨x, k⟩, funext fun i =>
    Int.cast_injective (smul_left_injective ℂ ((map_ne_zero_iff f proper_subgroup_existence).2 (b'.sl2 i).e_ne_zero) ((q_bracket_bound ⟨x, k⟩ i ▸ ((a ⟨x, k⟩).eval_shifted i).1
      :).symm.trans ((l i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm)))⟩⟩
  have q0 : q ⟨x₀, m₀⟩ ≠ 0 := fun e => c₀ (mem_iff_ad_zero.2 fun y => (a ⟨x₀, m₀⟩ y).trans (by
    simp [W'.is_lift_unique (x := z ⟨x₀, m₀⟩) fun i => by simp [q_bracket_bound _ i, e]]))
  have p0 : p ⟨x₀, m₀⟩ ≠ 0 := fun e => c₀ ((show x₀ = 0 from congrArg Subtype.val (W.is_lift_unique (x := ⟨x₀, (hM _ m₀).1⟩) fun i =>
    (p1 ⟨x₀, m₀⟩ i).trans (by simp [e]))) ▸ zero_mem _)
  have T' := transfer_relation_c ((gaussian_sum_modulus _ _ _ (base_supp_surjective b') (Set.forall_mem_range.2 pm_identity) ⟨_, ⟨_, rfl⟩, q0⟩).resolve_left modified_derivative_sequence)
  obtain ⟨N', h'⟩ := exists_positive_definite_form (base_supp_surjective b') T'.1
  have key : ∀ ϖ, is_fundamental_weight b.A ϖ → ∃ x, q x ≠ 0 ∧ ¬ paired_relation_structure b.A ϖ (p x) := fun ϖ m => by_contra fun n => by
    obtain ⟨h_param_17, l, k⟩ := lift_zmod_equidistribution_approximation (b' := b') proper_subgroup_existence product_height vanishing_condition_set (T'.2.1.choose 0) m
    have : ∀ x, paired_relation_structure b'.A h_param_17 (q x) := fun x => (em (q x = 0)).elim (fun e _ _ _ _ => by simp [e]) fun e =>
      k _ _ _ _ (a x) (p1 x) (q_bracket_bound x) (by_contra fun t => n ⟨x, e, t⟩)
    exact modified_derivative_sequence ⟨h_param_17, ⟨l, h'.transpose_preserves_dominant_weight_condition (this _) q0⟩, Set.forall_mem_range.2 this⟩
  have le_add_dup : ¬ Ab b.A (Set.range p) := fun ⟨ϖ, m, t⟩ => (key ϖ m).elim fun x k => k.2 (t _ ⟨x, rfl⟩)
  have T := transfer_relation_c ((gaussian_sum_modulus _ _ _ (base_supp_surjective b) (Set.forall_mem_range.2 p2) ⟨_, ⟨_, rfl⟩, p0⟩).resolve_left le_add_dup)
  obtain ⟨N, h⟩ := exists_positive_definite_form (base_supp_surjective b) T.1
  obtain ⟨x, n, o⟩ : ∃ x, q x ≠ 0 ∧ (N (p x) (p x) = 1 ∨ (N (p x) (p x) ≤ 3 / 2 ∧ ∀ q, N q q ≤ 1 → q = 0) ∧
      Fintype.card (Fin r) ≤ 7 ∧ (b.A.map (Int.cast : ℤ → ZMod 2)).rank ≤ 6) := by
    obtain ⟨y, ϖ, e, e'⟩ | ⟨l, t, k⟩ := T.2.2.2
    · have u := h.scaling_factor_existence y ϖ
      rw [e, e', map_smul, LinearMap.smul_apply, two_smul] at u
      replace u : N ϖ ϖ = 1 := by push_cast at u; linarith
      exact (key ϖ ⟨fun z => by simp [z] at u, T.1.symm ▸ h.mu_is (u.trans_lt one_lt_two)⟩).imp fun x k =>
        ⟨k.1, .inl (h.bound_scaled_by_degree u (p2 x) k.2)⟩
    · refine ⟨_, q0, .inr ⟨⟨(h.swap_limit t (p2 _)).elim (fun e => by linarith) fun e => ?_, fun v u => h.integrable_zero_2
        ((h.swap_limit t (h.mu_is (u.trans_lt one_lt_two))).elim Eq.le fun e => ?_)⟩, l, k⟩⟩ <;> push_cast at e <;> linarith [e.1, e.2]
  obtain ⟨⟨S, s1, s2⟩, y, one_le_y_x, y2⟩ := h'.exists_finset_orthogonal_to_p T' (pm_identity x) n
  obtain ⟨F, E, e⟩ := pair_shift proper_subgroup_existence h h' vanishing_condition_set W (a x) (p1 x) (q_bracket_bound x) one_le_y_x y2 (o.imp_right And.left)
  have scaled_matrix_entry_expansion : 6 ≤ Module.finrank ℂ ↥(f.range.toSubmodule ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) 1) := by
    refine (s1.trans (card_le_card_of_surjOn (s := {j | w' j ⬝ᵥ q x = 1}) w' fun v m => (W'.ex (s2 v m).1).elim fun j e =>
      ⟨j, mem_filter.2 ⟨mem_univ j, e ▸ (s2 v m).2⟩, e⟩)).trans ?_
    rw [← Fintype.card_subtype, ← finrank_span_eq_card ((B'.linearIndependent.comp _ Subtype.val_injective).map' f.toLinearMap
      (LinearMap.ker_eq_bot.2 proper_subgroup_existence))]
    exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨f.mem_range_self _,
      Module.End.mem_eigenspace_iff.2 ((a x _).trans ((congrArg f (W'.span_covers_top _ j)).trans (by
        rw [(q_bracket_bound x).height_sum_le_bounded_arithmetic_instances_3, j.2, map_smul, Int.cast_one]; rfl)))⟩))
  refine ⟨T.1, (h'.exists_large_finset_of_special_vectors T').1.trans (finrank_H_eq_card_index b').ge, fun y m => (fiber_norm_scaling proper_subgroup_existence h h' W E fun i => ad_orthogonality _ (vanishing_condition_set _ (b'.h' i).2) _ m).1,
    fun y k => (fiber_norm_scaling proper_subgroup_existence h h' W E fun i => k _ (b'.h' i).2).2, x, x.2, ?_⟩
  rcases o with o | o
  · obtain ⟨⟨t, k⟩, ν, m, l, l'⟩ := exists_niilpotent_element_with_eigenvalue_condition proper_subgroup_existence h h' W E (p1 x) o (fun z => n (funext fun i => Int.cast_injective (α := ℂ)
      ((q_bracket_bound x i).symm.trans (z ▸ E.ac _ _ _ (a x) (p1 x) i)))) (e o)
    refine ⟨ν, m, l, (Submodule.finrank_eq_zero.2 (eq_bot_iff.2 fun y u => ?_)).trans_lt (scaled_matrix_entry_expansion.trans_lt' (by omega)), .inl ⟨⟨t, k⟩, l'⟩⟩
    exact (one_smul ℂ y).symm.trans ((Module.End.mem_eigenspace_iff.1 u.2).symm.trans (k ▸ (Submodule.mem_iInf _).1 u.1 t :))
  · obtain ⟨k, ν, m, l, l'⟩ := finrank_eigenspace_bound_and_ker_condition proper_subgroup_existence h h' W E T' o.2.1 o.1.2 o.2.2 (p1 x)
    exact ⟨ν, m, l, k.trans_le scaled_matrix_entry_expansion, .inr ⟨l', (finrank_H_eq_card_index b).trans_le o.2.1⟩⟩

end almost_complex_lattice_automorphic.LT
