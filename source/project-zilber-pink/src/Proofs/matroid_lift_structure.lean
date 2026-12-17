module

public import Proofs.group_action_on_subspaces
import Proofs.low_submodule_properties

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space submodule_lattice_lift
set_option warn.classDefReducibility false
universe u

namespace ring_like_structure_on_relation

structure reduction_data_field_valuation_galois (T : ring_like_structure_on_relation) (K : Type) [Field K] where
  M : finite_strict_complete_distance.{0} K
  mass : M.lift_sum_formula = 1
  ρ : ∀ {ι : Type} [Fintype ι], T.Sub ι →o M.Sub ι
  surj : ∀ {ι} [Fintype ι] (B : M.Sub ι), ∃ S ∈ T.C ι, S ≤ T.o.pow ι ∧ ρ S = B
  log_cubed_bound_4 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → finite_strict_complete_distance.theta_log_map (M := M) (ρ S) = T.rank_in_subset S
  h_shift_join_rho : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ρ (T.holds_for_small_eta 1 S) = ρ S
  h_pow_le_condition : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ S' ∈ T.C ι, S' ≤ T.o.pow ι →
    ρ (S ⊔ S') = ρ S ⊔ ρ S'
  term_jhfeno : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ρ (S.map t) = (ρ S).map (matrix_map_int_to_ring K t)
  h_matrix_bound_2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
      ρ (T.holds_for_small_eta 1 S ⊓ (T.holds_for_small_eta 1 B).preimage_2 t) = ρ S ⊓ (ρ B).preimage_2 (matrix_map_int_to_ring K t)
  convexity_condition : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ B ∈ T.C κ,
    B ≤ T.o.pow κ →
    ρ (S.sum_submodule B) = ((ρ S).sum_submodule (ρ B) : M.Sub (ι ⊕ κ))

section section_ctx_7
variable {T : ring_like_structure_on_relation} {K : Type} [Field K] {ι : Type} [Fintype ι]

private def zmod_char_group_homomorphism (l : Lift T K) : T.Sub ι →o l.M.Sub ι where
  toFun S := sSup {X | l.above X ≤ T.holds_for_small_eta 1 S}
  monotone' _ _ h := sSup_le_sSup fun _ hX => hX.trans (sup_le_sup_right h _)

private theorem above_of_lift_recovers_closure (l : Lift T K) {S : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    l.above (zmod_char_group_homomorphism l S) = T.holds_for_small_eta 1 S := by
  obtain ⟨X, hX⟩ := (l.range (T.holds_for_small_eta 1 S)).2 ⟨sub_one_mem_C hS, le_sup_right, sub_one_le_o_pow ho⟩
  have e : sSup {Y | l.above Y ≤ T.holds_for_small_eta 1 S} = X :=
    le_antisymm (sSup_le fun Y hY => l.above.le_iff_le.1 ((show l.above Y ≤ _ from hY).trans hX.ge))
      (le_sSup hX.le)
  exact (congrArg l.above e).trans hX
private def lift_to_lift_structure_shift_lift_convexity_3 (l : Lift T K) : T.reduction_data_field_valuation_galois K where
  M := l.M
  mass := l.lift_sum_formula
  ρ := zmod_char_group_homomorphism l
  surj B := ⟨l.above B, l.lift_zero_mem B, l.above_le_top_pow B,
    l.above.injective ((above_of_lift_recovers_closure l (l.lift_zero_mem B) (l.above_le_top_pow B)).trans (sub_one_eq_self_of_low_le (l.low_bound_le_K_component B)))⟩
  log_cubed_bound_4 S hS ho := by rw [l.theta_log_map, above_of_lift_recovers_closure l hS ho, rank_in_subset, holds_for_small_eta, T.rel_sup_right_eq_submodule_relation_properties, rank_in_subset]
  h_shift_join_rho S hS ho := l.above.injective <| by
    rw [above_of_lift_recovers_closure l (sub_one_mem_C hS) (sub_one_le_o_pow ho), above_of_lift_recovers_closure l hS ho]
    exact sub_one_eq_self_of_low_le le_sup_right
  h_pow_le_condition {ι} _ S hS ho S' hS' ho' := l.above.injective <| by
    rw [above_of_lift_recovers_closure l ((T.C ι).sup_mem hS hS') (sup_le ho ho'), l.lift_sub_sup, above_of_lift_recovers_closure l hS ho,
      above_of_lift_recovers_closure l hS' ho']
    exact sup_sup_distrib_right _ _ _
  term_jhfeno t S hS ho := l.above.injective <| by
    rw [above_of_lift_recovers_closure l (T.map_preserves t S hS) (map_le_o_pow t ho), l.map, above_of_lift_recovers_closure l hS ho, holds_for_small_eta, holds_for_small_eta,
      matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity,
      sup_assoc, sup_eq_right.2 (low_map_le_low t)]
  h_matrix_bound_2 t S hS ho B hB ho' := l.above.injective <| by
    rw [above_of_lift_recovers_closure l (T.inf_map_2 t _ (sub_one_mem_C hS) _ (sub_one_mem_C hB)) (inf_le_of_left_le (sub_one_le_o_pow ho)),
      l.lift_sub_inf, l.comap, above_of_lift_recovers_closure l hS ho, above_of_lift_recovers_closure l hB ho', ← inf_assoc,
      inf_eq_left.2 (inf_le_of_left_le (sub_one_le_o_pow ho))]
    exact sub_one_eq_self_of_low_le (le_inf le_sup_right (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 ((low_map_le_low t).trans le_sup_right)))
  convexity_condition S hS ho B hB ho' := l.above.injective <| by
    rw [above_of_lift_recovers_closure l (T.sum_submodule_mem_2 S hS B hB) (sub_pow_sum_le ho ho'), l.above_compatible_with_wedging, above_of_lift_recovers_closure l hS ho,
      above_of_lift_recovers_closure l hB ho', holds_for_small_eta, holds_for_small_eta, holds_for_small_eta, matroid_structure_entropy_decomposition_determinant_4.Sub.tensor_sup_distrib, ← low_sum_eq]
end section_ctx_7

theorem lift_exists_rational (T : ring_like_structure_on_relation) (h : T.scalar_map_trivial_property) : Nonempty (T.reduction_data_field_valuation_galois ℚ) :=
  (lift_to_rational_nonempty h).map lift_to_lift_structure_shift_lift_convexity_3
theorem nonempty_lift_over_zmod (T : ring_like_structure_on_relation) (P : ℕ) [Fact P.Prime] (h : T.scalar_map_padic_val_property P) :
    Nonempty (T.reduction_data_field_valuation_galois (ZMod P)) :=
  (lift_to_zmod_nonempty P h).map lift_to_lift_structure_shift_lift_convexity_3
namespace reduction_data_field_valuation_galois
variable {T : ring_like_structure_on_relation} {K : Type} [Field K] (r : T.reduction_data_field_valuation_galois K) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rho_of_top_is_top : r.ρ (T.o.pow ι) = ⊤ := by
  obtain ⟨S, -, hS, e⟩ := r.surj (⊤ : r.M.Sub ι)
  exact top_le_iff.1 (e.ge.trans (r.ρ.monotone hS))
theorem relation_preserved_under_lift {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.M.rel (r.ρ S) (r.ρ S') = T.rel S (T.holds_for_small_eta 1 S') := by
  have e : T.rel (S ⊔ T.holds_for_small_eta 1 S') (low T ι) =
      T.rel S (T.holds_for_small_eta 1 S') + T.rel (T.holds_for_small_eta 1 S') (low T ι) := by
    rw [T.rel_add (B := T.holds_for_small_eta 1 S') le_sup_right le_sup_right, T.rel_sup_right_eq_submodule_relation_properties]
  have fin := rel_low_ne_infty (sup_le ho (sub_one_le_o_pow ho'))
  rw [e, ENNReal.add_ne_top] at fin
  have l1 := r.log_cubed_bound_4 _ ((T.C ι).sup_mem hS hS') (sup_le ho ho')
  rw [r.h_pow_le_condition S hS ho S' hS' ho'] at l1
  rw [holds_for_small_eta] at e fin ⊢
  rw [← ENNReal.toReal_eq_toReal_iff' (finite_strict_complete_distance.rel_C_L_finite _ _) fin.1, finite_strict_complete_distance.rel_toReal_eq_rel,
    valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_3,
    finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, l1, r.log_cubed_bound_4 S' hS' ho', rank_in_subset, rank_in_subset, ← T.rel_sup_right_eq_submodule_relation_properties S',
    ← T.rel_sup_right_eq_submodule_relation_properties (S ⊔ S'),
    sup_assoc, e, ENNReal.toReal_add fin.1 fin.2, add_sub_cancel_right]
private theorem rho_of_bot_is_bot : r.ρ (⊥ : T.Sub ι) = ⊥ := by
  have h := r.log_cubed_bound_4 _ (T.bot_mem' ι) bot_le
  rw [bottom_is_valid.2, finite_strict_complete_distance.theta_log_map, ENNReal.toReal_eq_zero_iff] at h
  exact le_bot_iff.1 (r.M.strict (h.resolve_right (finite_strict_complete_distance.rel_C_L_finite _ _)))
private theorem rho_preserves_finset_sup (s : Finset κ) (f : κ → T.Sub ι)
    (h : ∀ i, f i ∈ T.C ι ∧ f i ≤ T.o.pow ι) :
    r.ρ (s.sup f) = s.sup (r.ρ ∘ f) ∧ s.sup f ∈ T.C ι ∧ s.sup f ≤ T.o.pow ι := by
  classical
  refine Finset.induction_on s ?_ fun i s _ ih => ?_
  · rw [Finset.sup_empty, Finset.sup_empty]
    exact ⟨r.rho_of_bot_is_bot, T.bot_mem' ι, bot_le⟩
  rw [Finset.sup_insert, Finset.sup_insert, r.h_pow_le_condition _ (h i).1 (h i).2 _ ih.2.1 ih.2.2, ih.1]
  exact ⟨rfl, (T.C ι).sup_mem (h i).1 ih.2.1, sup_le (h i).2 ih.2.2⟩
theorem rho_commutes_with_matrix_combination (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit}
    (h : ∀ i, V i ∈ T.C Unit ∧ V i ≤ T.o.pow Unit) :
    r.ρ (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v V) = matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image (matrix_map_int_to_ring K v) fun i => r.ρ (V i) := by
  exact (r.rho_preserves_finset_sup _ _ fun i => ⟨T.map_preserves _ _ (h i).1, map_le_o_pow _ (h i).2⟩).1.trans
    (Finset.sup_congr rfl fun i _ => r.term_jhfeno _ _ (h i).1 (h i).2)
section group_action_on_matroid
variable {Γ : Type} [Group Γ] (a : T.group_action_on_matroid Γ) (g : Γ) {S S' : T.Sub ι}

private theorem app_g_bounded_by_top (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g S ≤ T.o.pow ι :=
  a.o g ι ▸ (a.iff_not_succ g hS pow_in_class).2 ho
private theorem app_commutes_with_index_one (hS : S ∈ T.C ι) : a.app g (T.holds_for_small_eta 1 S) = T.holds_for_small_eta 1 (a.app g S) := by
  rw [holds_for_small_eta, holds_for_small_eta, a.sup g S hS _ (T.power_in_span 1 _ pow_in_class), a.smul_pow_decomposition]
private theorem rho_monotone_under_app (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι)
    (h : r.ρ S ≤ r.ρ S') : r.ρ (a.app g S) ≤ r.ρ (a.app g S') := by
  refine r.M.strict ((r.relation_preserved_under_lift (a.mem g S hS) (app_g_bounded_by_top a g hS ho) (a.mem g S' hS')
    (app_g_bounded_by_top a g hS' ho')).trans
      (T.rel_zero_of_le (((a.iff_not_succ g hS (sub_one_mem_C hS')).2 ?_).trans_eq (app_commutes_with_index_one a g hS'))))
  exact T.strict ((r.relation_preserved_under_lift hS ho hS' ho').symm.trans (r.M.rel_zero_of_le h))
private def teichmuller_downward (B : r.M.Sub ι) : r.M.Sub ι := r.ρ (a.app g (r.surj B).choose)

private theorem rho_eq_on_chain (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    r.teichmuller_downward a g (r.ρ S) = r.ρ (a.app g S) := by
  obtain ⟨h0, h_o_nonneg, e⟩ := (r.surj (r.ρ S)).choose_spec
  exact le_antisymm (r.rho_monotone_under_app a g h0 h_o_nonneg hS ho e.le) (r.rho_monotone_under_app a g hS ho h0 h_o_nonneg e.ge)
private theorem induced_map_sends_top_to_top : r.teichmuller_downward a g (⊤ : r.M.Sub ι) = ⊤ := by
  rw [← r.rho_of_top_is_top, r.rho_eq_on_chain a g pow_in_class le_rfl, a.o]
private theorem induced_map_sends_bot_to_bot : r.teichmuller_downward a g (⊥ : r.M.Sub ι) = ⊥ := by
  rw [← r.rho_of_bot_is_bot, r.rho_eq_on_chain a g (T.bot_mem' ι) bot_le, a.bot_2]
private theorem restrict_sup (X Y : r.M.Sub ι) : r.teichmuller_downward a g (X ⊔ Y) = r.teichmuller_downward a g X ⊔ r.teichmuller_downward a g Y := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨S', hS', ho', rfl⟩ := r.surj Y
  rw [← r.h_pow_le_condition S hS ho S' hS' ho', r.rho_eq_on_chain a g ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    r.rho_eq_on_chain a g hS ho, r.rho_eq_on_chain a g hS' ho', a.sup g S hS S' hS',
    r.h_pow_le_condition _ (a.mem g S hS) (app_g_bounded_by_top a g hS ho) _ (a.mem g S' hS') (app_g_bounded_by_top a g hS' ho')]
private theorem restrict_map_matrix (t : Matrix κ ι ℤ) (X : r.M.Sub ι) :
    r.teichmuller_downward a g (X.map (matrix_map_int_to_ring K t)) = (r.teichmuller_downward a g X).map (matrix_map_int_to_ring K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  rw [← r.term_jhfeno t S hS ho, r.rho_eq_on_chain a g (T.map_preserves t S hS) (map_le_o_pow t ho), r.rho_eq_on_chain a g hS ho,
    a.map g t S hS, r.term_jhfeno t _ (a.mem g S hS) (app_g_bounded_by_top a g hS ho)]
private theorem commutes_with_comap_induced_map_on_submodules (t : Matrix κ ι ℤ) (X : r.M.Sub ι) (Y : r.M.Sub κ) :
    r.teichmuller_downward a g (X ⊓ Y.preimage_2 (matrix_map_int_to_ring K t)) = r.teichmuller_downward a g X ⊓ (r.teichmuller_downward a g Y).preimage_2 (matrix_map_int_to_ring K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨B, hB, ho', rfl⟩ := r.surj Y
  rw [← r.h_matrix_bound_2 t S hS ho B hB ho',
    r.rho_eq_on_chain a g (T.inf_map_2 t _ (sub_one_mem_C hS) _ (sub_one_mem_C hB)) (inf_le_of_left_le (sub_one_le_o_pow ho)),
    r.rho_eq_on_chain a g hS ho, r.rho_eq_on_chain a g hB ho', a.inf_map_2 g t _ (sub_one_mem_C hS) _ (sub_one_mem_C hB),
    app_commutes_with_index_one a g hS, app_commutes_with_index_one a g hB,
    r.h_matrix_bound_2 t _ (a.mem g S hS) (app_g_bounded_by_top a g hS ho) _ (a.mem g B hB) (app_g_bounded_by_top a g hB ho')]
private theorem restrict_inf_x (X Y : r.M.Sub ι) : r.teichmuller_downward a g (X ⊓ Y) = r.teichmuller_downward a g X ⊓ r.teichmuller_downward a g Y := by
  classical
  have e : matrix_map_int_to_ring K (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have h := r.commutes_with_comap_induced_map_on_submodules a g 1 X Y
  rwa [e, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection] at h
private theorem restrict_comap_matrix (t : Matrix κ ι ℤ) (Y : r.M.Sub κ) :
    r.teichmuller_downward a g (Y.preimage_2 (matrix_map_int_to_ring K t)) = (r.teichmuller_downward a g Y).preimage_2 (matrix_map_int_to_ring K t) := by
  simpa only [top_inf_eq, r.induced_map_sends_top_to_top] using r.commutes_with_comap_induced_map_on_submodules a g t ⊤ Y
end group_action_on_matroid

theorem pi_group_action_lift (hK : Function.Surjective (Int.cast : ℤ → K)) {Γ : Type} [Group Γ]
    (a : T.group_action_on_matroid Γ) :
    ∃ b : matroid_structure_entropy_decomposition_determinant_4.group_action_on_matroid Γ r.M.tomatroid_structure_entropy_decomposition_determinant_4,
      (∀ g ι [Fintype ι] (B : r.M.Sub ι), finite_strict_complete_distance.theta_log_map (M := r.M) ((b.hom g).app ι B) = finite_strict_complete_distance.theta_log_map B) ∧
      ∀ g ι [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
        (b.hom g).app ι (r.ρ S) = r.ρ (a.app g S) := by
  have lift : ∀ {ι κ} (t : Matrix κ ι K), ∃ t' : Matrix κ ι ℤ, matrix_map_int_to_ring K t' = t := fun t =>
    ⟨fun i j => (hK (t i j)).choose, Matrix.ext fun i j => (hK (t i j)).choose_spec⟩
  let hom : Γ → r.M.tomatroid_structure_entropy_decomposition_determinant_4.Hom r.M.tomatroid_structure_entropy_decomposition_determinant_4 := fun g =>
    { app := fun ι _ =>
        { toFun := r.teichmuller_downward a g
          map_sup' := r.restrict_sup a g
          map_inf' := r.restrict_inf_x a g
          map_top' := r.induced_map_sends_top_to_top a g
          map_bot' := r.induced_map_sends_bot_to_bot a g }
      eval_map_commutes_group_action_estimates := fun t X => by
        obtain ⟨t', rfl⟩ := lift t
        exact r.restrict_map_matrix a g t' X
      reindex_t_app := fun t Y => by
        obtain ⟨t', rfl⟩ := lift t
        exact r.restrict_comap_matrix a g t' Y }
  refine ⟨⟨hom, fun ι _ B => ?_, fun g h ι _ B => ?_⟩, fun g ι _ B => ?_,
    fun g ι _ S hS ho => r.rho_eq_on_chain a g hS ho⟩
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    exact (r.rho_eq_on_chain a 1 hS ho).trans (congrArg r.ρ (a.one S hS))
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    show r.teichmuller_downward a (g * h) (r.ρ S) = r.teichmuller_downward a g (r.teichmuller_downward a h (r.ρ S))
    rw [r.rho_eq_on_chain a _ hS ho, r.rho_eq_on_chain a h hS ho, r.rho_eq_on_chain a g (a.mem h S hS) (app_g_bounded_by_top a h hS ho),
      a.mul g h S hS]
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    show finite_strict_complete_distance.theta_log_map (r.teichmuller_downward a g (r.ρ S)) = _
    rw [r.rho_eq_on_chain a g hS ho, r.log_cubed_bound_4 _ (a.mem g S hS) (app_g_bounded_by_top a g hS ho), r.log_cubed_bound_4 S hS ho, rank_in_subset, rank_in_subset,
      ← a.rel g S hS _ (T.power_in_span 1 _ pow_in_class), a.smul_pow_decomposition]
end reduction_data_field_valuation_galois
end ring_like_structure_on_relation

end entropy_decomposition_determinant
