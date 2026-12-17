module

public import Proofs.group_action_subspaces
import Proofs.lattice_submodule_lift

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space submodule_lattice_lift
set_option warn.classDefReducibility false
universe u

namespace ring_like_structure_on_relation

structure lift_structure_shift_lift_convexity_2 (T : ring_like_structure_on_relation) (K : Type) [Field K] where
  M : finite_strict_complete_distance.{0} K
  mass : M.top_val = 1
  ρ : ∀ {ι : Type} [Fintype ι], T.Sub ι →o M.Sub ι
  surj : ∀ {ι} [Fintype ι] (B : M.Sub ι), ∃ S ∈ T.C ι, S ≤ T.o.pow ι ∧ ρ S = B
  log_cubed_bound_3 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → finite_strict_complete_distance.log_cubed_bound (M := M) (ρ S) = T.rank_in_subset S
  h_shift_join_rho : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ρ (T.shift_join 1 S) = ρ S
  h_pow_le_condition : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ S' ∈ T.C ι, S' ≤ T.o.pow ι →
    ρ (S ⊔ S') = ρ S ⊔ ρ S'
  term_ejvakb : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ρ (S.map t) = (ρ S).map (matrix_map_int_to_ring K t)
  h_matrix_bound : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
      ρ (T.shift_join 1 S ⊓ (T.shift_join 1 B).reindex_T t) = ρ S ⊓ (ρ B).reindex_T (matrix_map_int_to_ring K t)
  convexity_condition : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
    ρ (S.Sub_sum B) = ((ρ S).Sub_sum (ρ B) : M.Sub (ι ⊕ κ))

section section_ctx_2
variable {T : ring_like_structure_on_relation} {K : Type} [Field K] {ι : Type} [Fintype ι]

private def mk_word (l : Lift T K) : T.Sub ι →o l.M.Sub ι where
  toFun S := sSup {X | l.above X ≤ T.shift_join 1 S}
  monotone' _ _ h := sSup_le_sSup fun _ hX => hX.trans (sup_le_sup_right h _)

private theorem above_galois (l : Lift T K) {S : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    l.above (mk_word l S) = T.shift_join 1 S := by
  obtain ⟨X, hX⟩ := (l.range (T.shift_join 1 S)).2 ⟨sub_one_mem_C hS, le_sup_right, sub_one_le_o_pow ho⟩
  have e : mk_word l S = X := le_antisymm (sSup_le fun Y hY => l.above.le_iff_le.1 (hX ▸ hY)) (le_sSup hX.le)
  rw [e, hX]

private def lift_to_lift_structure_shift_lift_convexity_2 (l : Lift T K) : T.lift_structure_shift_lift_convexity_2 K where
  M := l.M
  mass := l.top_val
  ρ := mk_word l
  surj B := ⟨l.above B, l.mem_2 B, l.above_le_top_pow B,
    l.above.injective ((above_galois l (l.mem_2 B) (l.above_le_top_pow B)).trans (sub_one_eq_self_of_low_le (l.low_le_K B)))⟩
  log_cubed_bound_3 S hS ho := by rw [l.log_cubed_bound, above_galois l hS ho, rank_in_subset, shift_join, T.rel_sup_right, rank_in_subset]
  h_shift_join_rho S hS ho := l.above.injective <| by
    rw [above_galois l (sub_one_mem_C hS) (sub_one_le_o_pow ho), above_galois l hS ho]
    exact sub_one_eq_self_of_low_le le_sup_right
  h_pow_le_condition {ι} _ S hS ho S' hS' ho' := l.above.injective <| by
    rw [above_galois l ((T.C ι).sup_mem hS hS') (sup_le ho ho'), l.lift_sub_sup, above_galois l hS ho, above_galois l hS' ho']
    exact sup_sup_distrib_right _ _ _
  term_ejvakb t S hS ho := l.above.injective <| by
    rw [above_galois l (T.map_preserves t S hS) (map_le_o_pow t ho), l.map, above_galois l hS ho, shift_join, shift_join, matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2,
      sup_assoc, sup_eq_right.2 (low_map_le_low t)]
  h_matrix_bound t S hS ho B hB ho' := l.above.injective <| by
    rw [above_galois l (T.inf_map_2 t _ (sub_one_mem_C hS) _ (sub_one_mem_C hB)) (inf_le_of_left_le (sub_one_le_o_pow ho)), l.lift_sub_inf,
      l.comap, above_galois l hS ho, above_galois l hB ho', ← inf_assoc, inf_eq_left.2 (inf_le_of_left_le (sub_one_le_o_pow ho))]
    exact sub_one_eq_self_of_low_le (le_inf le_sup_right (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap.1 ((low_map_le_low t).trans le_sup_right)))
  convexity_condition S hS ho B hB ho' := l.above.injective <| by
    rw [above_galois l (T.sum_submodule_mem_2 S hS B hB) (join_le_o_pow_sum ho ho'), l.above_sum_commutes, above_galois l hS ho,
      above_galois l hB ho', shift_join, shift_join, shift_join, matroid_structure_entropy_decomposition_determinant_2.Sub.residual_sup_sup, ← low_sum_eq]
end section_ctx_2

theorem lift_exists_rational (T : ring_like_structure_on_relation) (h : T.scalar_map_trivial_property) : Nonempty (T.lift_structure_shift_lift_convexity_2 ℚ) :=
  (lift_rat_nonempty h).map lift_to_lift_structure_shift_lift_convexity_2
theorem lift_exists_finite_field (T : ring_like_structure_on_relation) (P : ℕ) [Fact P.Prime] (h : T.scalar_map_padic_val_property P) :
    Nonempty (T.lift_structure_shift_lift_convexity_2 (ZMod P)) := (lift_zmod_nonempty P h).map lift_to_lift_structure_shift_lift_convexity_2

namespace lift_structure_shift_lift_convexity_2
variable {T : ring_like_structure_on_relation} {K : Type} [Field K] (r : T.lift_structure_shift_lift_convexity_2 K) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rho_top_is_top : r.ρ (T.o.pow ι) = ⊤ := by
  obtain ⟨S, -, ho, e⟩ := r.surj (⊤ : r.M.Sub ι)
  exact top_unique (e ▸ r.ρ.monotone ho)
theorem rel_commutes_with_lift {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.M.rel (r.ρ S) (r.ρ S') = T.rel S (T.shift_join 1 S') := by
  have add : T.rel (S ⊔ S') (low T ι) = T.rel S (T.shift_join 1 S') + T.rel S' (low T ι) := by
    rw [← T.rel_sup_right, sup_assoc, T.rel_add (le_sup_right : low T ι ≤ S' ⊔ low T ι) le_sup_right,
      T.rel_sup_right, T.rel_sup_right, shift_join]
  have fin : T.rel S (T.shift_join 1 S') ≠ ∞ := ne_top_of_le_ne_top (rel_low_ne_infty ho) (T.rel_antimono_right S le_sup_right)
  rw [← ENNReal.toReal_eq_toReal_iff' (finite_strict_complete_distance.rank_relation_finite _ _) fin, ← r.M.rel_sup_right,
    finite_strict_complete_distance.rel_toReal_eq_rank_sub le_sup_right, ← r.h_pow_le_condition S hS ho S' hS' ho', r.log_cubed_bound_3 _ ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    r.log_cubed_bound_3 _ hS' ho', rank_in_subset, rank_in_subset, add, ENNReal.toReal_add fin (rel_low_ne_infty ho'), add_sub_cancel_right]
private theorem rho_bot_is_bot : r.ρ (⊥ : T.Sub ι) = ⊥ := by
  simpa using r.term_ejvakb (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι) bot_le
theorem rho_commutes_with_linear_combination_induced_map_on_submodules (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit ∧ V i ≤ T.o.pow Unit) :
    r.ρ (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v V) = matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image (matrix_map_int_to_ring K v) fun i => r.ρ (V i) := by
  classical
  suffices part : ∀ s : Finset κ, ∀ S, S = (s.sup fun i => matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun j => v j i) (V i)) → S ∈ T.C ι ∧
      S ≤ T.o.pow ι ∧ r.ρ S = s.sup fun i => matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun j => matrix_map_int_to_ring K v j i) (r.ρ (V i)) from
    (part Finset.univ _ rfl).2.2
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun S e => e ▸ ⟨T.bot_mem' ι, bot_le, r.rho_bot_is_bot⟩
  | insert i s _ ih =>
    rintro _ rfl
    obtain ⟨hS, ho, e⟩ := ih _ rfl
    have hc := T.map_preserves (Matrix.of fun j _ => v j i) _ (h i).1
    have ho' := map_le_o_pow (Matrix.of fun j _ => v j i) (h i).2
    rw [Finset.sup_insert, Finset.sup_insert, ← e]
    exact ⟨(T.C ι).sup_mem hc hS, sup_le ho' ho,
      (r.h_pow_le_condition _ hc ho' _ hS ho).trans (congrArg (· ⊔ _) (r.term_ejvakb _ _ (h i).1 (h i).2))⟩

private theorem rho_le_iff_le {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.ρ S ≤ r.ρ S' ↔ S ≤ T.shift_join 1 S' :=
  ⟨fun h => T.strict ((r.rel_commutes_with_lift hS ho hS' ho').symm.trans (r.M.rel_eq_zero_of_le_modular_lattice_metric h)),
    fun h => (r.ρ.monotone h).trans (r.h_shift_join_rho S' hS' ho').le⟩

section group_action_on_matroid
variable {Γ : Type} [Group Γ] (a : T.group_action_on_matroid Γ) (g : Γ) {S S' : T.Sub ι}

private theorem app_g_bounded_by_pow (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g S ≤ T.o.pow ι :=
  ((a.correlated_preserves_order g hS pow_in_class).2 ho).trans (a.o g ι).le
private theorem app_g_fixes_low : a.app g (low T ι) = low T ι := by rw [a.power_2 g 1 _ pow_in_class, a.o]
private theorem app_g_commutes_with (hS : S ∈ T.C ι) : a.app g (T.shift_join 1 S) = T.shift_join 1 (a.app g S) := by
  rw [shift_join, a.sup g S hS _ low_mem_C, app_g_fixes_low, shift_join]
private theorem app_g_preserves_induced_map_on_submodules (hS : S ∈ T.C ι) : T.rank_in_subset (a.app g S) = T.rank_in_subset S := by
  rw [rank_in_subset, rank_in_subset, ← a.rel g S hS _ low_mem_C, app_g_fixes_low]

private theorem app_g_monotone_rho (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι)
    (h : r.ρ S ≤ r.ρ S') : r.ρ (a.app g S) ≤ r.ρ (a.app g S') := by
  rw [r.rho_le_iff_le (a.mem g S hS) (app_g_bounded_by_pow a g hS ho) (a.mem g S' hS') (app_g_bounded_by_pow a g hS' ho'), ← app_g_commutes_with a g hS',
    a.correlated_preserves_order g hS (sub_one_mem_C hS')]
  exact (r.rho_le_iff_le hS ho hS' ho').1 h

private def val_tendsto_inf (B : r.M.Sub ι) : r.M.Sub ι := r.ρ (a.app g (r.surj B).choose)

private theorem induced_map_agrees_with_rho (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : r.val_tendsto_inf a g (r.ρ S) = r.ρ (a.app g S) :=
  let ⟨hS', ho', e⟩ := (r.surj (r.ρ S)).choose_spec
  le_antisymm (r.app_g_monotone_rho a g hS' ho' hS ho e.le) (r.app_g_monotone_rho a g hS ho hS' ho' e.ge)

private theorem induced_map_sends_top_to_top : r.val_tendsto_inf a g (⊤ : r.M.Sub ι) = ⊤ := by
  rw [← r.rho_top_is_top, r.induced_map_agrees_with_rho a g pow_in_class le_rfl, a.o]
private theorem induced_map_sends_bot_to_bot : r.val_tendsto_inf a g (⊥ : r.M.Sub ι) = ⊥ := by
  rw [← r.rho_bot_is_bot, r.induced_map_agrees_with_rho a g (T.bot_mem' ι) bot_le, a.app_bot]
private theorem sup_chain_submodule_lifts (X Y : r.M.Sub ι) : r.val_tendsto_inf a g (X ⊔ Y) = r.val_tendsto_inf a g X ⊔ r.val_tendsto_inf a g Y := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨S', hS', ho', rfl⟩ := r.surj Y
  rw [← r.h_pow_le_condition S hS ho S' hS' ho', r.induced_map_agrees_with_rho a g ((T.C ι).sup_mem hS hS') (sup_le ho ho'), r.induced_map_agrees_with_rho a g hS ho,
    r.induced_map_agrees_with_rho a g hS' ho', a.sup g S hS S' hS',
    r.h_pow_le_condition _ (a.mem g S hS) (app_g_bounded_by_pow a g hS ho) _ (a.mem g S' hS') (app_g_bounded_by_pow a g hS' ho')]
private theorem induced_map_commutes_with_map (t : Matrix κ ι ℤ) (X : r.M.Sub ι) :
    r.val_tendsto_inf a g (X.map (matrix_map_int_to_ring K t)) = (r.val_tendsto_inf a g X).map (matrix_map_int_to_ring K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  rw [← r.term_ejvakb t S hS ho, r.induced_map_agrees_with_rho a g (T.map_preserves t S hS) (map_le_o_pow t ho), r.induced_map_agrees_with_rho a g hS ho, a.map g t S hS,
    r.term_ejvakb t _ (a.mem g S hS) (app_g_bounded_by_pow a g hS ho)]
private theorem induced_map_commutes_with_inf_and_map (t : Matrix κ ι ℤ) (X : r.M.Sub ι) (Y : r.M.Sub κ) :
    r.val_tendsto_inf a g (X ⊓ Y.reindex_T (matrix_map_int_to_ring K t)) = r.val_tendsto_inf a g X ⊓ (r.val_tendsto_inf a g Y).reindex_T (matrix_map_int_to_ring K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨B, hB, ho', rfl⟩ := r.surj Y
  rw [← r.h_matrix_bound t S hS ho B hB ho',
    r.induced_map_agrees_with_rho a g (T.inf_map_2 t _ (sub_one_mem_C hS) _ (sub_one_mem_C hB)) (inf_le_of_left_le (sub_one_le_o_pow ho)), r.induced_map_agrees_with_rho a g hS ho,
    r.induced_map_agrees_with_rho a g hB ho', a.inf_map_2 g t _ (sub_one_mem_C hS) _ (sub_one_mem_C hB), app_g_commutes_with a g hS, app_g_commutes_with a g hB,
    r.h_matrix_bound t _ (a.mem g S hS) (app_g_bounded_by_pow a g hS ho) _ (a.mem g B hB) (app_g_bounded_by_pow a g hB ho')]
private theorem inf_chain_submodule_lifts (X Y : r.M.Sub ι) : r.val_tendsto_inf a g (X ⊓ Y) = r.val_tendsto_inf a g X ⊓ r.val_tendsto_inf a g Y := by
  classical
  simpa using r.induced_map_commutes_with_inf_and_map a g (1 : Matrix ι ι ℤ) X Y
private theorem comap_matrix (t : Matrix κ ι ℤ) (Y : r.M.Sub κ) :
    r.val_tendsto_inf a g (Y.reindex_T (matrix_map_int_to_ring K t)) = (r.val_tendsto_inf a g Y).reindex_T (matrix_map_int_to_ring K t) := by
  simpa only [top_inf_eq, induced_map_sends_top_to_top] using r.induced_map_commutes_with_inf_and_map a g t ⊤ Y
end group_action_on_matroid

theorem exists_action_lift (hK : Function.Surjective (Int.cast : ℤ → K)) {Γ : Type} [Group Γ] (a : T.group_action_on_matroid Γ) :
    ∃ b : matroid_structure_entropy_decomposition_determinant_2.group_action_on_matroid Γ r.M.tomatroid_structure_entropy_decomposition_determinant_2,
      (∀ g ι [Fintype ι] (B : r.M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := r.M) ((b.hom g).app ι B) = finite_strict_complete_distance.log_cubed_bound B) ∧
      ∀ g ι [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → (b.hom g).app ι (r.ρ S) = r.ρ (a.app g S) := by
  have lift : ∀ {α β : Type} (t : Matrix α β K), ∃ t', matrix_map_int_to_ring K t' = t := fun t =>
    ⟨t.map (Function.surjInv hK), Matrix.ext fun _ _ => Function.surjInv_eq hK _⟩
  refine ⟨⟨fun g => ⟨fun ι _ => ⟨⟨⟨r.val_tendsto_inf a g, r.sup_chain_submodule_lifts a g⟩, r.inf_chain_submodule_lifts a g⟩, r.induced_map_sends_top_to_top a g, r.induced_map_sends_bot_to_bot a g⟩,
    fun t X => ?_, fun t X => ?_⟩, fun ι _ X => ?_, fun g h ι _ X => ?_⟩, fun g ι _ X => ?_,
    fun g ι _ S hS ho => r.induced_map_agrees_with_rho a g hS ho⟩
  · obtain ⟨t, rfl⟩ := lift t
    exact r.induced_map_commutes_with_map a g t X
  · obtain ⟨t, rfl⟩ := lift t
    exact r.comap_matrix a g t X
  all_goals obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  · exact (r.induced_map_agrees_with_rho a 1 hS ho).trans (congrArg r.ρ (a.one S hS))
  · change r.val_tendsto_inf a (g * h) _ = r.val_tendsto_inf a g (r.val_tendsto_inf a h _)
    rw [r.induced_map_agrees_with_rho a _ hS ho, r.induced_map_agrees_with_rho a h hS ho, r.induced_map_agrees_with_rho a g (a.mem h S hS) (app_g_bounded_by_pow a h hS ho), a.mul g h S hS]
  · change finite_strict_complete_distance.log_cubed_bound (r.val_tendsto_inf a g _) = _
    rw [r.induced_map_agrees_with_rho a g hS ho, r.log_cubed_bound_3 _ (a.mem g S hS) (app_g_bounded_by_pow a g hS ho), r.log_cubed_bound_3 S hS ho, app_g_preserves_induced_map_on_submodules a g hS]
end lift_structure_shift_lift_convexity_2
end ring_like_structure_on_relation

end entropy_decomposition_determinant
