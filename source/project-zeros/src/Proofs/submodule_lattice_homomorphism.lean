module
public import Proofs.group_action_on_subspaces
public import Proofs.empty_module_4
import Proofs.closed_sub_lattice_eval

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
open matroid_structure_entropy_decomposition_determinant_4.Sub ring_like_structure_on_relation closed_sub_lattice_presentation
universe u

structure sub_module_morphism_entropy_decomposition_determinant (M : finite_strict_complete_distance.{0} ℚ) (T : ring_like_structure_on_relation) where
  stab_preserved_under : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.is_admissible_sub (stab_preserved_under S) ∧ T.rank_in_subset (stab_preserved_under S) = finite_strict_complete_distance.is_pow_of_succ S
  sum_submodule : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    stab_preserved_under (S.sum_submodule S' : M.Sub (ι ⊕ κ)) = (stab_preserved_under S).sum_submodule (stab_preserved_under S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    stab_preserved_under (S ⊓ S'.preimage_2 (matrix_map_int_to_ring ℚ t)) = stab_preserved_under S ⊓ (stab_preserved_under S').preimage_2 t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (stab_preserved_under S).map t ≤ stab_preserved_under (S.map (matrix_map_int_to_ring ℚ t))

private theorem map_invariant_under_unit_scaling {ι κ : Type} [Fintype ι] [Fintype κ] {M : finite_strict_complete_distance.{0} ℚ} {c : ℚ} (hc : IsUnit c)
    (t : Matrix κ ι ℚ) (A : M.Sub ι) (B : M.Sub κ) : A.map (c • t) = A.map t ∧ B.preimage_2 (c • t) = B.preimage_2 t :=
  ⟨Subtype.ext (by simp [matrix_to_linear_map_smul, Submodule.map_smul, hc.ne_zero]),
    Subtype.ext (by simp [matrix_to_linear_map_smul, Submodule.comap_smul, hc.ne_zero])⟩

theorem exists_lattice_homomorphism (M : finite_strict_complete_distance.{0} ℚ) (hm : M.top_val = 1) (T : ring_like_structure_on_relation) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.sub_approximation_closure (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.is_admissible_sub (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.rank_in_subset (T.base_sum_embedding (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => V (a i))) = finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules v fun i => U (a i))) :
    ∃ b : sub_module_morphism_entropy_decomposition_determinant M T, ∀ a, b.stab_preserved_under (U a) = V a := by
  obtain ⟨f, hU, hrk, hinf, is_unit_preserved_under_ring_map⟩ := stab_induces_quotient_map gen pure (top.imp fun _ h => h.1) rk
  have hi : ∀ {ι : Type} [Fintype ι] (S S' : M.Sub ι), (f ι (S ⊓ S')).1 = (f ι S).1 ⊓ (f ι S').1 :=
    fun S S' => congrArg Subtype.val (hinf _ S S')
  have mono : ∀ {ι : Type} [Fintype ι] {S S' : M.Sub ι}, S ≤ S' → (f ι S).1 ≤ (f ι
      S').1 := fun h => by
    rw [← inf_eq_left.2 h, hi]; exact inf_le_right
  have hs : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      T.base_sum_embedding ((f ι S).1.map t) = (f κ (S.map (matrix_map_int_to_ring ℚ t))).1 := fun t S => by rw [is_unit_preserved_under_ring_map]; rfl
  have hle : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (matrix_map_int_to_ring ℚ t))).1 := fun t S => hs t S ▸
    (extreme_closure_properties (T.map_preserves t _ (f _ S).2.1) (map_le_o_pow t (f _ S).2.2.1)).2.1
  have h_matrix_sub : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
      S.map (matrix_map_int_to_ring ℚ t) ≤ S' → (f ι S).1 ≤ (f κ S').1.preimage_2 t := fun t S S' h =>
    map_le_iff_le_comap_2.1 ((hle t S).trans (mono h))
  refine ⟨⟨⟨fun S => (f _ S).1, fun _ _ h => mono h⟩, fun S => ⟨(f _ S).2, hrk _ S⟩, fun S S' => ?_,
    fun t S S' => ?_, fun t S => ?_⟩, hU⟩
  · have hp := (f _ S).2.sum_submodule (f _ S').2
    show (f _ _).1 = ((f _ S).1).sum_submodule (f _ S').1
    refine is_admissible_sub.antitone_eq_of_le (f _ _).2 hp.1 ?_ (by rw [hp.2, hrk, hrk, hrk, finite_strict_complete_distance.rank_direct_sum_additive])
    rw [sub_sup_eq_inf_comap_inl_inr (f _ S).1]
    refine le_inf (h_matrix_sub _ _ _ ?_) (h_matrix_sub _ _ _ ?_) <;> rw [map_preserves_diagonal, map_le_iff_le_comap_2, sub_sup_eq_inf_comap_inl_inr]
    exacts [inf_le_left, inf_le_right]
  · have hX := (f _ S).2
    have hY := (f _ S').2
    show (f _ _).1 = (f _ S).1 ⊓ ((f _ S').1).preimage_2 t
    refine is_admissible_sub.antitone_eq_of_le (f _ _).2 (hX.inf_map_2 t hY) (le_inf (mono inf_le_left) (h_matrix_sub _ _ _
        (map_le_iff_le_comap_2.2 inf_le_right))) ?_
    have e1 := measure_decomposition_via_matrix_map (hX.inf_map_2 t hY) t
    rw [inf_assoc, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf, inf_bot_eq, sub_map_inf_comap_eq, extreme_closure_inf (T.map_preserves t _ hX.1)
        (map_le_o_pow t hX.2.1) hY.1 hY.2.1,
      closure_of_valid_element_is_self hY, hs, ← hi, hrk] at e1
    have e2 := measure_decomposition_via_matrix_map hX t
    rw [hs, hrk, hrk] at e2
    have m1 := finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring ℚ t) (S ⊓ S'.preimage_2 (matrix_map_int_to_ring ℚ t))
    rw [sub_map_inf_comap_eq, inf_assoc, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf, inf_bot_eq] at m1
    have double_poly_map := finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring ℚ t) S
    rw [hrk]; linarith
  · exact hle t S

namespace sub_module_morphism_entropy_decomposition_determinant
variable {M : finite_strict_complete_distance.{0} ℚ} {T : ring_like_structure_on_relation} (b : sub_module_morphism_entropy_decomposition_determinant M T) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem top_equals_T_o (hm : M.top_val = 1) : b.stab_preserved_under (⊤ : M.Sub ι) = T.o.pow ι :=
  is_admissible_sub.antitone_eq_of_le (b.pure ⊤).1 full_space_is_valid.1 (b.pure ⊤).1.2.1 (by rw [(b.pure ⊤).2, finite_strict_complete_distance.rank_top_formula, hm,
      mul_one, full_space_is_valid.2])
theorem bot_eq_bot : b.stab_preserved_under (⊥ : M.Sub ι) = ⊥ :=
  (is_admissible_sub.antitone_eq_of_le bottom_is_valid.1 (b.pure ⊥).1 bot_le (by rw [(b.pure ⊥).2, finite_strict_complete_distance.rank_bot_zero,
      bottom_is_valid.2])).symm
theorem submodule_map_inf (S S' : M.Sub ι) : b.stab_preserved_under (S ⊓ S') = b.stab_preserved_under S ⊓ b.stab_preserved_under S' := by
  classical
  simpa [rank_one_eq_one] using b.comap (1 : Matrix ι ι ℤ) S S'
theorem homomorphism_preserves_join (S S' : M.Sub ι) : b.stab_preserved_under (S ⊔ S') = T.base_sum_embedding (b.stab_preserved_under S ⊔ b.stab_preserved_under S') := by
  have hX := (b.pure S).1
  have hY := (b.pure S').1
  have hC := (T.C ι).sup_mem hX.1 hY.1
  have e := extreme_closure_modular_measure hX.1 hX.2.1 hY.1 hY.2.1
  rw [closure_of_valid_element_is_self hX, closure_of_valid_element_is_self hY, closure_of_valid_element_is_self (hX.inf_2 hY), ← b.submodule_map_inf, (b.pure (S ⊓ S')).2, (b.pure S).2,
      (b.pure S').2] at e
  refine (is_admissible_sub.antitone_eq_of_le (extreme_closure_properties hC (sup_le hX.2.1 hY.2.1)).1 (b.pure _).1
    (extreme_closure_le hC (b.pure _).1 (sup_le (b.stab_preserved_under.mono le_sup_left) (b.stab_preserved_under.mono le_sup_right))) ?_).symm
  rw [(b.pure _).2]; linarith [finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation S S']
theorem rel_scaled_le_bound (S S' : M.Sub ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (b.stab_preserved_under S) (T.shift_join φ (b.stab_preserved_under S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  have h := (b.pure S).1.rel_scaled_le_bound (b.pure S').1 hφ
  rw [← b.submodule_map_inf, (b.pure S).2, (b.pure (S ⊓ S')).2] at h
  refine h.trans_eq ?_
  rw [finite_strict_complete_distance.rel_eq_ofReal_rel, ← ENNReal.ofReal_mul hφ]; rfl
private theorem homomorphism_commutes_with_map (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.stab_preserved_under (S.map (matrix_map_int_to_ring ℚ t)) = T.base_sum_embedding ((b.stab_preserved_under S).map t) := by
  have hX := (b.pure S).1
  have hC := T.map_preserves t _ hX.1
  refine (is_admissible_sub.antitone_eq_of_le (extreme_closure_properties hC (map_le_o_pow t hX.2.1)).1 (b.pure _).1 (extreme_closure_le hC (b.pure _).1
      (b.map t S)) ?_).symm
  have e := measure_decomposition_via_matrix_map hX t
  have k := b.comap t S ⊥
  rw [b.bot_eq_bot] at k
  rw [← k, (b.pure S).2, (b.pure _).2] at e
  have m := finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring ℚ t) S
  rw [(b.pure _).2]; linarith

section group_action_on_matroid
variable {Γ : Type} [Group Γ] (a : matroid_structure_entropy_decomposition_determinant_4.group_action_on_matroid Γ M.tomatroid_structure_entropy_decomposition_determinant_4) (a' : T.group_action_on_matroid Γ) (g : Γ)
private theorem equivariant_extension_to_generated_submodules (hm : M.top_val = 1) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, a'.app g (b.stab_preserved_under U) = b.stab_preserved_under ((a.hom g).app Unit U)) {S : M.Sub ι} (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι S) :
    a'.app g (b.stab_preserved_under S) = b.stab_preserved_under ((a.hom g).app ι S) := by
  have h_matrix_sub_2 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
      b.stab_preserved_under (X.preimage_2 (matrix_map_int_to_ring ℚ t)) = T.o.pow ι ⊓ (b.stab_preserved_under X).preimage_2 t := fun t X => by
    have := b.comap t ⊤ X; rwa [top_inf_eq, b.top_equals_T_o hm] at this
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [b.bot_eq_bot, a'.bot_2, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_bot_hom_submodule_lattice_action_3, b.bot_eq_bot]
  | @inf ι _ A B _ _ ih_result_2 sub_equiv_mapped_2 =>
    rw [b.submodule_map_inf, a'.inf_2 g (b.pure A).1.1 (b.pure B).1.1, ih_result_2, sub_equiv_mapped_2, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_inf_hom_submodule_lattice_action_3, b.submodule_map_inf]
  | @sup ι _ A B _ _ ih_result_2 sub_equiv_mapped_2 =>
    have hX := (b.pure A).1
    have hY := (b.pure B).1
    rw [b.homomorphism_preserves_join, a'.base_sum_embedding g ((T.C ι).sup_mem hX.1 hY.1) (sup_le hX.2.1 hY.2.1), a'.sup g _
        hX.1 _ hY.1, ih_result_2, sub_equiv_mapped_2,
      matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_sup_hom_submodule_lattice_action_3, b.homomorphism_preserves_join]
  | @map ι κ _ _ t A _ ih =>
    obtain ⟨c, t', hc, rfl⟩ := rational_matrix_is_unit_scalar_integer t
    have hX := (b.pure A).1
    rw [(a.hom g).graded_component_homomorphism_compat, (map_invariant_under_unit_scaling hc _ _ ⊥).1, (map_invariant_under_unit_scaling hc _ _ ⊥).1, b.homomorphism_commutes_with_map, b.homomorphism_commutes_with_map,
      a'.base_sum_embedding g (T.map_preserves _ _ hX.1) (map_le_o_pow _ hX.2.1), a'.map g _ _ hX.1, ih]
  | @comap ι κ _ _ t B _ ih =>
    obtain ⟨c, t', hc, rfl⟩ := rational_matrix_is_unit_scalar_integer t
    rw [(a.hom g).reindex_t_app, (map_invariant_under_unit_scaling hc _ ⊥ _).2, (map_invariant_under_unit_scaling hc _ ⊥ _).2, h_matrix_sub_2, h_matrix_sub_2,
      a'.inf_map_2 g _ _ pow_in_class _ (b.pure B).1.1, a'.o, ih]
end group_action_on_matroid

theorem action_commutes_with_submodule_map (hm : M.top_val = 1) {Γ : Type} [Group Γ] (a : matroid_structure_entropy_decomposition_determinant_4.group_action_on_matroid Γ M.tomatroid_structure_entropy_decomposition_determinant_4)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.is_pow_of_succ (M := M) ((a.hom g).app ι S) = finite_strict_complete_distance.is_pow_of_succ S) (a' : T.group_action_on_matroid Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.sub_approximation_closure 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.stab_preserved_under U) = b.stab_preserved_under ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.stab_preserved_under S) = b.stab_preserved_under ((a.hom g).app ι S) := by
  let P := fun F : M.Sub ι → T.Sub ι => (∀ S, F S ∈ T.C ι) ∧
    ∀ S S' (φ : ℕ), T.rel (F S) (T.shift_join φ (F S')) ≤ ENNReal.ofReal φ * M.rel S S'
  have key : ∀ F G, P F → P G → (∀ B, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι B → F B = G B) → ∀ S, F S ≤ G S := by
    rintro F G ⟨hF, lF⟩ ⟨hG, l_sq_le_g⟩ e S
    refine le_of_shift_le (hF S) (hG S) fun φ => T.strict (le_antisymm (ENNReal.le_of_forall_pos_le_add
        fun ε hε _ => ?_) bot_le)
    obtain ⟨δ, h_delta_nonneg_3, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ φ * δ ≤ ε := ⟨ε / (φ + 1), by positivity, by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [ε.coe_nonneg]⟩
    obtain ⟨B, hB, hd⟩ := (gen ι ▸ Set.mem_univ S : S ∈ M.sub_approximation_closure 𝒰 ι) δ h_delta_nonneg_3
    have w : T.rel (T.shift_join φ (G B)) (T.shift_join φ (G S)) ≤ T.rel (G B) (T.shift_join φ (G S)) := by
      simpa [ring_like_structure_on_relation.shift_join, sup_assoc] using distance_structure_entropy_decomposition_determinant.rel_join_contract _ (G B) (T.shift_join φ (G S)) (T.power_2 φ
          (T.o.pow ι))
    calc T.rel (F S) (T.shift_join φ (G S)) ≤ T.rel (F S) (T.shift_join φ (G B)) + T.rel (T.shift_join φ (G B)) (T.shift_join φ
        (G S)) :=
          distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _
      _ ≤ ENNReal.ofReal φ * M.rel S B + ENNReal.ofReal φ * M.rel B S :=
          add_le_add (e B hB ▸ lF S B φ) (w.trans (l_sq_le_g B S φ))
      _ ≤ 0 + ε := by
          rw [← mul_add, finite_strict_complete_distance.rel_eq_ofReal_rel, finite_strict_complete_distance.rel_eq_ofReal_rel, ← ENNReal.ofReal_add
            (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _) (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _), ← valued_lattice.dist_eq_rel_add,
            ← ENNReal.ofReal_mul (by positivity), zero_add, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hd.le (by positivity)).trans hδ)
  have F_j_maps_into_G : P fun S => a'.app g (b.stab_preserved_under S) := ⟨fun S => a'.mem g _ (b.pure S).1.1, fun S S' φ => by
    dsimp only
    have hw := (T.C ι).sup_mem (b.pure S').1.1 (T.power_in_span_2 φ _ pow_in_class)
    rw [ring_like_structure_on_relation.shift_join, ← a'.smul_pow_decomposition g φ, ← a'.sup g _ (b.pure S').1.1 _ (T.power_in_span_2 _ _ pow_in_class), a'.rel g
        _ (b.pure S).1.1 _ hw]
    exact b.rel_scaled_le_bound S S' (Nat.cast_nonneg φ)⟩
  have section_map_morphism_pullback : P fun S => b.stab_preserved_under ((a.hom g).app ι S) := ⟨fun S => (b.pure _).1.1, fun S S' φ =>
    (b.rel_scaled_le_bound _ _ (Nat.cast_nonneg φ)).trans_eq (by rw [finite_strict_complete_distance.preserves_length.rel (ha g)])⟩
  have e := fun B (hB : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι B) => equivariant_extension_to_generated_submodules b a a' g hm (h g) hB
  exact le_antisymm (key _ _ F_j_maps_into_G section_map_morphism_pullback e S) (key _ _ section_map_morphism_pullback F_j_maps_into_G (fun B hB => (e B hB).symm) S)
end sub_module_morphism_entropy_decomposition_determinant

end entropy_decomposition_determinant
