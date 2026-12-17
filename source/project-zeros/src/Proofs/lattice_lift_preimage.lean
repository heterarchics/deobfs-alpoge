module
public import Proofs.galois_section_lift

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant additive_combinatorics_sieve.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

variable {Γ : Type} [Group Γ]


namespace lattice_lift_preimages_and_relative_size

variable {B : field_bridge_data 𝔽 O M P 𝔓}

def lift_to_lattice_structure (l : sub_object_structure B) : submodule_lattice_lift.Lift B.T O where
  M := l.N
  above := l.above
  range := l.range
  is_pow_of_succ := l.is_pow_of_succ
  map t X := by
    have h := l.map (tocomputable_with_exp_bound t) X
    have h2 : B.entropy_dual_of (tocomputable_with_exp_bound t) (l.above X) = (l.above X).map t := by
      unfold field_bridge_data.entropy_dual_of; rw [B.iso_map, OrderIso.apply_symm_apply]
    rw [h2] at h; exact h
  comap t X := by
    have h := l.comap (tocomputable_with_exp_bound t) X
    have h2 : B.bridge_backward_map (tocomputable_with_exp_bound t) (l.above X) = (l.above X).preimage_2 t := by
      unfold field_bridge_data.bridge_backward_map; rw [B.matrix_sub_bound, OrderIso.apply_symm_apply]
    rw [h2] at h; exact h

theorem exists_preimage_sub_under_lift (l : sub_object_structure B) {κ : Type} [Fintype κ] (S : M.Sub κ) :
    ∃ X : l.N.Sub κ, l.above X = B.T.shift_join 1 (B.stab_preserved_under S) := by
  have hp := (B.approx_dual_basis S).1
  exact (l.range _).2 ⟨submodule_lattice_lift.sub_one_mem_C hp.1, le_sup_right, submodule_lattice_lift.sub_one_le_o_pow hp.2.1⟩

def choose_preimage_sub (l : sub_object_structure B) {κ : Type} [Fintype κ] (S : M.Sub κ) : l.N.Sub κ :=
  Classical.choose (exists_preimage_sub_under_lift l S)

theorem chosen_preimage_maps_correctly (l : sub_object_structure B) {κ : Type} [Fintype κ] (S : M.Sub κ) :
    l.above (choose_preimage_sub l S) = B.T.shift_join 1 (B.stab_preserved_under S) :=
  Classical.choose_spec (exists_preimage_sub_under_lift l S)

theorem preimage_uniqueness (l : sub_object_structure B) {κ : Type} [Fintype κ] {S : M.Sub κ} {X : l.N.Sub κ}
    (h : l.above X = B.T.shift_join 1 (B.stab_preserved_under S)) : choose_preimage_sub l S = X :=
  l.above.injective ((chosen_preimage_maps_correctly l S).trans h.symm)

theorem preimage_map_is_monotone (l : sub_object_structure B) {κ : Type} [Fintype κ] : Monotone (choose_preimage_sub l (κ := κ)) := by
  intro S S' h
  rw [← l.above.le_iff_le, chosen_preimage_maps_correctly, chosen_preimage_maps_correctly]
  exact sup_le_sup_right (B.stab_preserved_under.monotone h) _

theorem complement_of_image_under_unit {κ : Type} [Fintype κ] (A : B.T.Sub κ) : B.T.rank_in_subset (B.T.shift_join 1 A) = B.T.rank_in_subset A := by
  unfold ring_like_structure_on_relation.rank_in_subset ring_like_structure_on_relation.shift_join
  rw [distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties]

theorem rel_formula_via_measure_difference {R' : Type} [CommRing R'] {N : finite_strict_complete_distance.{0} R'} {κ : Type} [Fintype κ] (X Y : N.Sub κ) :
    N.rel X Y = ENNReal.ofReal (finite_strict_complete_distance.is_pow_of_succ (X ⊔ Y) - finite_strict_complete_distance.is_pow_of_succ Y) := by
  rw [finite_strict_complete_distance.rel_eq_ofReal_rel, valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_3, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold]

theorem rel_preserved_under_lift (l : sub_object_structure B) {κ : Type} [Fintype κ] (X Y : l.N.Sub κ) :
    l.N.rel X Y = B.T.rel (l.above X) (l.above Y) := by
  have hs : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := (lift_to_lattice_structure l).lift_sub_sup X Y
  have hY : submodule_lattice_lift.low B.T κ ≤ l.above Y := (lift_to_lattice_structure l).low_bound_le_K_component Y
  have h_coeff_map_eq : l.above X ≤ B.T.o.pow κ := (lift_to_lattice_structure l).above_le_top_pow X
  have h_def_k_minus_card : l.above Y ≤ B.T.o.pow κ := (lift_to_lattice_structure l).above_le_top_pow Y
  have hXY : l.above Y ≤ l.above X ⊔ l.above Y := le_sup_right
  have bound_add_diophantine_approximation_bounds_7 := B.T.rel_add hY hXY
  have hne1 : B.T.rel (l.above X ⊔ l.above Y) (l.above Y) ≠ ⊤ :=
    ne_top_of_le_ne_top (submodule_lattice_lift.rel_low_ne_infty (sup_le h_coeff_map_eq h_def_k_minus_card))
      (distance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties _ _ hY)
  have hne2 : B.T.rel (l.above Y) (submodule_lattice_lift.low B.T κ) ≠ ⊤ :=
    submodule_lattice_lift.rel_low_ne_infty h_def_k_minus_card
  rw [rel_formula_via_measure_difference, l.is_pow_of_succ, l.is_pow_of_succ, hs]
  unfold ring_like_structure_on_relation.rank_in_subset
  change ENNReal.ofReal ((B.T.rel (l.above X ⊔ l.above Y) (submodule_lattice_lift.low B.T κ)).toReal -
    (B.T.rel (l.above Y) (submodule_lattice_lift.low B.T κ)).toReal) = _
  rw [bound_add_diophantine_approximation_bounds_7, ENNReal.toReal_add hne1 hne2, add_sub_cancel_right, ENNReal.ofReal_toReal hne1, distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties]

theorem rel_preserved_under_measure_and_join_map {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] {N₁ : finite_strict_complete_distance.{0} R₁} {N₂ : finite_strict_complete_distance.{0} R₂}
    {κ : Type} [Fintype κ] (f : N₁.Sub κ → N₂.Sub κ) (hs : ∀ X Y, f (X ⊔ Y) = f X ⊔ f Y)
    (hl : ∀ X, finite_strict_complete_distance.is_pow_of_succ (f X) = finite_strict_complete_distance.is_pow_of_succ X) (X Y : N₁.Sub κ) : N₂.rel (f X) (f Y) = N₁.rel X Y := by
  rw [rel_formula_via_measure_difference, rel_formula_via_measure_difference, ← hs, hl, hl]

theorem residue_field_is_algebraic (hP : ((P : ℕ) : O) ∈ 𝔓) [𝔓.IsMaximal] (ι' : O ⧸ 𝔓 →+* algebraic_closure_zmod P) :
    @Algebra.IsAlgebraic (O ⧸ 𝔓) (algebraic_closure_zmod P) _ _ ι'.toAlgebra := by
  letI : Field (O ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  letI : Algebra (O ⧸ 𝔓) (algebraic_closure_zmod P) := ι'.toAlgebra
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : CharP (O ⧸ 𝔓) P := (CharP.charP_iff_prime_eq_zero P.2).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]; exact hP)
  letI := ZMod.algebra (O ⧸ 𝔓) P
  haveI : IsScalarTower (ZMod P) (O ⧸ 𝔓) (algebraic_closure_zmod P) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact Algebra.IsAlgebraic.tower_top (K := ZMod P) (L := O ⧸ 𝔓) (A := algebraic_closure_zmod P)

theorem equivalence_preserves_join {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ R₂] {N₁ : finite_strict_complete_distance.{0} R₁}
    {N₂ : finite_strict_complete_distance.{0} R₂} (e : finite_strict_complete_distance.matroid_extension N₁ N₂) {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : N₁.Sub κ)
    (Y : N₁.Sub κ') : e.app _ (X.sum_submodule Y) = (e.app κ X).sum_submodule (e.app κ' Y) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr, OrderIso.map_inf, e.reindex_t_app, e.reindex_t_app]
  congr 2 <;> ext i j <;> simp [ite_choice]

end lattice_lift_preimages_and_relative_size

theorem exists_hom_ker_le_subgroup (B : field_bridge_data 𝔽 O M P 𝔓) (ι : O →+* algebraic_closure_zmod P) (existence_of_differentiable_determinant_function : RingHom.ker ι = 𝔓) [𝔓.IsMaximal]
    (a : B.T.group_action_on_matroid Γ) (rescaled_y_flow : finite_strict_complete_distance.group_action_on_matroid Γ M)
    (scaled_eval_bound_2 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ), a.app g (B.stab_preserved_under S) = B.stab_preserved_under ((rescaled_y_flow.hom g).app κ S))
    (base_result_concludes_main_package : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      ∀ S ∈ B.T.C κ, a.app g (B.entropy_dual_of t S) = B.entropy_dual_of t (a.app g S)) :
    ∃ (R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)) (Z : reduction_data_field_valuation_galois B ι R) (complexity_ratio : finite_strict_complete_distance.group_action_on_matroid Γ R),
      ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ), Z.red ((rescaled_y_flow.hom g).app κ S) = (complexity_ratio.hom g).app κ (Z.red S) := by
  classical
  obtain ⟨l⟩ := nonempty_torsion_free_lattice B
  obtain ⟨N', ⟨e⟩⟩ := exists_quotient_module (𝔓 := 𝔓) l.N l.map_complement
  letI : Field (O ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  have hmem : ∀ a ∈ 𝔓, ι a = 0 := fun a ha => by rw [← RingHom.mem_ker, existence_of_differentiable_determinant_function]; exact ha
  let ι' : O ⧸ 𝔓 →+* algebraic_closure_zmod P := Ideal.Quotient.lift 𝔓 ι hmem
  letI : Algebra (O ⧸ 𝔓) (algebraic_closure_zmod P) := ι'.toAlgebra
  have hP : ((P : ℕ) : O) ∈ 𝔓 := existence_of_differentiable_determinant_function ▸ additive_combinatorics_sieve.Field.prime_in_ker ι
  haveI : Algebra.IsAlgebraic (O ⧸ 𝔓) (algebraic_closure_zmod P) := lattice_lift_preimages_and_relative_size.residue_field_is_algebraic hP ι'
  obtain ⟨R, ⟨quarter_min⟩⟩ := finite_strict_complete_distance.base_change_exists_entropy_decomposition_determinant_3 (K := O ⧸ 𝔓) (K' := algebraic_closure_zmod P) N'
  obtain ⟨truncated_measurable_bounded_integrals, haN⟩ := l.pi_group_action_lift a base_result_concludes_main_package
  obtain ⟨h_galois_reduction, h_frobenius_eval⟩ := reduce_galois_module_mod_p e truncated_measurable_bounded_integrals
  obtain ⟨complexity_ratio, h_ceil_bound_11⟩ := quarter_min.pi_group_action_lift h_galois_reduction
  have hcomp : ∀ {κ κ' : Type} (t : Matrix κ' κ O),
      (t.map (algebraMap O (O ⧸ 𝔓))).map (algebraMap (O ⧸ 𝔓) (algebraic_closure_zmod P)) = t.map ι := by
    intro κ κ' t
    rw [Matrix.map_map]
    congr 1
  have h_matrix_prop_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A C : B.T.Sub κ),
      B.entropy_dual_of t (A ⊔ C) = B.entropy_dual_of t A ⊔ B.entropy_dual_of t C := by
    intro κ κ' _ _ t A C
    unfold field_bridge_data.entropy_dual_of
    rw [OrderIso.map_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity, OrderIso.map_sup]
  have h_matrix_property : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      B.entropy_dual_of t (submodule_lattice_lift.low B.T κ) ≤ submodule_lattice_lift.low B.T κ' := by
    intro κ κ' _ _ t
    have h := l.map t ⊥
    have hb : ∀ {μ : Type} [Fintype μ], l.above (⊥ : l.N.Sub μ) = submodule_lattice_lift.low B.T μ :=
      fun {μ} _ => (lattice_lift_preimages_and_relative_size.lift_to_lattice_structure l).maps_bot
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3, hb, hb] at h
    exact h ▸ le_sup_left
  have h_matrix_sub_3 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
      l.above ((lattice_lift_preimages_and_relative_size.choose_preimage_sub l S).map t) = B.entropy_dual_of t (B.stab_preserved_under S) ⊔ submodule_lattice_lift.low B.T κ' := by
    intro κ κ' _ _ t S
    rw [l.map, lattice_lift_preimages_and_relative_size.chosen_preimage_maps_correctly]
    change B.entropy_dual_of t (B.stab_preserved_under S ⊔ submodule_lattice_lift.low B.T κ) ⊔ _ = _
    rw [h_matrix_prop_2, sup_assoc, sup_eq_right.2 (h_matrix_property t)]
  have h_rank_nonneg : ∀ {κ : Type} [Fintype κ] (X : l.N.Sub κ), finite_strict_complete_distance.is_pow_of_succ (quarter_min.app κ (e.app κ X)) = finite_strict_complete_distance.is_pow_of_succ X :=
    fun X => by rw [quarter_min.log_cubed_bound_app, e.log_cubed_bound_app]
  have hR : R.top_val = 1 := by
    have h1 : quarter_min.app Unit (e.app Unit (⊤ : l.N.Sub Unit)) = ⊤ := by
      rw [OrderIso.map_top]; exact (quarter_min.app Unit).map_top'
    have h2 := h_rank_nonneg (⊤ : l.N.Sub Unit)
    rw [h1] at h2
    unfold finite_strict_complete_distance.top_val
    rw [h2]
    exact l.top_val
  let red : ∀ {κ : Type} [Fintype κ], M.Sub κ →o R.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ := fun {κ} _ =>
    ⟨fun S => quarter_min.app κ (e.app κ (lattice_lift_preimages_and_relative_size.choose_preimage_sub l S)),
      fun S S' h => OrderHomClass.mono (quarter_min.app κ) ((e.app κ).monotone (lattice_lift_preimages_and_relative_size.preimage_map_is_monotone l h))⟩
  have h_main_bound_3 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), red S = quarter_min.app κ (e.app κ (lattice_lift_preimages_and_relative_size.choose_preimage_sub l S)) :=
    fun _ => rfl
  have sub_matrix_bound : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
      (red S).map (t.map ι) = quarter_min.app κ' (e.app κ' ((lattice_lift_preimages_and_relative_size.choose_preimage_sub l S).map t)) := by
    intro κ κ' _ _ t S
    rw [e.graded_component_homomorphism_compat, quarter_min.graded_component_homomorphism_compat, hcomp, h_main_bound_3]
  have h_log_cubed_red : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), finite_strict_complete_distance.is_pow_of_succ (M := R) (red S) = finite_strict_complete_distance.is_pow_of_succ S := by
    intro κ _ S
    rw [h_main_bound_3, h_rank_nonneg, l.is_pow_of_succ, lattice_lift_preimages_and_relative_size.chosen_preimage_maps_correctly, lattice_lift_preimages_and_relative_size.complement_of_image_under_unit, (B.approx_dual_basis S).2]
  refine ⟨R,
    { ker := existence_of_differentiable_determinant_function
      top_val_eq_one_2 := hR
      red := red
      preserves_lattice_configuration_box_element := h_log_cubed_red
      red_preserves_top_additive_combinatorics_sieve := ?_
      image_respects_direct_sum_inclusion := ?_
      image_map_matrix_compatibility := ?_
      matrix_sub_property_2 := ?_
      matrix_sub_property_3 := ?_ }, complexity_ratio, ?_⟩
  · by_contra h
    have hlt := finite_strict_complete_distance.val_strictMono_x (M := R) (lt_of_le_of_ne le_top h)
    rw [h_log_cubed_red] at hlt
    have h1 : finite_strict_complete_distance.is_pow_of_succ (⊤ : M.Sub Unit) = 1 := B.sub_unit_trivial
    have h2 : finite_strict_complete_distance.is_pow_of_succ (⊤ : R.Sub Unit) = 1 := hR
    linarith
  · intro κ κ' _ _ S S'
    rw [h_main_bound_3, h_main_bound_3, h_main_bound_3, ← quarter_min.hom_map_quotient_map, ← lattice_lift_preimages_and_relative_size.equivalence_preserves_join]
    congr 2
    apply lattice_lift_preimages_and_relative_size.preimage_uniqueness
    have ho : l.above (matroid_structure_entropy_decomposition_determinant_4.Sub.sum_submodule (lattice_lift_preimages_and_relative_size.choose_preimage_sub l S) (lattice_lift_preimages_and_relative_size.choose_preimage_sub l S')) =
        (l.above (lattice_lift_preimages_and_relative_size.choose_preimage_sub l S)).sum_submodule (l.above (lattice_lift_preimages_and_relative_size.choose_preimage_sub l S')) :=
      (lattice_lift_preimages_and_relative_size.lift_to_lattice_structure l).above_compatible_with_wedging _ _
    have hw : B.T.shift_join 1 ((B.stab_preserved_under S).sum_submodule (B.stab_preserved_under S')) =
        (B.T.shift_join 1 (B.stab_preserved_under S)).sum_submodule (B.T.shift_join 1 (B.stab_preserved_under S')) := by
      show _ ⊔ submodule_lattice_lift.low B.T (κ ⊕ κ') = (_ ⊔ submodule_lattice_lift.low B.T κ).sum_submodule (_ ⊔ submodule_lattice_lift.low B.T κ')
      rw [submodule_lattice_lift.low_sum_eq, matroid_structure_entropy_decomposition_determinant_4.Sub.tensor_sup_distrib]
    rw [ho, lattice_lift_preimages_and_relative_size.chosen_preimage_maps_correctly, lattice_lift_preimages_and_relative_size.chosen_preimage_maps_correctly,
      ← hw, B.sub_module_cond]
  · intro κ κ' _ _ t S
    rw [sub_matrix_bound, h_main_bound_3]
    refine OrderHomClass.mono (quarter_min.app κ') ((e.app κ').monotone ?_)
    rw [← l.above.le_iff_le, h_matrix_sub_3, lattice_lift_preimages_and_relative_size.chosen_preimage_maps_correctly]
    exact sup_le_sup_right (B.homomorphism_commutes_with_map t S) _
  · intro κ κ' _ _ t S
    rw [sub_matrix_bound, h_main_bound_3]
    rw [lattice_lift_preimages_and_relative_size.rel_preserved_under_measure_and_join_map (fun X => quarter_min.app κ' (e.app κ' X))
      (fun X Y => by rw [OrderIso.map_sup]; exact (quarter_min.app κ').map_sup' _ _) h_rank_nonneg, lattice_lift_preimages_and_relative_size.rel_preserved_under_lift, h_matrix_sub_3, lattice_lift_preimages_and_relative_size.chosen_preimage_maps_correctly]
    exact distance_structure_entropy_decomposition_determinant.rel_join_contract _ _ _ _
  · intro κ κ' _ _ t S
    rw [sub_matrix_bound, h_rank_nonneg, l.is_pow_of_succ, h_matrix_sub_3]
    exact lattice_lift_preimages_and_relative_size.complement_of_image_under_unit _
  · intro g κ _ S
    change quarter_min.app κ (e.app κ (lattice_lift_preimages_and_relative_size.choose_preimage_sub l ((rescaled_y_flow.hom g).app κ S))) =
      (complexity_ratio.hom g).app κ (quarter_min.app κ (e.app κ (lattice_lift_preimages_and_relative_size.choose_preimage_sub l S)))
    have hx : lattice_lift_preimages_and_relative_size.choose_preimage_sub l ((rescaled_y_flow.hom g).app κ S) = (truncated_measurable_bounded_integrals.hom g).app κ (lattice_lift_preimages_and_relative_size.choose_preimage_sub l S) := by
      apply lattice_lift_preimages_and_relative_size.preimage_uniqueness
      rw [haN, lattice_lift_preimages_and_relative_size.chosen_preimage_maps_correctly]
      change a.app g (B.stab_preserved_under S ⊔ submodule_lattice_lift.low B.T κ) = B.stab_preserved_under _ ⊔ submodule_lattice_lift.low B.T κ
      rw [a.sup g _ (B.approx_dual_basis S).1.1 _ submodule_lattice_lift.low_mem_C, scaled_eval_bound_2, a.smul_pow_decomposition]
    rw [hx, h_frobenius_eval, h_ceil_bound_11]

end spectral_character_approximation.matroid_extension
