module
public import Proofs.matroid_field_bridge
public import Proofs.low_submodule_properties

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant additive_combinatorics_sieve.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

structure sub_object_structure (B : field_bridge_data 𝔽 O M P 𝔓) where
  N : finite_strict_complete_distance.{0} O
  above : ∀ {κ : Type} [Fintype κ], N.Sub κ ↪o B.T.Sub κ
  range : ∀ {κ : Type} [Fintype κ] (S : B.T.Sub κ),
    (∃ X, above X = S) ↔ S ∈ B.T.C κ ∧ submodule_lattice_lift.low B.T κ ≤ S ∧ S ≤ B.T.o.pow κ
  is_pow_of_succ : ∀ {κ : Type} [Fintype κ] (X : N.Sub κ), finite_strict_complete_distance.is_pow_of_succ X = B.T.rank_in_subset (above X)
  map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (X : N.Sub κ),
    above (X.map t) = B.entropy_dual_of t (above X) ⊔ submodule_lattice_lift.low B.T κ'
  comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (X : N.Sub κ'),
    above (X.preimage_2 t) = B.bridge_backward_map t (above X) ⊓ B.T.o.pow κ

namespace torsion_free_lattice_and_interval_submodules

variable (B : field_bridge_data 𝔽 O M P 𝔓) {ι ι' : Type} [Fintype ι] [Fintype ι']

theorem matrix_map_ring_hom {κ ι : Type} (f : κ → ι) : ite_choice O f = tocomputable_with_exp_bound (ite_choice ℤ f) := by
  ext k i
  simp [ite_choice, tocomputable_with_exp_bound, Matrix.map_apply, apply_ite]

theorem iso_pow_submodule (U : B.distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) : B.iso ι (U.pow ι) = (B.iso Unit U).pow ι := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_pow_eq_inf_comap, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_pow_eq_inf_comap, map_finset_inf]
  refine Finset.inf_congr rfl fun i _ => ?_
  rw [Function.comp_apply, matrix_map_ring_hom, B.matrix_sub_bound]

@[reducible] def strict_complete_instance : strict_complete_distance.{0} O where
  todistance_structure_entropy_decomposition_determinant := B.distance_struct
  strict := by
    intro κ _ A A' h
    rw [← B.rel_commutes] at h
    exact (B.iso κ).le_iff_le.1 (B.T.strict h)
  complete :=
    { up := by
        intro κ _ A hA hfin
        obtain ⟨C, h0, h1⟩ := B.T.complete.up (fun n => B.iso κ (A n))
          (fun m n hmn => (B.iso κ).monotone (hA hmn)) (by simpa only [B.rel_commutes] using hfin)
        refine ⟨(B.iso κ).symm C, fun n => ?_, ?_⟩
        · rw [← B.rel_commutes, OrderIso.apply_symm_apply]
          exact h0 n
        · simpa only [← B.rel_commutes, OrderIso.apply_symm_apply] using h1
      down := by
        intro κ _ A hA hfin
        obtain ⟨C, h0, h1⟩ := B.T.complete.down (fun n => B.iso κ (A n))
          (fun m n hmn => (B.iso κ).monotone (hA hmn)) (by simpa only [B.rel_commutes] using hfin)
        refine ⟨(B.iso κ).symm C, fun n => ?_, ?_⟩
        · rw [← B.rel_commutes, OrderIso.apply_symm_apply]
          exact h0 n
        · simpa only [← B.rel_commutes, OrderIso.apply_symm_apply] using h1 }

abbrev unit_submodule : B.distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit := (B.iso Unit).symm B.T.o

abbrev unit_submodule_one : B.distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit := (B.iso Unit).symm (B.T.power_2 1 B.T.o)

theorem unit_submodule_le : unit_submodule_one B ≤ unit_submodule B := (B.iso Unit).symm.monotone submodule_lattice_lift.one_mul_le_self_submodule_lattice_lift

theorem unit_submodule_rel_ne_infty : (strict_complete_instance B).rel (unit_submodule B) (unit_submodule_one B) ≠ ∞ := by
  show B.distance_struct.rel _ _ ≠ ∞
  rw [← B.rel_commutes, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
  exact submodule_lattice_lift.rel_ne_infinity_submodule_lattice_lift

abbrev interval_submodule_construction : finite_strict_complete_distance.{0} O := (strict_complete_instance B).quotient_submodule (unit_submodule B) (unit_submodule_one B) (unit_submodule_le B) (unit_submodule_rel_ne_infty B)

def submodule_order_embedding : (interval_submodule_construction B).Sub ι ↪o B.T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => B.iso ι ((interval_module_maps.up ι).symm (strict_complete_distance.lift X)))
    fun _ _ => (B.iso ι).le_iff_le.trans ((interval_module_maps.up ι).symm.le_iff_le.trans strict_complete_distance.lift_le_of_uniform_bound)

theorem interval_embedding_apply (X : (interval_submodule_construction B).Sub ι) :
    submodule_order_embedding B X = B.iso ι ((interval_module_maps.up ι).symm (strict_complete_distance.lift X)) := rfl

theorem bot_eq_low : submodule_order_embedding B (⊥ : (interval_submodule_construction B).Sub ι) = submodule_lattice_lift.low B.T ι := by
  rw [interval_embedding_apply, strict_complete_distance.lift_bot_x, ← interval_module_maps.up_pow_commutes, OrderIso.symm_apply_apply, iso_pow_submodule,
    OrderIso.apply_symm_apply]
  exact submodule_lattice_lift.low_eq_sub_one_pow.symm

theorem interval_embedding_top : submodule_order_embedding B (⊤ : (interval_submodule_construction B).Sub ι) = B.T.o.pow ι := by
  rw [interval_embedding_apply, strict_complete_distance.lift_top_x, ← interval_module_maps.up_pow_commutes, OrderIso.symm_apply_apply, iso_pow_submodule,
    OrderIso.apply_symm_apply]

theorem interval_embedding_inf (X Y : (interval_submodule_construction B).Sub ι) : submodule_order_embedding B (X ⊓ Y) = submodule_order_embedding B X ⊓ submodule_order_embedding B Y := by
  rw [interval_embedding_apply, interval_embedding_apply, interval_embedding_apply, strict_complete_distance.lift_preserves_inf_product_matroid_lift, OrderIso.map_inf, OrderIso.map_inf]

theorem interval_embedding_sup (X Y : (interval_submodule_construction B).Sub ι) : submodule_order_embedding B (X ⊔ Y) = submodule_order_embedding B X ⊔ submodule_order_embedding B Y := by
  rw [interval_embedding_apply, interval_embedding_apply, interval_embedding_apply, strict_complete_distance.lift_preserves_sup_product_matroid_lift, OrderIso.map_sup, OrderIso.map_sup]

theorem interval_embedding_map (t : Matrix ι' ι O) (X : (interval_submodule_construction B).Sub ι) :
    submodule_order_embedding B (X.map t) = B.entropy_dual_of t (submodule_order_embedding B X) ⊔ submodule_lattice_lift.low B.T ι' := by
  obtain ⟨Y, hY⟩ := (interval_module_maps.up ι).surjective (strict_complete_distance.lift X)
  rw [interval_embedding_apply, interval_embedding_apply, strict_complete_distance.lift_map_matrix_product_matroid_lift_3, ← hY, ← interval_module_maps.up_map_matrix_commute, ← interval_module_maps.up_pow_commutes,
    ← OrderIso.map_sup, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply, OrderIso.map_sup, iso_pow_submodule,
    OrderIso.apply_symm_apply, ← submodule_lattice_lift.low_eq_sub_one_pow]
  simp only [field_bridge_data.entropy_dual_of, OrderIso.symm_apply_apply]

theorem interval_embedding_comap (t : Matrix ι' ι O) (X : (interval_submodule_construction B).Sub ι') :
    submodule_order_embedding B (X.preimage_2 t) = B.bridge_backward_map t (submodule_order_embedding B X) ⊓ B.T.o.pow ι := by
  obtain ⟨Y, hY⟩ := (interval_module_maps.up ι').surjective (strict_complete_distance.lift X)
  rw [interval_embedding_apply, interval_embedding_apply, strict_complete_distance.comap_matrix_lift, ← hY, ← interval_module_maps.up_comap_matrix_commute, ← interval_module_maps.up_pow_commutes,
    ← OrderIso.map_inf, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply, OrderIso.map_inf, iso_pow_submodule,
    OrderIso.apply_symm_apply]
  simp only [field_bridge_data.bridge_backward_map, OrderIso.symm_apply_apply]

theorem rel_equiv_sub (X Y : (interval_submodule_construction B).Sub ι) : B.T.rel (submodule_order_embedding B X) (submodule_order_embedding B Y) = (interval_submodule_construction B).rel X Y := by
  rw [interval_embedding_apply, interval_embedding_apply, B.rel_commutes, strict_complete_distance.product_module_rel_eq_lift_rel, ← interval_module_maps.rel_up_eq_rel_interval_module_maps_3 B.distance_struct, OrderIso.apply_symm_apply,
    OrderIso.apply_symm_apply]

theorem finite_union_of {S : B.T.Sub ι} (ideal_restriction_norm_bound : submodule_lattice_lift.low B.T ι ≤ S) (ho : S ≤ B.T.o.pow ι) :
    ∃ X : (interval_submodule_construction B).Sub ι, submodule_order_embedding B X = S := by
  have h1 : (unit_submodule_one B).pow ι ≤ (B.iso ι).symm S := by
    rw [← (B.iso ι).le_iff_le, iso_pow_submodule, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply,
      ← submodule_lattice_lift.low_eq_sub_one_pow]
    exact ideal_restriction_norm_bound
  have h2 : (B.iso ι).symm S ≤ (unit_submodule B).pow ι := by
    rw [← (B.iso ι).le_iff_le, iso_pow_submodule, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    exact ho
  refine ⟨strict_complete_distance.lift_to_power (unit_submodule_le B) (unit_submodule_rel_ne_infty B) (interval_module_maps.up ι ((B.iso ι).symm S)), ?_⟩
  rw [interval_embedding_apply, strict_complete_distance.lift_formula, ← interval_module_maps.up_pow_commutes, ← interval_module_maps.up_pow_commutes,
    inf_eq_left.2 ((interval_module_maps.up ι).monotone h2), sup_eq_left.2 ((interval_module_maps.up ι).monotone h1),
    OrderIso.symm_apply_apply, OrderIso.apply_symm_apply]

theorem top_pow_in_center : B.T.o.pow ι ∈ B.T.C ι := B.T.pointwise_bound ι (B.T.o_in_C_unit ι)

def mk_word (ι : Type) [Fintype ι] : Set ((interval_submodule_construction B).Sub ι) := {X | submodule_order_embedding B X ∈ B.T.C ι}

theorem bot_in_family : matroid_structure_entropy_decomposition_determinant_4.matroid_closure_system_algebraic_endomorphism_submodule (M := (interval_submodule_construction B).tomatroid_structure_entropy_decomposition_determinant_4) (mk_word B) where
  bot := by
    intro κ _
    show submodule_order_embedding B (⊥ : (interval_submodule_construction B).Sub κ) ∈ B.T.C κ
    rw [bot_eq_low]
    exact submodule_lattice_lift.low_mem_C
  inf := by
    intro κ _ X Y hX hY
    show submodule_order_embedding B (X ⊓ Y) ∈ B.T.C κ
    rw [interval_embedding_inf]
    exact (B.T.C κ).inf_mem hX hY
  sup := by
    intro κ _ X Y hX hY
    show submodule_order_embedding B (X ⊔ Y) ∈ B.T.C κ
    rw [interval_embedding_sup]
    exact (B.T.C κ).sup_mem hX hY
  map := by
    intro κ κ' _ _ t X hX
    show submodule_order_embedding B (X.map t) ∈ B.T.C κ'
    rw [interval_embedding_map]
    exact (B.T.C κ').sup_mem (B.field_bridge t _ hX) submodule_lattice_lift.low_mem_C
  comap := by
    intro κ κ' _ _ t X hX
    show submodule_order_embedding B (X.preimage_2 t) ∈ B.T.C κ
    rw [interval_embedding_comap, inf_comm]
    exact B.matrix_sieve_property t _ (top_pow_in_center B) _ hX

theorem torsion_free_submodule_le_radical (ι : Type) [Fintype ι] : valued_lattice.epsilon_closure (L := (interval_submodule_construction B).Sub ι) (mk_word B ι) ⊆ mk_word B ι := by
  intro X hX
  have hε : ∀ n : ℕ, ∃ Y ∈ mk_word B ι, valued_lattice.D1_lt_d X Y < 1 / ((n : ℝ) + 1) := fun n =>
    hX _ Nat.one_div_pos_of_nat
  choose Y hY hd using hε
  have hL : ∀ n, submodule_order_embedding B (Y n) ∈ B.T.L ι := by
    intro n
    have h1 : submodule_lattice_lift.low B.T ι ≤ submodule_order_embedding B (Y n) :=
      (bot_eq_low B).symm.trans_le ((submodule_order_embedding B).monotone bot_le)
    have h2 := B.T.sup_power_mem 1 (submodule_order_embedding B (Y n)) (hY n)
    rwa [sup_eq_left.2 h1] at h2
  refine B.T.pointwise_bound ι (B.T.closed (fun n => submodule_order_embedding B (Y n)) (submodule_order_embedding B X) hL ?_)
  simp only [rel_equiv_sub]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) ?_ (fun _ => zero_le) (fun n => ?_)
  · simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [finite_strict_complete_distance.rel_eq_ofReal_rel, finite_strict_complete_distance.rel_eq_ofReal_rel,
      ← ENNReal.ofReal_add (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _) (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _), ← valued_lattice.dist_eq_rel_add, valued_lattice.dist_comm_modular_lattice_metric_3]
    exact ENNReal.ofReal_le_ofReal (hd n).le

def torsion_free_lattice : finite_strict_complete_distance.{0} O :=
  finite_strict_complete_distance.intro_2 (distance_structure_entropy_decomposition_determinant.intro_2 _ _ (finite_strict_complete_distance.closure_induced_relation_respects (bot_in_family B))) (finite_strict_complete_distance.closure_strict_monotone (bot_in_family B) (torsion_free_submodule_le_radical B))

def torsion_free_lattice_order_embedding {κ : Type} [Fintype κ] : (torsion_free_lattice B).Sub κ ↪o B.T.Sub κ :=
  OrderEmbedding.ofMapLEIff (fun X => submodule_order_embedding B ((bot_in_family B).hom_to_matroid.app κ X)) fun _ _ =>
    (submodule_order_embedding B).le_iff_le.trans Iff.rfl

theorem torsion_free_lattice_embedding_coe {κ : Type} [Fintype κ] (X : (torsion_free_lattice B).Sub κ) :
    torsion_free_lattice_order_embedding B X = submodule_order_embedding B ((bot_in_family B).hom_to_matroid.app κ X) := rfl

end torsion_free_lattice_and_interval_submodules

open torsion_free_lattice_and_interval_submodules in
theorem nonempty_torsion_free_lattice (B : field_bridge_data 𝔽 O M P 𝔓) : Nonempty (sub_object_structure B) := by
  refine ⟨{ N := torsion_free_lattice B, above := torsion_free_lattice_order_embedding B, range := ?_, is_pow_of_succ := ?_, map := ?_, comap := ?_ }⟩
  · intro κ _ S
    constructor
    · rintro ⟨X, rfl⟩
      have hX : (bot_in_family B).hom_to_matroid.app κ X ∈ mk_word B κ := by
        rw [← (bot_in_family B).closure_range_eq_C]
        exact ⟨X, rfl⟩
      refine ⟨hX, ?_, ?_⟩
      · exact (bot_eq_low B).symm.trans_le ((submodule_order_embedding B).monotone bot_le)
      · exact ((submodule_order_embedding B).monotone le_top).trans_eq (interval_embedding_top B)
    · rintro ⟨hS, ideal_restriction_norm_bound, ho⟩
      obtain ⟨X', hX'⟩ := finite_union_of B ideal_restriction_norm_bound ho
      have hmem : X' ∈ mk_word B κ := by
        show submodule_order_embedding B X' ∈ B.T.C κ
        rw [hX']
        exact hS
      rw [← (bot_in_family B).closure_range_eq_C] at hmem
      obtain ⟨X, rfl⟩ := hmem
      exact ⟨X, hX'⟩
  · intro κ _ X
    show ((interval_submodule_construction B).rel ((bot_in_family B).hom_to_matroid.app κ X) ⊥).toReal =
      B.T.rank_in_subset (submodule_order_embedding B ((bot_in_family B).hom_to_matroid.app κ X))
    rw [← rel_equiv_sub, bot_eq_low]
    rfl
  · intro κ κ' _ _ t X
    rw [torsion_free_lattice_embedding_coe, torsion_free_lattice_embedding_coe, ← interval_embedding_map]
    rfl
  · intro κ κ' _ _ t X
    rw [torsion_free_lattice_embedding_coe, torsion_free_lattice_embedding_coe, ← interval_embedding_comap]
    rfl

theorem sub_object_structure.top_val {B : field_bridge_data 𝔽 O M P 𝔓} (l : sub_object_structure B) : l.N.top_val = 1 := by
  have htop : l.above (⊤ : l.N.Sub Unit) = B.T.o.pow Unit := by
    refine le_antisymm ((l.range _).1 ⟨⊤, rfl⟩).2.2 ?_
    obtain ⟨X, hX⟩ := (l.range (B.T.o.pow Unit)).2
      ⟨torsion_free_lattice_and_interval_submodules.top_pow_in_center B, submodule_lattice_lift.low_bound_le_K_component, le_rfl⟩
    rw [← hX]
    exact l.above.monotone le_top
  rw [finite_strict_complete_distance.top_val, l.is_pow_of_succ, htop, (ring_like_structure_on_relation.full_space_is_valid (T := B.T) (ι := Unit)).2]
  simp

end spectral_character_approximation.matroid_extension
