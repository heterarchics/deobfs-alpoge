module

public import Proofs.empty_module_placeholder_3
public import Proofs.matrix_kronecker_submodule_maps
public import Proofs.matroid_closure_system
import Proofs.submodule_pow_relations

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

namespace submodule_lattice_lift
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev low (T : ring_like_structure_on_relation) (ι : Type) [Fintype ι] : T.Sub ι := T.power_2 1 (T.o.pow ι)

theorem low_mem_C : low T ι ∈ T.C ι := T.power_in_span_2 1 _ ring_like_structure_on_relation.pow_in_class
theorem low_le_K : low T ι ≤ T.o.pow ι := T.infl_bound_via 1 zero_le_one _ ring_like_structure_on_relation.pow_in_class
theorem T_o_in_C_unit : T.o ∈ T.C Unit := sub_pow_unit_eq_id T.o ▸ ring_like_structure_on_relation.pow_in_class
theorem low_eq_sub_one_pow : low T ι = (T.power_2 1 T.o).pow ι := ring_like_structure_on_relation.eval_commutes_with_pow 1 T_o_in_C_unit
theorem low_map_le_low (t : Matrix κ ι ℤ) : (low T ι).map t ≤ low T κ := by
  rw [low_eq_sub_one_pow, low_eq_sub_one_pow]
  exact sub_pow_map_le t _
theorem low_sum_eq : low T (ι ⊕ κ) = (low T ι).Sub_sum (low T κ) := by
  rw [low_eq_sub_one_pow, low_eq_sub_one_pow, low_eq_sub_one_pow, pow_add_sub]
theorem rel_low_ne_infty {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.rel S (low T ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (ring_like_structure_on_relation.eval_of_le_member_in_le 1 (T.T_o_in_C_unit ι))).2 (T.rel_mono_left_modular_lattice_metric_2 ho _)
theorem map_le_o_pow (t : Matrix κ ι ℤ) {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (sub_map_mono t ho).trans (sub_pow_map_le t _)
theorem join_le_o_pow_sum {S : T.Sub ι} {B : T.Sub κ} (ho : S ≤ T.o.pow ι) (ho' : B ≤ T.o.pow κ) :
    S.Sub_sum B ≤ T.o.pow (ι ⊕ κ) := (submodule_prod_mono ho ho').trans (pow_add_sub _).ge
theorem sub_one_mem_C {S : T.Sub ι} (hS : S ∈ T.C ι) : T.shift_join 1 S ∈ T.C ι := (T.C ι).sup_mem hS low_mem_C
theorem sub_one_le_o_pow {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.shift_join 1 S ≤ T.o.pow ι := sup_le ho low_le_K
theorem sub_one_eq_self_of_low_le {S : T.Sub ι} (h : low T ι ≤ S) : T.shift_join 1 S = S := sup_eq_left.2 h

structure Lift (T : ring_like_structure_on_relation) (R : Type) [CommRing R] where
  M : finite_strict_complete_distance.{0} R
  above : ∀ {ι : Type} [Fintype ι], M.Sub ι ↪o T.Sub ι
  range : ∀ {ι} [Fintype ι] (S : T.Sub ι), (∃ X, above X = S) ↔ S ∈ T.C ι ∧ low T ι ≤ S ∧ S ≤ T.o.pow ι
  log_cubed_bound : ∀ {ι} [Fintype ι] (X : M.Sub ι), finite_strict_complete_distance.log_cubed_bound X = T.rank_in_subset (above X)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub ι),
    above (X.map (matrix_map_int_to_ring R t)) = (above X).map t ⊔ low T κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
    above (X.reindex_T (matrix_map_int_to_ring R t)) = (above X).reindex_T t ⊓ T.o.pow ι

namespace Lift
variable {R : Type} [CommRing R] (l : Lift T R)

theorem mem_2 (X : l.M.Sub ι) : l.above X ∈ T.C ι := ((l.range _).1 ⟨X, rfl⟩).1
theorem low_le_K (X : l.M.Sub ι) : low T ι ≤ l.above X := ((l.range _).1 ⟨X, rfl⟩).2.1
theorem above_le_top_pow (X : l.M.Sub ι) : l.above X ≤ T.o.pow ι := ((l.range _).1 ⟨X, rfl⟩).2.2
theorem closure_top_eq_a_pow : l.above (⊤ : l.M.Sub ι) = T.o.pow ι := by
  obtain ⟨X, hX⟩ := (l.range (T.o.pow ι)).2 ⟨ring_like_structure_on_relation.pow_in_class, submodule_lattice_lift.low_le_K, le_rfl⟩
  exact le_antisymm (l.above_le_top_pow ⊤) (hX ▸ l.above.monotone le_top)
theorem bot_sub_eq_pow_succ : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, hX⟩ := (l.range (low T ι)).2 ⟨low_mem_C, le_rfl, submodule_lattice_lift.low_le_K⟩
  exact le_antisymm (hX ▸ l.above.monotone bot_le) (l.low_le_K ⊥)
theorem lift_sub_sup (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, morphism_evaluation_at_points⟩ := (l.range (l.above X ⊔ l.above Y)).2
    ⟨(T.C ι).sup_mem (l.mem_2 X) (l.mem_2 Y), le_sup_of_le_left (l.low_le_K X), sup_le (l.above_le_top_pow X) (l.above_le_top_pow Y)⟩
  refine le_antisymm (morphism_evaluation_at_points ▸ l.above.monotone (sup_le ?_ ?_))
    (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  exacts [l.above.le_iff_le.1 (morphism_evaluation_at_points ▸ le_sup_left), l.above.le_iff_le.1 (morphism_evaluation_at_points ▸ le_sup_right)]
theorem lift_sub_inf (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, morphism_evaluation_at_points⟩ := (l.range (l.above X ⊓ l.above Y)).2
    ⟨(T.C ι).inf_mem (l.mem_2 X) (l.mem_2 Y), le_inf (l.low_le_K X) (l.low_le_K Y), inf_le_of_left_le (l.above_le_top_pow X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right))
    (morphism_evaluation_at_points ▸ l.above.monotone (le_inf ?_ ?_))
  exacts [l.above.le_iff_le.1 (morphism_evaluation_at_points ▸ inf_le_left), l.above.le_iff_le.1 (morphism_evaluation_at_points ▸ inf_le_right)]
theorem above_sum_commutes (X : l.M.Sub ι) (Y : l.M.Sub κ) :
    l.above (X.Sub_sum Y : l.M.Sub (ι ⊕ κ)) = (l.above X).Sub_sum (l.above Y) := by
  have cast : ∀ {α β : Type} (f : α → β), if_then_pick R f = matrix_map_int_to_ring R (if_then_pick ℤ f) := fun f =>
    (reindex_map_ring_hom (Int.castRingHom R) f).symm
  rw [submodule_prod_eq_inf_map, lift_sub_inf, cast, cast, l.comap, l.comap, ← inf_inf_distrib_right, ← submodule_prod_eq_inf_map,
    inf_eq_left.2 (join_le_o_pow_sum (l.above_le_top_pow X) (l.above_le_top_pow Y))]
theorem top_val : l.M.top_val = 1 := by
  rw [finite_strict_complete_distance.top_val, l.log_cubed_bound, closure_top_eq_a_pow, ring_like_structure_on_relation.top_submodule_is_full_rank.2, Fintype.card_unit, Nat.cast_one]

def shift_y (l : Lift T ℤ) {N : finite_strict_complete_distance.{0} R} (B : finite_strict_complete_distance.matroid_extension l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := (B.app _).symm.surjective.exists.symm.trans (l.range S)
  log_cubed_bound X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    simpa [B.log_cubed_bound_app] using l.log_cubed_bound A
  map t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.map (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).map t ⊔ _
    rw [← B.graded_component_homomorphism_compat, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.map t A
  comap t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.reindex_T (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).reindex_T t ⊓ _
    rw [← B.reindex_t_app, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.comap t A
end Lift

theorem one_mul_le_self_submodule_lattice_lift : T.power_2 1 T.o ≤ T.o := T.infl_bound_via 1 zero_le_one _ T_o_in_C_unit
theorem rel_c_pow_finite : T.rel T.o (T.power_2 1 T.o) ≠ ∞ := by
  simpa only [low, sub_pow_unit_eq_id] using rel_low_ne_infty (le_refl (T.o.pow Unit))

abbrev int_valuation (T : ring_like_structure_on_relation) : finite_strict_complete_distance.{0} ℤ := T.tostrict_complete_distance.le_sq_bound T.o (T.power_2 1 T.o) one_mul_le_self_submodule_lattice_lift rel_c_pow_finite

def def_structured_instance : (int_valuation T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (interval_module_maps.up ι).symm (strict_complete_distance.lift X)) fun _ _ =>
    (interval_module_maps.up ι).symm.le_iff_le.trans strict_complete_distance.lift_le_of_bound

theorem embedding_up_lift (X : (int_valuation T).Sub ι) : interval_module_maps.up ι (def_structured_instance X) = strict_complete_distance.lift X := (interval_module_maps.up ι).apply_symm_apply _
theorem embedding_inf (X Y : (int_valuation T).Sub ι) : def_structured_instance (X ⊓ Y) = def_structured_instance X ⊓ def_structured_instance Y :=
  (congrArg (interval_module_maps.up ι).symm (strict_complete_distance.lift_inf_2 X Y)).trans ((interval_module_maps.up ι).symm.map_inf _ _)
theorem embedding_sup (X Y : (int_valuation T).Sub ι) : def_structured_instance (X ⊔ Y) = def_structured_instance X ⊔ def_structured_instance Y :=
  (congrArg (interval_module_maps.up ι).symm (strict_complete_distance.lift_sup_2 X Y)).trans ((interval_module_maps.up ι).symm.map_sup _ _)
theorem embedding_bot : def_structured_instance (⊥ : (int_valuation T).Sub ι) = low T ι :=
  (interval_module_maps.up ι).symm_apply_eq.2 <| strict_complete_distance.lift_bot_x.trans <| by rw [low_eq_sub_one_pow, interval_module_maps.up_pow_eq_restrict]
theorem top_eq_pow_submodule_lattice_lift_2 : def_structured_instance (⊤ : (int_valuation T).Sub ι) = T.o.pow ι :=
  (interval_module_maps.up ι).symm_apply_eq.2 <| strict_complete_distance.lift_top_2.trans <| by rw [interval_module_maps.up_pow_eq_restrict]
theorem map_matrix_submodule_lattice_lift (t : Matrix κ ι ℤ) (X : (int_valuation T).Sub ι) :
    def_structured_instance (X.map t : (int_valuation T).Sub κ) = (def_structured_instance X).map t ⊔ low T κ :=
  (interval_module_maps.up κ).symm_apply_eq.2 <| (strict_complete_distance.lift_on_image_of_j t X).trans <| by
    rw [OrderIso.map_sup, interval_module_maps.up_map_commutes, low_eq_sub_one_pow, interval_module_maps.up_pow_eq_restrict, embedding_up_lift]
theorem preimage_matrix (t : Matrix κ ι ℤ) (X : (int_valuation T).Sub κ) :
    def_structured_instance (X.reindex_T t : (int_valuation T).Sub ι) = (def_structured_instance X).reindex_T t ⊓ T.o.pow ι :=
  (interval_module_maps.up ι).symm_apply_eq.2 <| (strict_complete_distance.lift_kronecker_map_eq_inf t X).trans <| by
    rw [OrderIso.map_inf, interval_module_maps.up_comap_commutes, interval_module_maps.up_pow_eq_restrict, embedding_up_lift]
theorem preserves_relation_submodule_lattice_lift (X Y : (int_valuation T).Sub ι) : T.rel (def_structured_instance X) (def_structured_instance Y) = (int_valuation T).rel X Y := by
  rw [← interval_module_maps.rel_up_eq_rel_interval_module_maps_2 T.todistance_structure_entropy_decomposition_determinant, embedding_up_lift, embedding_up_lift]
  rfl
theorem finite_ball_covering {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (int_valuation T).Sub ι, def_structured_instance X = S :=
  ⟨strict_complete_distance.project_2 one_mul_le_self_submodule_lattice_lift rel_c_pow_finite (interval_module_maps.up ι S), (interval_module_maps.up ι).symm_apply_eq.2 <| (interval_module_maps.proj_interval_up one_mul_le_self_submodule_lattice_lift S).trans <|
    by rw [inf_eq_left.2 ho, ← low_eq_sub_one_pow, sup_eq_left.2 h]⟩

private theorem membership_transport_eq {S S' : T.Sub ι} (e : S = S') (h : S' ∈ T.C ι) : S ∈ T.C ι := e ▸ h

theorem galois_connection_bot : matroid_closure_system_algebraic_endomorphism_submodule (M := (int_valuation T).tomatroid_structure_entropy_decomposition_determinant_2) fun ι _ => {X | def_structured_instance X ∈ T.C ι} where
  bot _ _ := membership_transport_eq embedding_bot low_mem_C
  inf {ι} _ X Y hX hY := membership_transport_eq (embedding_inf X Y) ((T.C ι).inf_mem hX hY)
  sup {ι} _ X Y hX hY := membership_transport_eq (embedding_sup X Y) ((T.C ι).sup_mem hX hY)
  map {_ κ} _ _ t X hX := membership_transport_eq (map_matrix_submodule_lattice_lift t X) ((T.C κ).sup_mem (T.map_preserves t _ hX) low_mem_C)
  comap t X hX :=
    membership_transport_eq ((preimage_matrix t X).trans (inf_comm _ _)) (T.inf_map_2 t _ ring_like_structure_on_relation.pow_in_class _ hX)

theorem closure_subset_self (ι : Type) [Fintype ι] :
    valued_lattice.epsilon_closure (L := (int_valuation T).Sub ι) {X | def_structured_instance X ∈ T.C ι} ⊆ {X | def_structured_instance X ∈ T.C ι} := by
  intro X hX
  choose Y hY d using fun n : ℕ => hX (1 / (n + 1)) Nat.one_div_pos_of_nat
  refine T.pointwise_bound ι (T.closed (fun n => def_structured_instance (Y n)) _ (fun n => ?_) ?_)
  · have h := T.sup_power_mem 1 _ (hY n)
    rwa [sup_eq_left.2 (embedding_bot.ge.trans (def_structured_instance.monotone bot_le))] at h
  · have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => valued_lattice.symmetric_rel_nonneg X (Y n)) (fun n => (d n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    refine lim.congr fun n => ?_
    rw [preserves_relation_submodule_lattice_lift, preserves_relation_submodule_lattice_lift, finite_strict_complete_distance.rel_eq_ofReal, finite_strict_complete_distance.rel_eq_ofReal, valued_lattice.dist_comm_modular_lattice_metric_2, valued_lattice.symmetric_rel_decomposition,
      ENNReal.ofReal_add (valued_lattice.rel_nonneg_modular_lattice_metric_2 ..) (valued_lattice.rel_nonneg_modular_lattice_metric_2 ..)]

theorem gen_sub_iterate (T : ring_like_structure_on_relation) : Nonempty (Lift T ℤ) := by
  refine ⟨finite_strict_complete_distance.of_fintype_sum _ (finite_strict_complete_distance.strict_morphism_from_matroid galois_connection_bot closure_subset_self), fun {ι} _ => OrderEmbedding.ofMapLEIff
    (fun X => def_structured_instance (galois_connection_bot.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra.app ι X)) fun _ _ => def_structured_instance.le_iff_le, fun {ι} _ S => ⟨?_, fun ⟨hS, h, ho⟩ => ?_⟩,
    fun X => ?_, fun t X => map_matrix_submodule_lattice_lift t (galois_connection_bot.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra.app _ X), fun t X => preimage_matrix t (galois_connection_bot.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra.app _ X)⟩
  · rintro ⟨X, rfl⟩
    exact ⟨galois_connection_bot.range_of_hom_eq_closures.le ⟨X, rfl⟩, embedding_bot.ge.trans (def_structured_instance.monotone bot_le),
      (def_structured_instance.monotone le_top).trans top_eq_pow_submodule_lattice_lift_2.le⟩
  · obtain ⟨X, rfl⟩ := finite_ball_covering h ho
    obtain ⟨Y, rfl⟩ := galois_connection_bot.range_of_hom_eq_closures.ge (show X ∈ {X | def_structured_instance X ∈ T.C ι} from hS)
    exact ⟨Y, rfl⟩
  · rw [ring_like_structure_on_relation.rank_in_subset, ← low, ← embedding_bot]
    exact congrArg ENNReal.toReal (preserves_relation_submodule_lattice_lift _ _).symm

theorem Lift.lift_above_matrix_of (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit => q) = q • (1 : Matrix Unit Unit ℤ) := by ext; simp
  rw [e, ← l.closure_top_eq_a_pow]
  exact l.map _ ⊤

theorem lift_rat_nonempty (h : T.scalar_map_trivial_property) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := gen_sub_iterate T
  obtain ⟨N, ⟨B⟩⟩ := finite_strict_complete_distance.matroid_extension_int_to_rat l.M fun q hq => by
    have surjective_cover : Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit) = ⊤ := l.above.injective <| by
      rw [l.lift_above_matrix_of, h _ ring_like_structure_on_relation.pow_in_class q hq, l.closure_top_eq_a_pow, sup_eq_left.2 low_le_K]
    have e := finite_strict_complete_distance.entropy_map_add_comap (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit)
    rw [surjective_cover, top_inf_eq, left_eq_add] at e
    exact (finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 bot_le (e.trans finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation.symm).le).symm
  exact ⟨l.shift_y B⟩

theorem lift_zmod_nonempty (P : ℕ) [hP : Fact P.Prime] (h : T.scalar_map_padic_val_property P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := gen_sub_iterate T
  obtain ⟨N, ⟨B⟩⟩ := finite_strict_complete_distance.matroid_extension_int_to_zmod l.M P <| l.above.injective <| by
    rw [l.lift_above_matrix_of, h _ ring_like_structure_on_relation.pow_in_class P (Int.natCast_ne_zero.2 hP.out.ne_zero), padicValInt_self, Nat.cast_one,
      l.bot_sub_eq_pow_succ, sup_idem]
  exact ⟨l.shift_y B⟩
end submodule_lattice_lift

end entropy_decomposition_determinant
