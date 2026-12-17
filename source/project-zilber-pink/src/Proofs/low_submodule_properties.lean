module
public import Proofs.empty_module_placeholder_4
public import Proofs.matrix_reindex_submodule
public import Proofs.matroid_closure_system
import Proofs.pow_submodule_relation

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

namespace submodule_lattice_lift
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev low (T : ring_like_structure_on_relation) (ι : Type) [Fintype ι] : T.Sub ι := T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow ι)

theorem low_in_set_truncated_gauge_approximation_3 : low T ι ∈ T.C ι := T.power_in_span 1 _ ring_like_structure_on_relation.pow_in_class
theorem low_bound_le_K_component : low T ι ≤ T.o.pow ι := T.infl_bound_via 1 zero_le_one _ ring_like_structure_on_relation.pow_in_class
theorem o_in_C_unit : T.o ∈ T.C Unit := ring_like_structure_on_relation.sub_pow_unit_eq_id T.o ▸ ring_like_structure_on_relation.pow_in_class
theorem low_eq_sub_one_pow : low T ι = (T.nat_poly_bound_growth_bound_predicates 1 T.o).pow ι := ring_like_structure_on_relation.power_le_exp_ge_two 1 o_in_C_unit
theorem low_map_le_low (t : Matrix κ ι ℤ) : (low T ι).map t ≤ low T κ := by
  rw [low_eq_sub_one_pow, low_eq_sub_one_pow]
  exact pow_map_le_pow_interval_module_maps t _
theorem low_sum_eq : low T (ι ⊕ κ) = (low T ι).sum_submodule (low T κ) := by
  rw [low_eq_sub_one_pow, low_eq_sub_one_pow, low_eq_sub_one_pow, pow_sum_decomp]
theorem rel_low_ne_infty {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.rel S (low T ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (ring_like_structure_on_relation.eval_of_le_member_in_le 1 (T.o_in_C_unit ι))).2 (T.rel_mono_left_modular_lattice_metric_3 ho _)
theorem map_le_o_pow (t : Matrix κ ι ℤ) {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (sub_map_mono t ho).trans (pow_map_le_pow_interval_module_maps t _)
theorem sub_pow_sum_le {S : T.Sub ι} {B : T.Sub κ} (ho : S ≤ T.o.pow ι) (ho' : B ≤ T.o.pow κ) :
    S.sum_submodule B ≤ T.o.pow (ι ⊕ κ) :=
  (sub_sup_monotone ho ho').trans_eq (pow_sum_decomp _).symm
theorem sub_one_mem_C {S : T.Sub ι} (hS : S ∈ T.C ι) : T.holds_for_small_eta 1 S ∈ T.C ι := (T.C ι).sup_mem hS low_in_set_truncated_gauge_approximation_3
theorem sub_one_le_o_pow {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.holds_for_small_eta 1 S ≤ T.o.pow ι := sup_le ho low_bound_le_K_component
theorem sub_one_eq_self_of_low_le {S : T.Sub ι} (h : low T ι ≤ S) : T.holds_for_small_eta 1 S = S := sup_eq_left.2 h

omit [Fintype ι] [Fintype κ] in
private theorem id_matrix (t : Matrix κ ι ℤ) : matrix_map_int_to_ring ℤ t = t := Matrix.ext fun _ _ => by simp [matrix_map_int_to_ring]

omit [Fintype ι] [Fintype κ] in
private theorem integer_matrix_map_commutes_submodule_lattice_lift {R : Type} [CommRing R] (t : Matrix κ ι ℤ) :
    (matrix_map_int_to_ring ℤ t).map (algebraMap ℤ R) = matrix_map_int_to_ring R t := Matrix.ext fun _ _ => by simp [matrix_map_int_to_ring]

structure Lift (T : ring_like_structure_on_relation) (R : Type) [CommRing R] where
  M : finite_strict_complete_distance.{0} R
  above : ∀ {ι : Type} [Fintype ι], M.Sub ι ↪o T.Sub ι
  range : ∀ {ι} [Fintype ι] (S : T.Sub ι), (∃ X, above X = S) ↔ S ∈ T.C ι ∧ low T ι ≤ S ∧ S ≤ T.o.pow ι
  theta_log_map : ∀ {ι} [Fintype ι] (X : M.Sub ι), finite_strict_complete_distance.theta_log_map X = T.rank_in_subset (above X)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub ι),
    above (X.map (matrix_map_int_to_ring R t)) = (above X).map t ⊔ low T κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
    above (X.preimage_2 (matrix_map_int_to_ring R t)) = (above X).preimage_2 t ⊓ T.o.pow ι

namespace Lift
variable {R : Type} [CommRing R] (l : Lift T R)

theorem lift_zero_mem (X : l.M.Sub ι) : l.above X ∈ T.C ι := ((l.range _).1 ⟨X, rfl⟩).1
theorem low_bound_le_K_component (X : l.M.Sub ι) : low T ι ≤ l.above X := ((l.range _).1 ⟨X, rfl⟩).2.1
theorem above_le_top_pow (X : l.M.Sub ι) : l.above X ≤ T.o.pow ι := ((l.range _).1 ⟨X, rfl⟩).2.2
theorem maps_top : l.above (⊤ : l.M.Sub ι) = T.o.pow ι := by
  obtain ⟨X, e⟩ := (l.range (T.o.pow ι)).2 ⟨ring_like_structure_on_relation.pow_in_class, submodule_lattice_lift.low_bound_le_K_component, le_rfl⟩
  refine (l.above_le_top_pow ⊤).antisymm ?_
  rw [← e]
  exact l.above.monotone le_top
theorem maps_bot : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, e⟩ := (l.range (low T ι)).2 ⟨low_in_set_truncated_gauge_approximation_3, le_rfl, submodule_lattice_lift.low_bound_le_K_component⟩
  refine le_antisymm ?_ (l.low_bound_le_K_component ⊥)
  rw [← e]
  exact l.above.monotone bot_le
theorem lift_sub_sup (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).sup_mem (l.lift_zero_mem X) (l.lift_zero_mem Y), le_sup_of_le_left (l.low_bound_le_K_component X),
    sup_le (l.above_le_top_pow X) (l.above_le_top_pow Y)⟩
  refine le_antisymm ?_ (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  rw [← e]
  exact l.above.monotone (sup_le (l.above.le_iff_le.1 (e ▸ le_sup_left)) (l.above.le_iff_le.1 (e ▸ le_sup_right)))
theorem lift_sub_inf (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).inf_mem (l.lift_zero_mem X) (l.lift_zero_mem Y), le_inf (l.low_bound_le_K_component X) (l.low_bound_le_K_component Y),
    inf_le_of_left_le (l.above_le_top_pow X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right)) ?_
  rw [← e]
  exact l.above.monotone (le_inf (l.above.le_iff_le.1 (e ▸ inf_le_left)) (l.above.le_iff_le.1 (e ▸ inf_le_right)))
theorem above_compatible_with_wedging (X : l.M.Sub ι) (Y : l.M.Sub κ) :
    l.above (X.sum_submodule Y : l.M.Sub (ι ⊕ κ)) = (l.above X).sum_submodule (l.above Y) := by
  have hs : ∀ {α β : Type} (f : α → β), matrix_map_int_to_ring R (ite_choice ℤ f) = ite_choice R f := fun f =>
    Matrix.ext fun _ _ => by simp only [matrix_map_int_to_ring, ite_choice, Matrix.map_apply]; split_ifs <;> simp
  rw [sub_sup_eq_inf_comap_inl_inr, ← hs, ← hs, l.lift_sub_inf, l.comap, l.comap, inf_inf_inf_comm, inf_idem, sub_sup_eq_inf_comap_inl_inr,
    inf_eq_left.2 (sub_sup_eq_inf_comap_inl_inr (l.above X) (l.above Y) ▸ sub_pow_sum_le (l.above_le_top_pow X) (l.above_le_top_pow Y))]
theorem lift_sum_formula : l.M.lift_sum_formula = 1 := by
  rw [finite_strict_complete_distance.lift_sum_formula, l.theta_log_map, l.maps_top, ring_like_structure_on_relation.full_space_is_valid.2]
  simp

def shift_y (l : Lift T ℤ) {N : finite_strict_complete_distance.{0} R} (B : finite_strict_complete_distance.matroid_extension l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := ⟨fun ⟨X, e⟩ => (l.range S).1 ⟨_, e⟩, fun h => let ⟨X, e⟩ := (l.range S).2 h
    ⟨B.app _ X, by simpa using e⟩⟩
  theta_log_map X := by
    have e := B.log_cubed_bound_app _ ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply] at e
    exact e.trans (l.theta_log_map _)
  map t X := by
    have e := B.eval_map_commutes_group_action_estimates (matrix_map_int_to_ring ℤ t) ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply, integer_matrix_map_commutes_submodule_lattice_lift] at e
    simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding, ← e,
      OrderIso.symm_apply_apply, l.map]
  comap t X := by
    have e := B.reindex_t_app (matrix_map_int_to_ring ℤ t) ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply, integer_matrix_map_commutes_submodule_lattice_lift] at e
    simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding, ← e,
      OrderIso.symm_apply_apply, l.comap]
end Lift

theorem one_mul_le_self_submodule_lattice_lift : T.nat_poly_bound_growth_bound_predicates 1 T.o ≤ T.o := T.infl_bound_via 1 zero_le_one _ o_in_C_unit
theorem rel_ne_infinity_submodule_lattice_lift : T.rel T.o (T.nat_poly_bound_growth_bound_predicates 1 T.o) ≠ ∞ := by
  have h := rel_low_ne_infty (T := T) (S := T.o.pow Unit) le_rfl
  rwa [low_eq_sub_one_pow, ring_like_structure_on_relation.sub_pow_unit_eq_id, ring_like_structure_on_relation.sub_pow_unit_eq_id] at h

abbrev int_valuation (T : ring_like_structure_on_relation) : finite_strict_complete_distance.{0} ℤ := T.tostrict_complete_distance.e_is_idempotent T.o (T.nat_poly_bound_growth_bound_predicates 1 T.o) one_mul_le_self_submodule_lattice_lift rel_ne_infinity_submodule_lattice_lift

def diophantine_union : (int_valuation T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (interval_module_maps.up ι).symm (strict_complete_distance.lift X)) fun _ _ =>
    (interval_module_maps.up ι).symm.le_iff_le.trans strict_complete_distance.real_inequality_chain_2

theorem up_eq_lift (X : (int_valuation T).Sub ι) : interval_module_maps.up ι (diophantine_union X) = strict_complete_distance.lift X :=
  (interval_module_maps.up ι).apply_symm_apply _
theorem inf_submodule_lattice_lift (X Y : (int_valuation T).Sub ι) : diophantine_union (X ⊓ Y) = diophantine_union X ⊓ diophantine_union Y :=
  (interval_module_maps.up ι).injective (by rw [OrderIso.map_inf, up_eq_lift, up_eq_lift, up_eq_lift, strict_complete_distance.lift_preserves_inf_product_matroid_lift])
theorem sup_submodule_lattice_lift (X Y : (int_valuation T).Sub ι) : diophantine_union (X ⊔ Y) = diophantine_union X ⊔ diophantine_union Y :=
  (interval_module_maps.up ι).injective (by rw [OrderIso.map_sup, up_eq_lift, up_eq_lift, up_eq_lift, strict_complete_distance.lift_preserves_sup_product_matroid_lift])
theorem bot_eq_low : diophantine_union (⊥ : (int_valuation T).Sub ι) = low T ι :=
  (interval_module_maps.up ι).injective (by rw [up_eq_lift, strict_complete_distance.lift_bot_x, low_eq_sub_one_pow, interval_module_maps.up_pow_commutes])
theorem top_eq_pow_submodule_lattice_lift_3 : diophantine_union (⊤ : (int_valuation T).Sub ι) = T.o.pow ι :=
  (interval_module_maps.up ι).injective (by rw [up_eq_lift, strict_complete_distance.lift_top_2, interval_module_maps.up_pow_commutes])
theorem map_submodule_lattice_lift (t : Matrix κ ι ℤ) (X : (int_valuation T).Sub ι) :
    diophantine_union (X.map t : (int_valuation T).Sub κ) = (diophantine_union X).map t ⊔ low T κ :=
  (interval_module_maps.up κ).injective (by
    rw [up_eq_lift, strict_complete_distance.lift_map_matrix_product_matroid_lift_3, OrderIso.map_sup, interval_module_maps.up_map_a_eq_up, up_eq_lift, low_eq_sub_one_pow, interval_module_maps.up_pow_commutes])
theorem comap_submodule_lattice_lift (t : Matrix κ ι ℤ) (X : (int_valuation T).Sub κ) :
    diophantine_union (X.preimage_2 t : (int_valuation T).Sub ι) = (diophantine_union X).preimage_2 t ⊓ T.o.pow ι :=
  (interval_module_maps.up ι).injective (by
    rw [up_eq_lift, strict_complete_distance.comap_matrix_lift, OrderIso.map_inf, interval_module_maps.up_comap_matrix_commute, up_eq_lift, interval_module_maps.up_pow_commutes])
theorem rel_equiv_sub (X Y : (int_valuation T).Sub ι) : T.rel (diophantine_union X) (diophantine_union Y) = (int_valuation T).rel X Y := by
  rw [← interval_module_maps.rel_up_eq_rel_interval_module_maps_3 T.todistance_structure_entropy_decomposition_determinant (diophantine_union X) (diophantine_union Y), up_eq_lift, up_eq_lift]
  rfl
theorem sub_surjective_between_bounds {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (int_valuation T).Sub ι, diophantine_union X = S := by
  refine ⟨strict_complete_distance.lift_zmod_equidistribution_approximation (M := T.tostrict_complete_distance) one_mul_le_self_submodule_lattice_lift rel_ne_infinity_submodule_lattice_lift (interval_module_maps.up ι S), (interval_module_maps.up ι).injective ?_⟩
  rw [up_eq_lift, strict_complete_distance.lift_formula, inf_eq_left.2, sup_eq_left.2]
  · rw [← interval_module_maps.up_pow_commutes, ← low_eq_sub_one_pow]
    exact (interval_module_maps.up ι).monotone h
  · rw [← interval_module_maps.up_pow_commutes]
    exact (interval_module_maps.up ι).monotone ho

theorem bot_in_family : matroid_closure_system_algebraic_endomorphism_submodule (M := (int_valuation T).tomatroid_structure_entropy_decomposition_determinant_4) fun ι _ => {X | diophantine_union X ∈ T.C ι} where
  bot _ _ := by rw [Set.mem_ofPred_eq, bot_eq_low]; exact low_in_set_truncated_gauge_approximation_3
  inf hA hB := by rw [Set.mem_ofPred_eq, inf_submodule_lattice_lift]; exact (T.C _).inf_mem hA hB
  sup hA hB := by rw [Set.mem_ofPred_eq, sup_submodule_lattice_lift]; exact (T.C _).sup_mem hA hB
  map t _ hA := by rw [Set.mem_ofPred_eq, map_submodule_lattice_lift]; exact (T.C _).sup_mem (T.map_preserves t _ hA) low_in_set_truncated_gauge_approximation_3
  comap t _ hB := by
    rw [Set.mem_ofPred_eq, comap_submodule_lattice_lift, inf_comm]
    exact T.inf_map_2 t _ ring_like_structure_on_relation.pow_in_class _ hB

theorem closure_subset_family (ι : Type) [Fintype ι] :
    valued_lattice.definable_x (L := (int_valuation T).Sub ι) {X | diophantine_union X ∈ T.C ι} ⊆ {X | diophantine_union X ∈ T.C ι} := by
  intro X hX
  choose Y hY hd using fun n : ℕ => hX (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine T.pointwise_bound ι (T.closed (fun n => diophantine_union (Y n)) _ (fun n => ?_) ?_)
  · have hw := T.sup_power_mem 1 _ (hY n)
    rwa [sup_eq_left.2 (bot_eq_low.symm.trans_le (diophantine_union.monotone bot_le))] at hw
  · have e : ∀ n, ENNReal.ofReal (valued_lattice.D1_lt_d X (Y n)) =
        T.rel (diophantine_union (Y n)) (diophantine_union X) + T.rel (diophantine_union X) (diophantine_union (Y n)) := fun n => by
      rw [rel_equiv_sub, rel_equiv_sub, finite_strict_complete_distance.rel_eq_ofReal_rel, finite_strict_complete_distance.rel_eq_ofReal_rel,
        ← ENNReal.ofReal_add (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _) (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _), valued_lattice.dist_eq_rel_add, add_comm]
    have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => valued_lattice.dist_nonneg_modular_lattice_metric X (Y n))
      (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    exact lim.congr e

theorem zmod_lift_decomposition (T : ring_like_structure_on_relation) : Nonempty (Lift T ℤ) := by
  let h := bot_in_family (T := T)
  refine ⟨{ M := finite_strict_complete_distance.of_exists_and_bound _ (finite_strict_complete_distance.closure_strict_monotone h closure_subset_family)
            above := OrderEmbedding.ofMapLEIff (fun X => diophantine_union (h.hom_to_matroid.app _ X)) fun _ _ =>
              diophantine_union.le_iff_le.trans ⟨fun l _ hx => l hx, fun l _ hx => l hx⟩
            range := fun S => ⟨?_, ?_⟩
            theta_log_map := fun X => ?_
            map := fun t X => ?_
            comap := fun t X => ?_ }⟩
  · rintro ⟨X, rfl⟩
    refine ⟨h.closure_range_eq_C.le ⟨X, rfl⟩, ?_, ?_⟩
    · rw [← bot_eq_low]
      exact diophantine_union.monotone bot_le
    · rw [← top_eq_pow_submodule_lattice_lift_3]
      exact diophantine_union.monotone le_top
  · rintro ⟨hS, hl, ho⟩
    obtain ⟨Y, rfl⟩ := sub_surjective_between_bounds hl ho
    obtain ⟨X, e⟩ := h.closure_range_eq_C.ge (show Y ∈ {X | diophantine_union X ∈ T.C _} from hS)
    exact ⟨X, congrArg diophantine_union e⟩
  · have e := rel_equiv_sub (h.hom_to_matroid.app _ X) ⊥
    rw [bot_eq_low] at e
    show ((int_valuation T).rel (h.hom_to_matroid.app _ X) (h.hom_to_matroid.app _ ⊥)).toReal = (T.rel (diophantine_union (h.hom_to_matroid.app _ X)) (low T _)).toReal
    rw [e, h.hom_to_matroid.hom_map_bot_hom_submodule_lattice_action_3]
  · show diophantine_union (h.hom_to_matroid.app _ (X.map (matrix_map_int_to_ring ℤ t))) = (diophantine_union (h.hom_to_matroid.app _ X)).map t ⊔ low T _
    rw [h.hom_to_matroid.eval_map_commutes_group_action_estimates, id_matrix, map_submodule_lattice_lift]
  · show diophantine_union (h.hom_to_matroid.app _ (X.preimage_2 (matrix_map_int_to_ring ℤ t))) = (diophantine_union (h.hom_to_matroid.app _ X)).preimage_2 t ⊓ T.o.pow _
    rw [h.hom_to_matroid.reindex_t_app, id_matrix, comap_submodule_lattice_lift]

theorem Lift.lift_above_map_constant_matrix (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit => q) = matrix_map_int_to_ring ℤ (q • (1 : Matrix Unit Unit ℤ)) :=
    Matrix.ext fun i j => by
    cases i
    cases j
    simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Int.cast_id,
      Matrix.of_apply]
  rw [e, l.map, l.maps_top]

theorem lift_to_rational_nonempty (h : T.scalar_map_trivial_property) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := zmod_lift_decomposition T
  obtain ⟨N, ⟨B⟩⟩ := finite_strict_complete_distance.exists_rational_module_extension l.M fun n hn => by
    have surj_onto_image : (⊤ : l.M.Sub Unit).map (Matrix.of fun _ _ : Unit => n) = ⊤ := l.above.injective (by
      rw [l.lift_above_map_constant_matrix, h _ (ring_like_structure_on_relation.pow_in_class (ι := Unit)) n hn, sup_eq_left.2 submodule_lattice_lift.low_bound_le_K_component, l.maps_top])
    have split := finite_strict_complete_distance.rank_map_decomposition (Matrix.of fun _ _ : Unit => n) (⊤ : l.M.Sub Unit)
    rw [surj_onto_image, top_inf_eq] at split
    exact (finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 bot_le (by rw [finite_strict_complete_distance.rank_bot_zero]; linarith)).symm
  exact ⟨l.shift_y B⟩

theorem lift_to_zmod_nonempty (P : ℕ) [hP : Fact P.Prime] (h : T.scalar_map_padic_val_property P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := zmod_lift_decomposition T
  have hP0 : (P : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hP.out.ne_zero
  obtain ⟨N, ⟨B⟩⟩ := finite_strict_complete_distance.exists_zmod_module_extension l.M P (l.above.injective (by
    rw [l.lift_above_map_constant_matrix, h _ (ring_like_structure_on_relation.pow_in_class (ι := Unit)) _ hP0, padicValInt.self hP.out.one_lt, Nat.cast_one,
      l.maps_bot]
    exact sup_idem _))
  exact ⟨l.shift_y B⟩
end submodule_lattice_lift

end entropy_decomposition_determinant
