module

public import Proofs.empty_module_placeholder_4
public import Proofs.submodule_pow_relations

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.drop_distance_truncation
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {n : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit}

theorem self_pair_zero (X : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : T.top_index X X = 0 := sub_self _

theorem pair_negation_when_le (h : X ≤ Y) : T.top_index X Y = -(T.rel Y X).toReal := by
  rw [top_index, T.rel_eq_zero_of_le_modular_lattice_metric h, ENNReal.toReal_zero, zero_sub]

theorem pair_positive_when_ge (h : Y ≤ X) : T.top_index X Y = (T.rel X Y).toReal := by
  rw [top_index, T.rel_eq_zero_of_le_modular_lattice_metric h, ENNReal.toReal_zero, sub_zero]

theorem pair_monotone_in_first_arg (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.top_index X S ≤ T.top_index Y S :=
  sub_le_sub (ENNReal.toReal_mono hY (T.rel_mono_left_modular_lattice_metric_2 h S)) (ENNReal.toReal_mono hX (T.rel_antimono_right S h))

theorem rel_transitivity_finite {Z : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.rel_triangle_inequality_modular_lattice_metric_3 X Y Z)

theorem rank_relation_finite (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
  rel_transitivity_finite (rel_c_pow_finite hX) (T.fin Y hY).2

theorem origin_in_lattice_drop_distance_truncation : T.o ∈ T.L Unit := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id T.o ▸ T.T_o_in_C_unit Unit

theorem index_nonneg (S : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : 0 ≤ T.rank_in_subset S := ENNReal.toReal_nonneg

theorem volume_monotone (hS' : T.approximation_data_structure_dual_basis_and_approximation S') (h : S ≤ S') : T.rank_in_subset S ≤ T.rank_in_subset S' :=
  ENNReal.toReal_mono (rank_relation_finite hS'.1 (eval_of_le_member_in_le 1 (T.T_o_in_C_unit ι))) (T.rel_mono_left_modular_lattice_metric_2 h _)

theorem closure_of_valid_set_is_self (hS : T.approximation_data_structure_dual_basis_and_approximation S) : T.saturation_2 S = S :=
  le_antisymm (projection_le_any hS.1 hS le_rfl) (projection_properties_shift_lift_convexity hS.1 hS.2.1).2.1

theorem meet_negation_identity (hS : T.approximation_data_structure_dual_basis_and_approximation S) {r s : ℝ} (h : r ≤ s) : T.power_2 r S ⊓ T.power_2 s (T.o.pow ι) = T.power_2 s S := by
  have e : s = r + (s - r) := by ring
  rw [e, power_additive_equiv _ _ hS.1, power_additive_equiv _ _ pow_in_class, ← shift_inf r hS.1 (T.power_in_span_2 _ _ pow_in_class), hS.2.2 _ (sub_nonneg.2 h)]

theorem rel_between_translations (hS : T.approximation_data_structure_dual_basis_and_approximation S) (r s : ℝ) :
    T.rel (T.power_2 r S) (T.power_2 s S) = ENNReal.ofReal ((s - r) * T.rank_in_subset S) := by
  rcases le_total r s with h | h
  · have e : s = r + (s - r) := by ring
    rw [← hS.rel_scaled_by_t (sub_nonneg.2 h), ← rel_scaled_by_t r hS.1 (T.power_in_span_2 _ _ hS.1), ← power_additive_equiv _ _ hS.1, ← e]
  · rw [T.rel_eq_zero_of_le_modular_lattice_metric (shift_antitone_in_t h hS.1), ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (index_nonneg S))]

theorem rel_translate_left_of_set (hS : T.approximation_data_structure_dual_basis_and_approximation S) (r : ℝ) : T.rel (T.power_2 r S) S = ENNReal.ofReal (-r * T.rank_in_subset S) := by
  simpa only [shift_zero_eq_id_shift_lift_convexity hS.1, zero_sub] using rel_between_translations hS r 0

theorem rel_set_of_translate (hS : T.approximation_data_structure_dual_basis_and_approximation S) (r : ℝ) : T.rel S (T.power_2 r S) = ENNReal.ofReal (r * T.rank_in_subset S) := by
  simpa only [shift_zero_eq_id_shift_lift_convexity hS.1, sub_zero] using rel_between_translations hS 0 r

theorem translate_equals_scaled_volume (hS : T.approximation_data_structure_dual_basis_and_approximation S) (φ : ℝ) : T.top_index (T.power_2 (-φ) S) S = φ * T.rank_in_subset S := by
  rw [top_index, rel_translate_left_of_set, rel_set_of_translate, neg_neg, neg_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  · exact max_zero_sub_max_neg_zero_eq_self _
  all_goals exact hS

theorem step_norm_triangle_ineq {S'' : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hS' : T.approximation_data_structure_dual_basis_and_approximation S') (hS'' : T.approximation_data_structure_dual_basis_and_approximation S'') (h : S ⊔ S' ≤ S'') :
    T.rank_in_subset S + T.rank_in_subset S' ≤ T.rank_in_subset S'' + T.rank_in_subset (S ⊓ S') := by
  have e := measure_inclusion_exclusion hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [closure_of_valid_set_is_self hS, closure_of_valid_set_is_self hS', closure_of_valid_set_is_self (hS.combine_2 hS')] at e
  linarith [volume_monotone hS'' (projection_le_any ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

theorem volume_bound_via_matrix_map (t : Matrix κ ι ℤ) {B : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ} (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hK : T.approximation_data_structure_dual_basis_and_approximation (S ⊓ reindex_T t ⊥))
    (hB : T.approximation_data_structure_dual_basis_and_approximation B) (h : S.map t ≤ B) : T.rank_in_subset S ≤ T.rank_in_subset (S ⊓ reindex_T t ⊥) + T.rank_in_subset B := by
  have e := measure_decomposition_via_map t hS.1 hS.2.1
  rw [closure_of_valid_set_is_self hS, closure_of_valid_set_is_self hK] at e
  linarith [volume_monotone hB (projection_le_any (T.map_preserves t S hS.1) hB h)]

theorem rel_translate_pow_finite (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.power_2 φ S) (n.pow ι) ≠ ∞ :=
  rank_relation_finite (T.power_in_span_2 φ S hS.1) (pow_of_le_member_in_le hn)

theorem rel_translate_meet_translate_finite (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.power_2 φ S) (n.pow ι ⊓ T.power_2 φ S) ≠ ∞ := by
  rw [inf_comm, T.rel_inf_eq_rel]
  exact rel_translate_pow_finite hS hn φ

theorem rel_below_translate_finite (hS : T.approximation_data_structure_dual_basis_and_approximation S) {φ : ℝ} (h : X ≤ T.power_2 φ S) : T.rel X S ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.rel_mono_left_modular_lattice_metric_2 h S).trans (rel_translate_left_of_set hS φ).le)

theorem rel_set_meet_translate_finite (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel S (n.pow ι ⊓ T.power_2 φ S) ≠ ∞ :=
  rel_transitivity_finite ((rel_set_of_translate hS φ).trans_ne ENNReal.ofReal_ne_top) (rel_translate_meet_translate_finite hS hn φ)

theorem energy_truncation_identity (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.top_index (n.pow ι ⊓ T.power_2 (-φ) S) S =
    φ * T.rank_in_subset S - (T.rel (T.power_2 (-φ) S) (n.pow ι)).toReal := by
  rw [additive_chain (S' := T.power_2 (-φ) S) ((T.rel_eq_zero_of_le_modular_lattice_metric inf_le_right).trans_ne ENNReal.zero_ne_top)
    (rel_translate_meet_translate_finite hS hn _) (rel_below_translate_finite hS le_rfl)
    ((rel_set_of_translate hS _).trans_ne ENNReal.ofReal_ne_top), translate_equals_scaled_volume hS, pair_negation_when_le inf_le_right, inf_comm, T.rel_inf_eq_rel]
  ring

theorem energy_truncation_upper_bound (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.top_index (n.pow ι ⊓ T.power_2 (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono (T.fin _ (pow_of_le_member_in_le hn)).1 ?_)
  have e := meet_negation_identity hS (neg_nonpos.2 h)
  rw [shift_zero_eq_id_shift_lift_convexity pow_in_class, shift_zero_eq_id_shift_lift_convexity hS.1] at e
  calc T.rel (n.pow ι ⊓ T.power_2 (-φ) S) S ≤ T.rel (n.pow ι ⊓ T.power_2 (-φ) S) (n.pow ι ⊓ T.power_2 (-φ) S ⊓ T.o.pow ι) :=
        T.rel_antimono_right _ ((inf_le_inf_right _ inf_le_right).trans e.le)
    _ ≤ T.rel (n.pow ι) (T.o.pow ι) := (T.rel_inf_eq_rel _ _).trans_le (T.rel_mono_left_modular_lattice_metric_2 inf_le_left _)

theorem step_indicator_diff_as_Ioc_indicators (hS : T.approximation_data_structure_dual_basis_and_approximation S) {φ ψ : ℝ} (h : n ≤ T.power_2 (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.power_2 (-ψ) S = n.pow ι ⊓ T.power_2 (-φ) S := by
  have hn : n.pow ι ≤ T.power_2 (-φ) (T.o.pow ι) := by
    rw [eval_commutes_with_pow _ (T.pointwise_bound _ origin_in_lattice_drop_distance_truncation)]
    exact q_pow_monotone h
  rw [← meet_negation_identity hS (neg_le_neg hψ), ← inf_assoc, inf_right_comm, inf_eq_left.2 hn]

theorem truncation_comparison_implies_nonneg {φ : ℝ} (h : T.power_2 φ T.o ≤ T.power_2 (-φ) T.o) : 0 ≤ φ := by
  have := (T.tonorm_structure_entropy_decomposition_determinant.rank_strictMono_x Unit).monotone
    (show (⟨_, eval_of_le_member_in_le φ origin_in_lattice_drop_distance_truncation⟩ : T.L Unit) ≤ ⟨_, eval_of_le_member_in_le (-φ) origin_in_lattice_drop_distance_truncation⟩ from h)
  simp only [eval_shifts_degree_by_card _ origin_in_lattice_drop_distance_truncation, Fintype.card_unit, Nat.cast_one] at this
  linarith

theorem relative_value_monotone_in_set (hS : T.approximation_data_structure_dual_basis_and_approximation S) (hS' : T.approximation_data_structure_dual_basis_and_approximation S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.power_2 φ T.o ≤ n) : T.rel (T.power_2 (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.rank_in_subset S' - T.rank_in_subset S)) + T.rel (T.power_2 (-φ) S) (n.pow ι) := by
  have ho : T.power_2 φ (T.o.pow ι) ≤ n.pow ι := by
    rw [eval_commutes_with_pow _ (T.pointwise_bound _ origin_in_lattice_drop_distance_truncation)]
    exact q_pow_monotone hn
  refine (T.rel_triangle_inequality_modular_lattice_metric_3 _ (T.power_2 (-φ) S ⊔ n.pow ι) _).trans (add_le_add ?_ (T.rel_sup_right _ _).le)
  have hw := hS'.rel_scaled_le_bound hS (by positivity : 0 ≤ 2 * φ)
  rw [inf_eq_right.2 h, shift_join, ← rel_scaled_by_t (-φ) hS'.1 ((T.C ι).sup_mem hS.1 (T.power_in_span_2 _ _ pow_in_class)),
    shift_sup_x _ hS.1 (T.power_in_span_2 _ _ pow_in_class), ← power_additive_equiv _ _ pow_in_class, show -φ + 2 * φ = φ by ring] at hw
  exact (T.rel_antimono_right _ (sup_le_sup_left ho _)).trans hw

end entropy_decomposition_determinant.drop_distance_truncation
