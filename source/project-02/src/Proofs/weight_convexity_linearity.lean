module

public import Proofs.shift_order_isomorphism
import Proofs.lub_degree_bounds
import Proofs.increment_density_monotone

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space scaled_increment_density
set_option warn.classDefReducibility false
universe u

namespace ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem distance_convex (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.cross_rel S) :=
  scaled_increment_density.distance_convex hS ho
private theorem approximation_data_structure_dual_basis_and_approximation.rel_of_linear_weight (h : T.approximation_data_structure_dual_basis_and_approximation S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.power_2 φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.rank_in_subset S) :=
  (rel_invariance_under_scaling_scaled_increment_density_2 h hφ).trans (rel_scaling_formula h hφ)
private theorem index_nonneg (S : T.Sub ι) : 0 ≤ T.rank_in_subset S := ENNReal.toReal_nonneg
private theorem linear_of_weight_is_linear (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {r : ℝ} (h : ∀ φ, 0 ≤ φ → T.cross_rel S φ = φ * r) :
    T.approximation_data_structure_dual_basis_and_approximation S := by
  have hr : valuation_subring_ring_hom_quadratic_adjoin_valuation T S = r := tendsto_nhds_unique (cumulative_ratio_tendsto_density hS ho)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun φ hφ => by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht => ?_⟩
  have le : T.power_2 t S ≤ S ⊓ T.power_2 t (T.o.pow ι) := le_inf (T.infl_bound_via t ht S hS) ((shift_le_iff t hS pow_in_class).2 ho)
  have e := T.rel_add le inf_le_left
  rw [T.rel_inf_eq_rel, rel_shift_self_linear hS ho ht, ← rel_scaled_eq ho ht, h t ht, hr] at e
  exact le_antisymm (T.strict ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (by rw [← e, add_zero]))) le
theorem linear_iff_weight_is_linear (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.approximation_data_structure_dual_basis_and_approximation S ↔ ∀ φ, 0 ≤ φ → T.cross_rel S φ = φ * T.rank_in_subset S :=
  ⟨fun h φ hφ => by rw [cross_rel, h.rel_of_linear_weight hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (index_nonneg S))],
    linear_of_weight_is_linear hS ho⟩
theorem top_submodule_is_full_rank : T.approximation_data_structure_dual_basis_and_approximation (T.o.pow ι) ∧ T.rank_in_subset (T.o.pow ι) = Fintype.card ι :=
  ⟨⟨pow_in_class, le_rfl, fun t ht => inf_eq_right.2 (T.infl_bound_via t ht _ pow_in_class)⟩, by
    rw [rank_in_subset, rel_scaled_full_space_eq_card zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]⟩
theorem bot_is_linear_with_zero : T.approximation_data_structure_dual_basis_and_approximation (⊥ : T.Sub ι) ∧ T.rank_in_subset (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun t _ => by rw [bot_inf_eq, shift_bot_x]⟩, by
    rw [rank_in_subset, T.rel_eq_zero_of_le_modular_lattice_metric bot_le, ENNReal.toReal_zero]⟩
theorem approximation_data_structure_dual_basis_and_approximation.combine_2 (h : T.approximation_data_structure_dual_basis_and_approximation S) (h' : T.approximation_data_structure_dual_basis_and_approximation S') : T.approximation_data_structure_dual_basis_and_approximation (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht => by
    rw [shift_inf t h.1 h'.1, ← h.2.2 t ht, ← h'.2.2 t ht, inf_inf_distrib_right]⟩
theorem approximation_data_structure_dual_basis_and_approximation.inf_map_2 (h : T.approximation_data_structure_dual_basis_and_approximation S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (hB : T.approximation_data_structure_dual_basis_and_approximation B) :
    T.approximation_data_structure_dual_basis_and_approximation (S ⊓ B.reindex_T g) := by
  refine ⟨T.inf_map_2 g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht => ?_⟩
  have le : T.power_2 t (T.o.pow ι) ≤ (T.power_2 t (T.o.pow κ)).reindex_T g := by
    rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap, ← shift_map_shift_lift_convexity t g pow_in_class]
    exact (shift_le_iff t (T.map_preserves g _ pow_in_class) pow_in_class).2 (map_le_o_pow g le_rfl)
  rw [shift_inf_comap_shift_lift_convexity t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_inf, ← inf_assoc, inf_right_comm S,
    inf_eq_left.2 (inf_le_left.trans (inf_le_right.trans le))]
theorem approximation_data_structure_dual_basis_and_approximation.Sub_sum (h : T.approximation_data_structure_dual_basis_and_approximation S) {B : T.Sub κ} (hB : T.approximation_data_structure_dual_basis_and_approximation B) :
    T.approximation_data_structure_dual_basis_and_approximation (S.Sub_sum B) ∧ T.rank_in_subset (S.Sub_sum B) = T.rank_in_subset S + T.rank_in_subset B := by
  have e : ∀ t, T.power_2 t (T.o.pow (ι ⊕ κ)) = (T.power_2 t (T.o.pow ι)).Sub_sum (T.power_2 t (T.o.pow κ)) := fun t => by
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.pow_add_sub, shift_transpose t pow_in_class pow_in_class]
  refine ⟨⟨T.sum_submodule_mem_2 S h.1 B hB.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [matroid_structure_entropy_decomposition_determinant_2.Sub.pow_add_sub]
    exact matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_prod_mono h.2.1 hB.2.1
  · rw [e, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_prod_inf_distrib, h.2.2 t ht, hB.2.2 t ht, shift_transpose t h.1 hB.1]
  · rw [rank_in_subset, e, T.rel_prod_add, ENNReal.toReal_add (relation_finite_under_power h.2.1 zero_le_one)
      (relation_finite_under_power hB.2.1 zero_le_one), rank_in_subset, rank_in_subset]
private theorem approximation_data_structure_dual_basis_and_approximation.rel_of_linear_subtraction (h : T.approximation_data_structure_dual_basis_and_approximation S) (h' : T.approximation_data_structure_dual_basis_and_approximation S') (le : S' ≤ S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.shift_join φ S') = ENNReal.ofReal (φ * (T.rank_in_subset S - T.rank_in_subset S')) := by
  have e := rel_scaled_additivity_over_intermediate le φ
  rw [h.rel_of_linear_weight hφ, h'.rel_of_linear_weight hφ] at e
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (index_nonneg S')), e,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
theorem approximation_data_structure_dual_basis_and_approximation.coatom_maximality (h : T.approximation_data_structure_dual_basis_and_approximation S) (h' : T.approximation_data_structure_dual_basis_and_approximation S') (le : S ≤ S') (e : T.rank_in_subset S' ≤ T.rank_in_subset S) : S = S' :=
  le_antisymm le <| le_of_forall_shift_le h'.1 h.1 fun φ => T.strict <| by
    rw [h'.rel_of_linear_subtraction h le φ.cast_nonneg]
    exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos φ.cast_nonneg (sub_nonpos.2 e))
theorem approximation_data_structure_dual_basis_and_approximation.rel_scaled_by_t (h : T.approximation_data_structure_dual_basis_and_approximation S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.power_2 t S) = ENNReal.ofReal (t * T.rank_in_subset S) := rel_scaling_formula h ht
theorem approximation_data_structure_dual_basis_and_approximation.rel_scaled_le_bound (h : T.approximation_data_structure_dual_basis_and_approximation S) (h' : T.approximation_data_structure_dual_basis_and_approximation S') {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.shift_join φ S') ≤ ENNReal.ofReal (φ * (T.rank_in_subset S - T.rank_in_subset (S ⊓ S'))) :=
  (T.rel_antimono_right S (sup_le_sup_right inf_le_right _)).trans_eq (h.rel_of_linear_subtraction (h.combine_2 h') inf_le_left hφ)

private theorem approximation_tendsto_zero_shift_lift_convexity (hS : S ∈ T.C ι) :
    T.is_infimum_in_C (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.power_2 (-t) S) (T.saturation_2 S) ∧
      ∀ φ, Tendsto (fun t : ℝ≥0 => T.rel (T.saturation_2 S) (T.shift_join φ (T.o.pow ι ⊓ T.power_2 (-t) S))) atTop (𝓝 0) :=
  monotone_bounded_family_converges_to_sup (fun _ => (T.C ι).inf_mem pow_in_class (T.power_in_span_2 _ S hS))
    (fun _ _ h => inf_le_inf_left _ (shift_antitone_in_t (neg_le_neg (NNReal.coe_le_coe.2 h)) hS)) pow_in_class fun _ => inf_le_left
private theorem rel_eq_under_projection (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (T.saturation_2 S) (T.power_2 φ (T.o.pow ι)) = T.rel S (T.power_2 φ S) := by
  have lim := ((approximation_tendsto_zero_shift_lift_convexity hS).2 φ).add ((increment_tendsto_rel_shift hS ho hφ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) lim
  rw [Function.comp_apply, increment_as_rel_formula hS]
  exact rel_scaled_additivity_over_intermediate ((approximation_tendsto_zero_shift_lift_convexity hS).1.2.1 _ ⟨t, rfl⟩) φ
private theorem measure_projection_eq (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.rank_in_subset (T.saturation_2 S) = valuation_subring_ring_hom_quadratic_adjoin_valuation T S := by
  rw [rank_in_subset, rel_eq_under_projection hS ho zero_le_one, valuation_subring_ring_hom_quadratic_adjoin_valuation]
theorem projection_properties_shift_lift_convexity (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.approximation_data_structure_dual_basis_and_approximation (T.saturation_2 S) ∧ S ≤ T.saturation_2 S ∧
    Tendsto (fun φ => T.cross_rel S φ / φ) atTop (𝓝 (T.rank_in_subset (T.saturation_2 S))) := by
  obtain ⟨mem, up, least⟩ := (approximation_tendsto_zero_shift_lift_convexity hS).1
  refine ⟨linear_of_weight_is_linear mem (least _ pow_in_class (Set.forall_mem_range.2 fun _ => inf_le_left)) (r := valuation_subring_ring_hom_quadratic_adjoin_valuation T S)
    fun φ hφ => ?_, le_trans ?_ (up _ ⟨0, rfl⟩), measure_projection_eq hS ho ▸ cumulative_ratio_tendsto_density hS ho⟩
  · rw [cross_rel, rel_eq_under_projection hS ho hφ, rel_shift_self_linear hS ho hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (density_nonneg_scaled_increment_density S))]
  · simpa only [NNReal.coe_zero, neg_zero, shift_zero_eq_id_shift_lift_convexity hS, le_inf_iff, le_refl, and_true] using ho
theorem projection_le_any (hS : S ∈ T.C ι) (h' : T.approximation_data_structure_dual_basis_and_approximation S') (le : S ≤ S') : T.saturation_2 S ≤ S' := by
  refine (approximation_tendsto_zero_shift_lift_convexity hS).1.2.2 S' h'.1 (Set.forall_mem_range.2 fun t => ?_)
  have ht := T.power_in_span_2 (-t) S hS
  rw [← shift_le_iff t ((T.C ι).inf_mem pow_in_class ht) h'.1, shift_inf t pow_in_class ht, ← power_additive_equiv _ _ hS, add_neg_cancel,
    shift_zero_eq_id_shift_lift_convexity hS, ← h'.2.2 t t.2, inf_comm]
  exact inf_le_inf_right _ le
theorem projection_inf (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.saturation_2 (S ⊓ S') = T.saturation_2 S ⊓ T.saturation_2 S' := by
  obtain ⟨p, le, -⟩ := projection_properties_shift_lift_convexity hS ho
  obtain ⟨p', le', -⟩ := projection_properties_shift_lift_convexity hS' ho'
  have hi := (T.C ι).inf_mem hS hS'
  refine (projection_properties_shift_lift_convexity hi (inf_le_left.trans ho)).1.coatom_maximality (p.combine_2 p') (projection_le_any hi (p.combine_2 p') (inf_le_inf le le')) ?_
  have e := modular_function_additivity p.1 p.2.1 p'.1 p'.2.1
  rw [← equals_modular_function p, ← equals_modular_function p', measure_projection_eq hS ho, measure_projection_eq hS' ho', ← modular_function_additivity hS ho hS' ho'] at e
  rw [measure_projection_eq hi (inf_le_left.trans ho), equals_modular_function (p.combine_2 p')]
  linarith [function_monotone_in_second_arg ((T.C ι).sup_mem hS hS') ((T.C ι).sup_mem p.1 p'.1) (sup_le p.2.1 p'.2.1) (sup_le_sup le le')]
theorem projection_map_commute (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.saturation_2 ((T.saturation_2 S).map g) = T.saturation_2 (S.map g) := by
  obtain ⟨p, le, -⟩ := projection_properties_shift_lift_convexity hS ho
  obtain ⟨q, le', -⟩ := projection_properties_shift_lift_convexity (T.map_preserves g _ p.1) (map_le_o_pow g p.2.1)
  have hg := T.map_preserves g S hS
  refine ((projection_properties_shift_lift_convexity hg (map_le_o_pow g ho)).1.coatom_maximality q (projection_le_any hg q ((matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono g le).trans le')) ?_).symm
  have e := modular_function_split_via_matrix g p.1 p.2.1
  rw [← equals_modular_function p, measure_projection_eq hS ho, modular_function_split_via_matrix g hS ho] at e
  rw [measure_projection_eq hg (map_le_o_pow g ho), measure_projection_eq (T.map_preserves g _ p.1) (map_le_o_pow g p.2.1)]
  linarith [function_monotone_in_second_arg (meet_with_kernel_in_cone g hS) (meet_with_kernel_in_cone g p.1) (inf_le_left.trans p.2.1) (inf_le_inf_right _ le)]
theorem measure_decomposition_via_map (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.rank_in_subset (T.saturation_2 S) = T.rank_in_subset (T.saturation_2 (S.map g)) + T.rank_in_subset (T.saturation_2 (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T g ⊥)) := by
  rw [measure_projection_eq hS ho, measure_projection_eq (T.map_preserves g S hS) (map_le_o_pow g ho), measure_projection_eq (meet_with_kernel_in_cone g hS) (inf_le_left.trans ho),
    modular_function_split_via_matrix g hS ho]
theorem measure_inclusion_exclusion (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.rank_in_subset (T.saturation_2 (S ⊔ S')) + T.rank_in_subset (T.saturation_2 (S ⊓ S')) = T.rank_in_subset (T.saturation_2 S) + T.rank_in_subset (T.saturation_2 S') := by
  rw [measure_projection_eq hS ho, measure_projection_eq hS' ho', measure_projection_eq ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    measure_projection_eq ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho), modular_function_additivity hS ho hS' ho']

theorem exists_lub_full_integral {A : ℝ → T.Sub ι} (hA : ∀ b, T.approximation_data_structure_dual_basis_and_approximation (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.rank_in_subset (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.is_infimum_in_C (Set.range fun b => T.power_2 (-b) (A b)) n ∧
      T.tonorm_structure_entropy_decomposition_determinant.atom_2 n = ∫ b, (T.rank_in_subset (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :=
  scaled_increment_density.exists_lub_full_integral hA anti int
set_option linter.unusedVariables false in
theorem is_lub_of_antitone_family {A : ℝ → T.Sub ι} (hA : ∀ b, T.approximation_data_structure_dual_basis_and_approximation (A b)) (anti : Antitone A)
    (top : ∃ b, A b = T.o.pow ι) {n : T.Sub ι} (h : T.is_infimum_in_C (Set.range fun b => T.power_2 (-b) (A b)) n)
    (hn : n ∈ T.L ι) : IsLUB (Set.range fun b => T.power_2 (-b) (A b)) n := by
  obtain ⟨b, hb⟩ := top
  obtain ⟨N, hN, lub⟩ := exists_lub_of_set (Set.forall_mem_range.2 fun b => T.power_in_span_2 (-b) _ (hA b).1)
    (φ := -b) ⟨b, by rw [← hb]⟩ hn h.2.1
  exact ⟨h.2.1, fun U hU => (h.2.2 N (T.pointwise_bound ι hN) lub.1).trans (lub.2 hU)⟩
end ring_like_structure_on_relation

end entropy_decomposition_determinant
