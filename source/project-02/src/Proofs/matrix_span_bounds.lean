module

public import Proofs.empty_module_placeholder_4
public import Proofs.counting_function_gaussian
public import Proofs.submodule_pow_relations

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.symmetric_excess_distance
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
universe u

section PP
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem column_span_le_sup (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) : (U i).mod_index (fun j => v j i) ≤ span_closed v U :=
  Finset.le_sup (f := fun i => (U i).mod_index fun j => v j i) (Finset.mem_univ i)

theorem matrix_span_monotone (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : span_closed v U ≤ span_closed v V :=
  Finset.sup_mono_fun fun i _ => valuation_mono_sub _ (h i)

theorem valuation_le_pow_mixed_sub_approximation_convergence (v : ρ → R) (U : M.Sub Unit) : U.mod_index v ≤ U.pow ρ :=
  (Sub.sub_map_mono _ (sub_pow_unit_eq_id U).ge).trans (sub_pow_map_le _ U)

theorem matrix_span_le_pow (v : Matrix ρ κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    span_closed v U ≤ V.pow ρ := Finset.sup_le fun i _ => (valuation_mono_sub _ (h i)).trans (valuation_le_pow_mixed_sub_approximation_convergence _ V)

theorem matrix_span_fromCols_decompose [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : span_closed (Matrix.fromCols v 1) U = span_closed v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (Finset.sup_le fun i _ => ?_) fun x hx => ?_)
  · rintro (i | j) -
    · exact (column_span_le_sup v (fun i => U (.inl i)) i).trans le_sup_left
    · exact h j ▸ (valuation_le_pow_mixed_sub_approximation_convergence _ _).trans le_sup_right
  · exact column_span_le_sup (Matrix.fromCols v 1) U (.inl i)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun j _ => column_span_le_sup (Matrix.fromCols v 1) U (.inr j)
      (mem_vector_image_iff.2 ⟨x j, h j ▸ mem_sub_pow.1 hx j, funext fun j' => ?_⟩)
    simp [Matrix.one_apply, Pi.single_apply]
end PP

theorem rel_matrix_span_bound {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) {V : κ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} {B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ρ}
    (h : ∀ i, (V i).mod_index (fun j => v j i) ≤ B) : M.rel (span_closed v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  unfold span_closed
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le_modular_lattice_metric bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (le_self_add.trans (M.rel_modular_inequality_submodule_relation_properties_2 _ _ B)).trans
      (add_le_add ((M.rel_antimono_right _ (h i)).trans (M.rel_le_of_monotone_val_preserving _ _ _)) ih)

theorem length_matrix_span_difference_bound {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    finite_strict_complete_distance.neg_log (M := M) (span_closed v U) - finite_strict_complete_distance.neg_log (M := M) (span_closed v V) ≤ ∑ i, (finite_strict_complete_distance.neg_log (U i) - finite_strict_complete_distance.neg_log (V i)) := by
  simp only [← finite_strict_complete_distance.rel_toReal_eq_rank_sub (h _), ← finite_strict_complete_distance.rel_toReal_eq_rank_sub (matrix_span_monotone v h)]
  rw [← ENNReal.toReal_sum fun i _ => finite_strict_complete_distance.rank_relation_finite _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => finite_strict_complete_distance.rank_relation_finite _ _)
    (rel_matrix_span_bound M.todistance_structure_entropy_decomposition_determinant v U (column_span_le_sup v V))

section Closed
variable {T : ring_like_structure_on_relation} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem rel_finite_under_pow_symmetric_excess_distance_2 (ho : S ≤ T.o.pow ρ) (φ : ℝ) : T.rel S (T.power_2 φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (ring_like_structure_on_relation.eval_of_le_member_in_le φ (T.T_o_in_C_unit ρ))).2 (T.rel_mono_left_modular_lattice_metric_2 ho _)

theorem monotone_in_subset (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') (φ : ℝ) : T.cross_rel S φ ≤ T.cross_rel S' φ :=
  ENNReal.toReal_mono (rel_finite_under_pow_symmetric_excess_distance_2 ho φ) (T.rel_mono_left_modular_lattice_metric_2 le _)

theorem monotone_symmetric_excess_distance (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.rank_in_subset (T.saturation_2 S) ≤ T.rank_in_subset (T.saturation_2 S') := by
  refine le_of_tendsto_of_tendsto (ring_like_structure_on_relation.projection_properties_shift_lift_convexity hS (le.trans ho)).2.2 (ring_like_structure_on_relation.projection_properties_shift_lift_convexity hS' ho).2.2 ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ using div_le_div_of_nonneg_right (monotone_in_subset ho le φ) hφ

theorem pow_eq_card : T.rank_in_subset (T.saturation_2 (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (ring_like_structure_on_relation.projection_le_any ring_like_structure_on_relation.pow_in_class ring_like_structure_on_relation.top_submodule_is_full_rank.1 le_rfl) (ring_like_structure_on_relation.projection_properties_shift_lift_convexity ring_like_structure_on_relation.pow_in_class le_rfl).2.1,
    ring_like_structure_on_relation.top_submodule_is_full_rank.2]

theorem div_monotone_on_positive (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.cross_rel S φ / φ) (Set.Ioi 0) := fun φ hφ φ' hφ' h => by
  have zero : T.cross_rel S 0 = 0 := by
    rw [ring_like_structure_on_relation.cross_rel, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity ring_like_structure_on_relation.pow_in_class, T.rel_eq_zero_of_le_modular_lattice_metric ho, ENNReal.toReal_zero]
  simpa only [zero, sub_zero] using (ring_like_structure_on_relation.distance_convex hS ho).secant_mono Set.self_mem_Ici (le_of_lt hφ)
    (le_of_lt hφ') (ne_of_gt hφ) (ne_of_gt hφ') h

theorem length_matrix_span_integer_bound (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.approximation_data_structure_dual_basis_and_approximation (U i)) (hV : ∀ i, T.approximation_data_structure_dual_basis_and_approximation (V i))
    (h : ∀ i, V i ≤ U i) :
    T.rank_in_subset (T.saturation_2 (span_closed v U)) - T.rank_in_subset (T.saturation_2 (span_closed v V)) ≤ ∑ i, (T.rank_in_subset (U i) - T.rank_in_subset (V i)) := by
  have o : ∀ {U : κ → T.Sub Unit}, (∀ i, T.approximation_data_structure_dual_basis_and_approximation (U i)) → span_closed v U ≤ T.o.pow ρ :=
    fun hU => matrix_span_le_pow v fun i => (hU i).2.1.trans (sub_pow_unit_eq_id _).le
  have lim : ∀ {U : κ → T.Sub Unit}, (∀ i, T.approximation_data_structure_dual_basis_and_approximation (U i)) →
      Tendsto (fun φ => T.cross_rel (span_closed v U) φ / φ) atTop (𝓝 (T.rank_in_subset (T.saturation_2 (span_closed v U)))) :=
    fun hU => (ring_like_structure_on_relation.projection_properties_shift_lift_convexity (ring_like_structure_on_relation.matrix_sub_cone_member_in_cone v fun i => (hU i).1) (o hU)).2.2
  refine le_of_tendsto ((lim hU).sub (lim hV)) ?_
  filter_upwards [eventually_gt_atTop 0] with φ hφ
  have nonneg : ∀ i, 0 ≤ φ * (T.rank_in_subset (U i) - T.rank_in_subset (V i)) := fun i => mul_nonneg hφ.le (sub_nonneg.2
    (ENNReal.toReal_mono (rel_finite_under_pow_symmetric_excess_distance_2 (hU i).2.1 1) (T.rel_mono_left_modular_lattice_metric_2 (h i) _)))
  have shift_join : T.rel (span_closed v U) (T.shift_join φ (span_closed v V)) ≤ ENNReal.ofReal (∑ i, φ * (T.rank_in_subset (U i) - T.rank_in_subset (V i))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => nonneg i]
    refine (rel_matrix_span_bound T.todistance_structure_entropy_decomposition_determinant v U (V := fun i => T.shift_join φ (V i)) fun i => ?_).trans
      (Finset.sum_le_sum fun i _ => ?_)
    · have hC : T.o ∈ T.C Unit := sub_pow_unit_eq_id T.o ▸ ring_like_structure_on_relation.pow_in_class
      simp only [ring_like_structure_on_relation.shift_join, ring_like_structure_on_relation.eval_commutes_with_pow φ hC, sub_pow_unit_eq_id]
      exact (matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2 _ _ _).trans_le (sup_le_sup (column_span_le_sup v V i) (valuation_le_pow_mixed_sub_approximation_convergence _ _))
    · simpa only [inf_eq_right.2 (h i)] using (hU i).rel_scaled_le_bound (hV i) hφ.le
  have triangular_map := T.rel_triangle_inequality_modular_lattice_metric_3 (span_closed v U) (T.shift_join φ (span_closed v V)) (T.power_2 φ (T.o.pow ρ))
  rw [ring_like_structure_on_relation.shift_join, T.rel_sup_right] at triangular_map
  have real := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, rel_finite_under_pow_symmetric_excess_distance_2 (o hV) φ⟩)
    (triangular_map.trans (add_le_add shift_join le_rfl))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (rel_finite_under_pow_symmetric_excess_distance_2 (o hV) φ),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => nonneg i), ← Finset.mul_sum] at real
  rw [← sub_div, div_le_iff₀' hφ, sub_le_iff_le_add]
  exact real
end Closed

end entropy_decomposition_determinant.symmetric_excess_distance
