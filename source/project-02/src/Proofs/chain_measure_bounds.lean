module

public import Proofs.matrix_eval_decomposition
public import Proofs.counting_function_gaussian
import Proofs.increment_density_monotone
import Proofs.matrix_span_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.lattice_integral_bounds
open ring_like_structure_on_relation matroid_structure_entropy_decomposition_determinant_2.Sub

variable {T : ring_like_structure_on_relation} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem T_o_in_C_unit : T.o ∈ T.C Unit := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id T.o ▸ pow_in_class

omit [Fintype ρ] in
theorem integer_matrix_condition_implies [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : has_standard_column_property v) : surjective_pair_condition v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]

theorem transform_commutes_with (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.power_2 t (U.mod_index v) = (T.power_2 t U).mod_index v := shift_map_shift_lift_convexity t _ hU

theorem monotone_on_chain (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') : T.saturation_2 S ≤ T.saturation_2 S' :=
  projection_le_any hS (projection_properties_shift_lift_convexity hS' ho).1 (le.trans (projection_properties_shift_lift_convexity hS' ho).2.1)

theorem idempotent_on_valid (h : T.approximation_data_structure_dual_basis_and_approximation S) : T.saturation_2 S = S := le_antisymm (projection_le_any h.1 h le_rfl) (projection_properties_shift_lift_convexity h.1 h.2.1).2.1

theorem scaled_measure_bound (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ : ℝ} (hφ : 0 < φ) :
    T.cross_rel S φ / φ ≤ T.rank_in_subset (T.saturation_2 S) := by
  obtain ⟨pure, le, -⟩ := projection_properties_shift_lift_convexity hS ho
  rw [div_le_iff₀' hφ, ← (linear_iff_weight_is_linear pure.1 pure.2.1).1 pure φ hφ.le]
  exact scaled_increment_density.monotone_in_subset pure.2.1 le hφ.le

theorem measure_le_cardinality (ho : S ≤ T.o.pow ρ) : T.rank_in_subset S ≤ Fintype.card ρ :=
  (scaled_increment_density.monotone_in_subset le_rfl ho zero_le_one).trans_eq top_submodule_is_full_rank.2

variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.approximation_data_structure_dual_basis_and_approximation (U i))
include hU

theorem bounded_by_pow_lattice_integral_bounds : span_closed v U ≤ T.o.pow ρ := symmetric_excess_distance.matrix_span_le_pow v fun i => (hU i).2.1.trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id _).le

theorem measure_sum_inequality : T.rank_in_subset (T.saturation_2 (span_closed v U)) ≤ ∑ i, T.rank_in_subset (U i) := by
  have h := symmetric_excess_distance.length_matrix_span_integer_bound v hU (fun _ => bot_is_linear_with_zero.1) fun _ => bot_le
  have e : span_closed v (fun _ => (⊥ : T.Sub Unit)) = ⊥ :=
    le_bot_iff.1 ((symmetric_excess_distance.matrix_span_le_pow v fun _ => le_rfl).trans matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_bot.le)
  simpa only [e, idempotent_on_valid bot_is_linear_with_zero.1, bot_is_linear_with_zero.2, sub_zero] using h

theorem sum_bound_via_scaled_measure [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.rank_in_subset (U (c j)) ≤ T.cross_rel (span_closed v U) φ / φ := by
  have nonneg : ∀ i, 0 ≤ φ * (1 - T.rank_in_subset (U i)) := fun i =>
    mul_nonneg hφ.le (sub_nonneg.2 (by simpa using measure_le_cardinality (hU i).2.1))
  have shift_join : T.rel (T.o.pow ρ) (T.shift_join φ (span_closed v U)) ≤ ENNReal.ofReal (∑ j, φ * (1 - T.rank_in_subset (U (c j)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => nonneg _, ← one_matrix_pow]
    refine (symmetric_excess_distance.rel_matrix_span_bound T.todistance_structure_entropy_decomposition_determinant 1 _ (V := fun j => T.shift_join φ (U (c j))) fun j => ?_).trans
      (Finset.sum_le_sum fun j _ => ?_)
    · simp only [ring_like_structure_on_relation.shift_join, eval_commutes_with_pow φ T_o_in_C_unit, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id]
      refine (matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2 _ _ _).trans_le (sup_le_sup ?_ (symmetric_excess_distance.valuation_le_pow_mixed_sub_approximation_convergence _ _))
      simpa only [hc, Matrix.one_apply, mod_index] using symmetric_excess_distance.column_span_le_sup v U (c j)
    · have h := top_submodule_is_full_rank.1.rel_scaled_le_bound (hU (c j)) hφ.le
      rwa [inf_eq_right.2 (hU _).2.1, top_submodule_is_full_rank.2, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id, Fintype.card_unit, Nat.cast_one] at h
  have split := scaled_increment_density.rel_scaled_additivity_over_intermediate (bounded_by_pow_lattice_integral_bounds (v := v) hU) φ
  rw [scaled_increment_density.rel_scaled_full_space_eq_card hφ.le, ← scaled_increment_density.rel_scaled_eq (bounded_by_pow_lattice_integral_bounds hU) hφ.le] at split
  have real := split.le.trans (add_le_add shift_join le_rfl)
  rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => nonneg _) (scaled_increment_density.distance_nonneg_orthogonal_pair_lattice_steps _ _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun j _ => nonneg _) (scaled_increment_density.distance_nonneg_orthogonal_pair_lattice_steps _ _)),
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one] at real
  rw [le_div_iff₀' hφ]
  linarith

omit hU in
theorem pointwise_bound_implies_global {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U : T.Sub Unit}
    (h : T.is_infimum_in_C (Set.range fun b => T.power_2 (-b) (A b)) U) (w : ρ → ℤ) (hS : S ∈ T.C ρ)
    (le : ∀ b, T.power_2 (-b) ((A b).mod_index w) ≤ S) : U.mod_index w ≤ S := by
  refine sub_map_le_iff_le_comap.2 ((h.2.2 _ (T.inf_map_2 _ U h.1 S hS) (Set.forall_mem_range.2 fun b => ?_)).trans inf_le_right)
  exact le_inf (h.2.1 _ ⟨b, rfl⟩) (sub_map_le_iff_le_comap.1 ((transform_commutes_with (-b) w (hA b)).ge.trans (le b)))

end entropy_decomposition_determinant.lattice_integral_bounds
