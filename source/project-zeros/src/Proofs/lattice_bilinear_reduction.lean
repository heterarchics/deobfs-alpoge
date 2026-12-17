module

public import Proofs.height_function_structure
import Proofs.reduction_preserves_lattice
import Proofs.reduction_map_monotonicity
import Proofs.sign_function_integral
import Proofs.projection_orth_decomp
import Proofs.step_function_convolution_2
import Proofs.joint_measure_shifts
import Proofs.metric_space_integral_dist
import Proofs.step_function_operations
import Proofs.continuous_lub_selection

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.dense_embedding_data
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field

theorem sub_unit_intersection_identity {T : entropy_decomposition_determinant.ring_like_structure_on_relation} {X Y : T.Sub Unit} (hX : T.is_admissible_sub X) (hY : T.is_admissible_sub Y) :
    T.limit_under_at_top_def X (T.o ⊔ T.power_2 (-1) Y) = T.rank_in_subset (T.shift_join 1 X ⊓ T.shift_join 1 Y) := by
  have h_valuation_eq : T.o ∈ T.C Unit := by
    simpa only [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using entropy_decomposition_determinant.ring_like_structure_on_relation.pow_in_class (T := T) (ι := Unit)
  have hXC : X ∈ T.C Unit := hX.1
  have h_second_3 : Y ∈ T.C Unit := hY.1
  have h_subset_orbit : X ≤ T.o := by simpa only [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using hX.2.1
  have y_in_orbit : Y ≤ T.o := by simpa only [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using hY.2.1
  have hpX : T.power_2 (-1) X ∈ T.C Unit := T.power_in_span_2 _ _ hXC
  have p_minus_y_bound : T.power_2 (-1) Y ∈ T.C Unit := T.power_in_span_2 _ _ h_second_3
  have hn : T.o ⊔ T.power_2 (-1) Y ∈ T.L Unit := by
    have h := T.sup_power_mem 0 _ p_minus_y_bound
    rwa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id, entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_valuation_eq, sup_comm] at h
  have cost_bound_scaled : T.o ⊔ T.power_2 (-1) Y ∈ T.C Unit := T.pointwise_bound Unit hn
  have bound_monotone_exponent : ∀ {V : T.Sub Unit}, V ∈ T.C Unit → V ≤ T.power_2 (-1) V := fun hV => by
    have h := entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (s := -1) (t := 0) (by norm_num) hV
    rwa [entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hV] at h
  have hle : T.o ⊔ T.power_2 (-1) Y ≤ T.power_2 (-1) T.o :=
    sup_le (bound_monotone_exponent h_valuation_eq) ((entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff _ h_second_3 h_valuation_eq).2 y_in_orbit)
  rw [entropy_decomposition_determinant.ring_like_structure_on_relation.limit_equals_meet_under_bound hX hn hle, entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id, entropy_decomposition_determinant.ring_like_structure_on_relation.top_index]
  have h_analytic_2 : X ≤ (T.o ⊔ T.power_2 (-1) Y) ⊓ T.power_2 (-1) X := le_inf (h_subset_orbit.trans le_sup_left) (bound_monotone_exponent hXC)
  have h0 : T.rel X ((T.o ⊔ T.power_2 (-1) Y) ⊓ T.power_2 (-1) X) = 0 := by
    rw [distance_structure_entropy_decomposition_determinant.rel_meet_congr _ (B' := X) (by rw [inf_eq_left.2 h_analytic_2, inf_idem]), distance_structure_entropy_decomposition_determinant.rel_self_zero_ultrafilter_limit_completeness]
  have e : ∀ {V : T.Sub Unit}, V ∈ T.C Unit → T.power_2 1 (T.power_2 (-1) V) = V := fun hV => by
    rw [← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ hV, show (1 : ℝ) + -1 = 0 by norm_num, entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hV]
  have hA' : T.power_2 1 ((T.o ⊔ T.power_2 (-1) Y) ⊓ T.power_2 (-1) X) = (T.power_2 1 T.o ⊔ Y) ⊓ X := by
    rw [entropy_decomposition_determinant.ring_like_structure_on_relation.inf_shift_lift_convexity _ cost_bound_scaled hpX, entropy_decomposition_determinant.ring_like_structure_on_relation.sup_shift_lift_convexity _ h_valuation_eq p_minus_y_bound, e h_second_3, e hXC]
  have hpure : X ⊓ T.power_2 1 T.o = T.power_2 1 X := by
    simpa only [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using hX.2.2 1 zero_le_one
  have hrel : T.rel ((T.o ⊔ T.power_2 (-1) Y) ⊓ T.power_2 (-1) X) X =
      T.rel ((T.power_2 1 T.o ⊔ Y) ⊓ X) (T.power_2 1 T.o) := by
    rw [← entropy_decomposition_determinant.ring_like_structure_on_relation.rel_scaled_by_t 1 ((T.C Unit).inf_mem cost_bound_scaled hpX) hXC, hA', ← hpure]
    exact distance_structure_entropy_decomposition_determinant.rel_meet_congr _ (by rw [← inf_assoc, inf_eq_left.2 (inf_le_right : (T.power_2 1 T.o ⊔ Y) ⊓ X ≤ X)])
  have h_ball_bound_2 : T.shift_join 1 X ⊓ T.shift_join 1 Y = (T.power_2 1 T.o ⊔ Y) ⊓ X ⊔ T.power_2 1 T.o := by
    simp only [entropy_decomposition_determinant.ring_like_structure_on_relation.shift_join, entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id]
    rw [inf_sup_assoc_of_le X (le_sup_left : T.power_2 1 T.o ≤ T.power_2 1 T.o ⊔ Y)]
    ac_rfl
  rw [h0, ENNReal.toReal_zero, sub_zero, hrel, ← distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties, ← h_ball_bound_2]
  simp only [entropy_decomposition_determinant.ring_like_structure_on_relation.rank_in_subset, entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id]

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}

theorem rel_finite_and_toReal (Z : reduction_data_field_valuation_galois B ι R) (S U : M.Sub Unit) :
    B.T.limit_under_at_top_def (B.stab_preserved_under S) (B.T.o ⊔ B.T.power_2 (-1) (B.stab_preserved_under U)) = finite_strict_complete_distance.is_pow_of_succ (M := R) (Z.red S ⊓ Z.red U) := by
  rw [← field_bridge_data.red_preserves_meet Z S U]
  exact sub_unit_intersection_identity (B.approx_dual_basis S).1 (B.approx_dual_basis U).1

theorem sub_unit_point_projection (U : M.Sub Unit) :
    (B.pair_equiv_fin_mul.step_function_map (step_function_structure_entropy_decomposition_determinant.of_submodule U)).pt.1 = B.T.o ⊔ B.T.power_2 (-1) (B.stab_preserved_under U) := by
  have h_valuation_eq : B.T.o ∈ B.T.C Unit := by
    simpa only [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using entropy_decomposition_determinant.ring_like_structure_on_relation.pow_in_class (T := B.T) (ι := Unit)
  have complement_exists_2 : B.stab_preserved_under U ∈ B.T.C Unit := (B.approx_dual_basis U).1.1
  have h_top_is_identity : B.stab_preserved_under (⊤ : M.Sub Unit) = B.T.o := B.pair_equiv_fin_mul.top_equals_T_o
  have avg_bot_eq_bot : B.stab_preserved_under (⊥ : M.Sub Unit) = ⊥ := B.pair_equiv_fin_mul.bot_eq_bot
  have hfin : (Set.range (step_function_structure_entropy_decomposition_determinant.of_submodule U).step).Finite := by
    refine (Set.toFinite ({⊤, U, ⊥} : Set (M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rw [step_function_structure_entropy_decomposition_determinant.indicator_step_value]
    split_ifs <;> simp
  refine (B.pair_equiv_fin_mul.range_finite_x (step_function_structure_entropy_decomposition_determinant.of_submodule U) hfin).unique ⟨?_, fun b hb => sup_le ?_ ?_⟩
  · rintro _ ⟨β, rfl⟩
    show B.T.power_2 (-β) (B.stab_preserved_under ((step_function_structure_entropy_decomposition_determinant.of_submodule U).step β)) ≤ B.T.o ⊔ B.T.power_2 (-1) (B.stab_preserved_under U)
    rw [step_function_structure_entropy_decomposition_determinant.indicator_step_value]
    split_ifs with h1 h2
    · rw [h_top_is_identity]
      exact (B.T.infl_bound_via (-β) (by linarith) B.T.o h_valuation_eq).trans le_sup_left
    · exact (entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by linarith : (-1 : ℝ) ≤ -β) complement_exists_2).trans le_sup_right
    · rw [avg_bot_eq_bot, entropy_decomposition_determinant.ring_like_structure_on_relation.shift_preserves_bot]
      exact bot_le
  · have h0 : B.T.power_2 (-0) (B.stab_preserved_under ((step_function_structure_entropy_decomposition_determinant.of_submodule U).step 0)) ≤ b := hb ⟨0, rfl⟩
    rwa [neg_zero, step_function_structure_entropy_decomposition_determinant.step_eq_top_when_a_nonpos U le_rfl, h_top_is_identity, entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_valuation_eq] at h0
  · have h1 : B.T.power_2 (-1) (B.stab_preserved_under ((step_function_structure_entropy_decomposition_determinant.of_submodule U).step 1)) ≤ b := hb ⟨1, rfl⟩
    rwa [step_function_structure_entropy_decomposition_determinant.step_one_recovers_element] at h1

theorem bilinear_form_reduction_finite_range (Z : reduction_data_field_valuation_galois B ι R) {y : M.F} (hy : (Set.range y.step).Finite) (U : M.Sub Unit) :
    B.pair_equiv_fin_mul.b y (B.pair_equiv_fin_mul.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule U)) = inner_product_form (Z.field_map y).is_rat_of (step_function_structure_entropy_decomposition_determinant.of_submodule (Z.red U)).is_rat_of := by
  have hn := sub_unit_point_projection (B := B) U
  have quadratic_form_real_part_nonnegativity : B.T.o ⊔ B.T.power_2 (-1) (B.stab_preserved_under U) ∈ B.T.L Unit := hn ▸ (B.pair_equiv_fin_mul.step_function_map (step_function_structure_entropy_decomposition_determinant.of_submodule U)).pt.2
  have existence_special_eigenvector : (B.pair_equiv_fin_mul.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule U)).pt.1 =
      B.T.power_2 (-(-finite_strict_complete_distance.is_pow_of_succ U)) (B.T.o ⊔ B.T.power_2 (-1) (B.stab_preserved_under U)) := by
    rw [neg_neg, ← hn, ← finite_strict_complete_distance.val_unfold, ← step_function_structure_entropy_decomposition_determinant.step_mean_eq_val]
    exact B.pair_equiv_fin_mul.g_first_coord_via_T _
  have h0 : B.pair_equiv_fin_mul.lub_value (B.pair_equiv_fin_mul.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule U)) = 0 := (B.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (step_function_structure_entropy_decomposition_determinant.of_submodule U) 0).2.1
  have key : ∀ β : ℝ, B.T.limit_under_at_top_def (B.stab_preserved_under (y.step β))
      (B.T.power_2 (-(-finite_strict_complete_distance.is_pow_of_succ U)) (B.T.o ⊔ B.T.power_2 (-1) (B.stab_preserved_under U))) =
      (entropy_decomposition_determinant.val (Z.red U ⊓ (Z.field_map y).step β) - if β ≤ 0 then entropy_decomposition_determinant.val (Z.red U) else 0) -
        finite_strict_complete_distance.is_pow_of_succ U * (entropy_decomposition_determinant.val (y.step β) - if β ≤ 0 then entropy_decomposition_determinant.top_val (M.Sub Unit) else 0) := by
    intro β
    rw [entropy_decomposition_determinant.ring_like_structure_on_relation.height_shift_by_scaling (B.approx_dual_basis _).1 quadratic_form_real_part_nonnegativity, rel_finite_and_toReal Z, (B.approx_dual_basis _).2, reduction_data_field_valuation_galois.red_step_commutes]
    simp only [finite_strict_complete_distance.val_unfold, Z.preserves_lattice_configuration_box_element, finite_strict_complete_distance.val_eq_M_val, B.sub_unit_trivial, inf_comm]
    split_ifs <;> ring
  have ih_result_3 : MeasureTheory.Integrable fun a : ℝ =>
      entropy_decomposition_determinant.val (y.step a) - if a ≤ 0 then entropy_decomposition_determinant.top_val (M.Sub Unit) else 0 := by
    simpa only [top_inf_eq, entropy_decomposition_determinant.top_val] using step_function_structure_entropy_decomposition_determinant.lattice_meet_integrable (⊤ : M.Sub Unit) y
  rw [B.pair_equiv_fin_mul.b_as_integral_over_steps y hy _ h0, existence_special_eigenvector]
  rw [show (fun β => B.pair_equiv_fin_mul.T.limit_under_at_top_def (B.pair_equiv_fin_mul.stab_preserved_under (y.step β))
      (B.T.power_2 (-(-finite_strict_complete_distance.is_pow_of_succ U)) (B.T.o ⊔ B.T.power_2 (-1) (B.stab_preserved_under U)))) = _ from funext key]
  rw [MeasureTheory.integral_sub (step_function_structure_entropy_decomposition_determinant.lattice_meet_integrable _ _) (ih_result_3.const_mul _),
    MeasureTheory.integral_const_mul, step_function_structure_entropy_decomposition_determinant.proj_mul_sub (by rw [finite_strict_complete_distance.val_eq_M_val]; exact Z.top_val_eq_one_2), inner_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.inner_product_step_of_set, (Z.restriction_preserves_invariants y).1,
    step_function_structure_entropy_decomposition_determinant.step_mean_eq_val, ← step_function_structure_entropy_decomposition_determinant.value_as_integral y, finite_strict_complete_distance.val_unfold, Z.preserves_lattice_configuration_box_element]
  ring

theorem bilinear_form_reduction_general (Z : reduction_data_field_valuation_galois B ι R) (y : M.F) (U : M.Sub Unit) :
    B.pair_equiv_fin_mul.b y (B.pair_equiv_fin_mul.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule U)) = inner_product_form (Z.field_map y).is_rat_of (step_function_structure_entropy_decomposition_determinant.of_submodule (Z.red U)).is_rat_of := by
  have h0 : B.pair_equiv_fin_mul.lub_value (B.pair_equiv_fin_mul.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule U)) = 0 := (B.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (step_function_structure_entropy_decomposition_determinant.of_submodule U) 0).2.1
  have hf : Continuous fun y : M.F => B.pair_equiv_fin_mul.b y (B.pair_equiv_fin_mul.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule U)) := by
    have hL : LipschitzWith (Real.toNNReal (dist (B.pair_equiv_fin_mul.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule U)) filtration_data_field_galois_approximation.o))
        fun y : M.F => B.pair_equiv_fin_mul.b y (B.pair_equiv_fin_mul.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule U)) := by
      refine LipschitzWith.of_dist_le_mul fun y y' => ?_
      have h := (B.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound y y').2.2.2.2 (B.pair_equiv_fin_mul.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule U)) filtration_data_field_galois_approximation.o h0 B.pair_equiv_fin_mul.rank_zero_eq_zero
      rw [B.pair_equiv_fin_mul.b_at_origin_is_zero, B.pair_equiv_fin_mul.b_at_origin_is_zero, sub_zero, sub_zero] at h
      rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_right (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (by rw [finite_strict_complete_distance.val_eq_M_val]; exact B.sub_unit_trivial) _ _) dist_nonneg)
    exact hL.continuous
  have hg : Continuous fun y : M.F => inner_product_form (Z.field_map y).is_rat_of (step_function_structure_entropy_decomposition_determinant.of_submodule (Z.red U)).is_rat_of := by
    have hr : LipschitzWith 1 fun y : M.F => (Z.field_map y).is_rat_of :=
      LipschitzWith.of_dist_le_mul fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (by rw [finite_strict_complete_distance.val_eq_M_val]; exact Z.top_val_eq_one_2) _ _).trans (Z.dist_nonexpanding_under y y')
    exact continuous_inner_product_identities_2.comp (hr.continuous.prodMk continuous_const)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed {y : M.F | B.pair_equiv_fin_mul.b y (B.pair_equiv_fin_mul.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule U)) =
      inner_product_form (Z.field_map y).is_rat_of (step_function_structure_entropy_decomposition_determinant.of_submodule (Z.red U)).is_rat_of} := isClosed_eq hf hg
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆ {y : M.F | B.pair_equiv_fin_mul.b y (B.pair_equiv_fin_mul.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule U)) =
      inner_product_form (Z.field_map y).is_rat_of (step_function_structure_entropy_decomposition_determinant.of_submodule (Z.red U)).is_rat_of} := fun y hy => bilinear_form_reduction_finite_range Z hy U
  exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.closure_subset_iff.2 hsub (step_function_structure_entropy_decomposition_determinant.finite_step_dense y)

end spectral_character_approximation.dense_embedding_data
