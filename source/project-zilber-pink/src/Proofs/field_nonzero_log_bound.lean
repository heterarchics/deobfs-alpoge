module
public import Proofs.algebraic_independence_transform
public import Proofs.entropy_sum_bounds_2
public import Proofs.convex_sum_rearrangement
public import Proofs.zmod_lift_equidistribution
public import Proofs.independent_family_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_nonzero_log_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {rho_image_in_adjoin : κ → ℕ} [∀ α, NeZero (rho_image_in_adjoin α)] {rho_image_in_ball : ℕ} [NeZero rho_image_in_ball]

variable (D : large_construction_data w c c₁ k κ rho_image_in_adjoin rho_image_in_ball) {X : κ × Fin D.N → saturation_set → uniform_ball w.D rho_image_in_ball}

theorem field_D_M_and_v_prime_nonzero (α : κ) : D.M α ≠ 0 ∧ D.v' α ≠ 0 := by
  have h1 : rho_image_in_adjoin α ≠ 0 := NeZero.ne _
  have h2 : rho_image_in_ball ≠ 0 := NeZero.ne _
  rw [D.bounding_formula α] at h1
  rw [D.rho_image_in_ball_2 α] at h2
  simp only [large_construction_data.M, large_construction_data.N₀, ne_eq, mul_eq_zero, not_or] at h1 h2 ⊢
  tauto

theorem field_D_v1_nonzero : D.v₁ ≠ 0 := by
  intro h
  have h1 := D.t_pow_c_le_v1
  rw [h, Nat.cast_zero] at h1
  have : 0 < D.sc.T ^ c := pow_pos (by linarith [D.sc.sc_T_lower_bound]) c
  linarith

open Classical in
theorem log_card_sum_bound (hX : proper_analytic_action_data fun o i => X i o) :
    ∑ p ∈ D.Ps ∪ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * ∑ i : κ × Fin D.N, D.norm_estimate_quadratic_remainder i.1 p * Real.log (Nat.card (D.composite_structure i.1)) ≤
      combine_integrals (D.ν X) (gamma_condition w.W fun o i => quotient_mod_v (rho_image_in_adjoin i.1) (D.v' i.1) (X i o)) +
        combine_integrals (D.ν X) (gamma_condition w.W fun o i => split_with_pre_reduce w.m0 (D.M i.1) D.v₁ (rho_image_in_adjoin i.1) (X i o)) := by
  haveI : NeZero w.m0 := ⟨w.entropy_admissible.h_m0_pos_2.ne'⟩
  haveI : NeZero D.v₁ := ⟨field_D_v1_nonzero D⟩
  haveI : ∀ α, NeZero (D.M α) := fun α => ⟨(field_D_M_and_v_prime_nonzero D α).1⟩
  haveI : ∀ α, NeZero (D.v' α) := fun α => ⟨(field_D_M_and_v_prime_nonzero D α).2⟩
  haveI : ∀ α, NeZero (D.v₁ * D.v' α) := fun α => ⟨mul_ne_zero (field_D_v1_nonzero D) (field_D_M_and_v_prime_nonzero D α).2⟩
  have h_coeff_bounded : ∀ α, rho_image_in_adjoin α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.bounding_formula α]; simp only [large_construction_data.M, large_construction_data.N₀]; ring
  have h_choose_property : ∀ α, rho_image_in_ball = rho_image_in_adjoin α * D.v' α := D.rho_image_in_ball_2
  have h_x_le_u := indep_pi_iff.mp hX
  have existence_of_differentiable_determinant_function : ∀ α (x y : uniform_ball w.D rho_image_in_ball),
      split_high_low w.m0 (D.M α) (D.v₁ * D.v' α) x = split_high_low w.m0 (D.M α) (D.v₁ * D.v' α) y →
      split_with_pre_reduce w.m0 (D.M α) D.v₁ (rho_image_in_adjoin α) x = split_with_pre_reduce w.m0 (D.M α) D.v₁ (rho_image_in_adjoin α) y ∧
        quotient_mod_v (rho_image_in_adjoin α) (D.v' α) x = quotient_mod_v (rho_image_in_adjoin α) (D.v' α) y := by
    intro α x y hxy
    have h := kernel_equality_of_splits (D := w.D) (h_coeff_bounded α) (h_choose_property α)
    have h' : Setoid.ker (fun x : uniform_ball w.D rho_image_in_ball =>
        (split_with_pre_reduce w.m0 (D.M α) D.v₁ (rho_image_in_adjoin α) x, quotient_mod_v (rho_image_in_adjoin α) (D.v' α) x)) x y := by
      rw [← h]; exact Setoid.ker_def.mpr hxy
    exact Prod.ext_iff.mp (Setoid.ker_def.mp h')
  have htop : ∀ i : κ × Fin D.N, proper_analytic_action_data fun o => quotient_mod_v (rho_image_in_adjoin i.1) (D.v' i.1) (X i o) := fun i =>
    pairwise_indep_proj_right (preserves_property_under_reduce_split (h_coeff_bounded i.1) (h_choose_property i.1) (h_x_le_u.1 i))
  have h_k_g_snd : ∀ i : κ × Fin D.N, proper_analytic_action_data fun o => split_with_pre_reduce w.m0 (D.M i.1) D.v₁ (rho_image_in_adjoin i.1) (X i o) := fun i =>
    pairwise_indep_proj_right (decomposition_preserves_measurable_set (h_coeff_bounded i.1) (h_choose_property i.1) (h_x_le_u.1 i))
  have hcard : ∀ α, Real.log (Nat.card (D.composite_structure α)) =
      Real.log (Fintype.card (w.D → ZMod (D.v' α))) +
        Real.log (Fintype.card ((w.D → ZMod D.v₁) × uniform_ball w.D w.m0)) := by
    intro α
    have e : Nat.card (D.composite_structure α) = Fintype.card (w.D → ZMod (D.v' α)) *
        Fintype.card ((w.D → ZMod D.v₁) × uniform_ball w.D w.m0) := by
      rw [Nat.card_eq_fintype_card]
      simp only [large_construction_data.composite_structure, uniform_ball, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
      ring
    rw [e, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have power_param : ∀ {Γ : κ × Fin D.N → Type} (Z : ∀ i, saturation_set → Γ i), mutually_independent Z → (∀ i, Loc (Z i)) →
      (∀ i, measurable_wrt (D.residue_map_algebraic_independence_transformed_family X i) (Z i)) → ∀ (t : κ × Fin D.N → ℝ) (p : transcendental_witness L),
      ∑ i, t i * Real.log (Nat.card (D.composite_structure i.1)) ≤
        (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W fun o i => quotient_mod_v (rho_image_in_adjoin i.1) (D.v' i.1) (X i o))
            ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (convex_combination_probabilistic_independence_bounds_3 w.W Z fun i => (t i).toNNReal)) +
          (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W fun o i => split_with_pre_reduce w.m0 (D.M i.1) D.v₁ (rho_image_in_adjoin i.1) (X i o))
            ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (convex_combination_probabilistic_independence_bounds_3 w.W Z fun i => (t i).toNNReal)) := by
    intro Γ Z one_point_weighted_sum_probabilistic_independence_bounds hL hR t p
    have hT := partial_rref_form.entropy_sum_upper_bound_pointwise w.tomasking_structure Z (fun i => (t i).toNNReal) one_point_weighted_sum_probabilistic_independence_bounds hL
      (A := fun i o => quotient_mod_v (rho_image_in_adjoin i.1) (D.v' i.1) (X i o)) htop
      (fun i o o' h => (existence_of_differentiable_determinant_function i.1 _ _ (hR i o o' h)).2) p
    have hC := partial_rref_form.entropy_sum_upper_bound_pointwise w.tomasking_structure Z (fun i => (t i).toNNReal) one_point_weighted_sum_probabilistic_independence_bounds hL
      (A := fun i o => split_with_pre_reduce w.m0 (D.M i.1) D.v₁ (rho_image_in_adjoin i.1) (X i o)) h_k_g_snd
      (fun i o o' h => (existence_of_differentiable_determinant_function i.1 _ _ (hR i o o' h)).1) p
    refine le_trans ?_ (add_le_add hT hC)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcard i.1, ← mul_add]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
      (add_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
        (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)))
  have h_lift_preserves_pair : ∀ p ∈ D.Ps ∪ D.P₂, ∑ i : κ × Fin D.N, D.norm_estimate_quadratic_remainder i.1 p * Real.log (Nat.card (D.composite_structure i.1)) ≤
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W fun o i => quotient_mod_v (rho_image_in_adjoin i.1) (D.v' i.1) (X i o)) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (D.place_scaled_matrix X p)) +
        (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W fun o i => split_with_pre_reduce w.m0 (D.M i.1) D.v₁ (rho_image_in_adjoin i.1) (X i o))
          ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (D.place_scaled_matrix X p)) := by
    intro p hp
    by_cases hPs : p ∈ D.Ps
    · have one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent (D.pair_with_ideal_elem X p) := additive_combinatorics_sieve.mutually_independent.equidistribution_transfer_additive_combinatorics_sieve h_x_le_u.2 fun i o o' h => by
        simp only [large_construction_data.pair_with_ideal_elem, large_construction_data.lift_to_ring_of_integers, large_construction_data.residue_map_algebraic_independence_transformed_family, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h]
      have hR : ∀ i, measurable_wrt (D.residue_map_algebraic_independence_transformed_family X i) (D.pair_with_ideal_elem X p i) := fun i o o' h => congrArg Prod.snd h
      have ht : D.place_scaled_matrix X p = convex_combination_probabilistic_independence_bounds_3 w.W (D.pair_with_ideal_elem X p) fun i => (D.norm_estimate_quadratic_remainder i.1 p).toNNReal := by
        simp only [large_construction_data.place_scaled_matrix, large_construction_data.norm_estimate_quadratic_remainder, hPs, if_true]
      rw [ht]
      exact power_param _ one_point_weighted_sum_probabilistic_independence_bounds one_point_weighted_sum_probabilistic_independence_bounds.1 hR _ p
    · have hP₂ : p ∈ D.P₂ := by
        rcases Finset.mem_union.mp hp with h | h
        · exact absurd h hPs
        · exact h
      have one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent (D.pair_with_residue_construction X) := additive_combinatorics_sieve.mutually_independent.equidistribution_transfer_additive_combinatorics_sieve h_x_le_u.2 fun i o o' h => by
        simp only [large_construction_data.pair_with_residue_construction, large_construction_data.lift_to_ring_of_integers, large_construction_data.residue_map_algebraic_independence_transformed_family, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h]
      have hR : ∀ i, measurable_wrt (D.residue_map_algebraic_independence_transformed_family X i) (D.pair_with_residue_construction X i) := fun i o o' h => congrArg Prod.snd h
      have ht : D.place_scaled_matrix X p = convex_combination_probabilistic_independence_bounds_3 w.W (D.pair_with_residue_construction X) fun i => (D.norm_estimate_quadratic_remainder i.1 p).toNNReal := by
        have e : (fun i : κ × Fin D.N => (D.norm_estimate_quadratic_remainder i.1 p).toNNReal) =
            D.a₂.toNNReal • (1 : κ × Fin D.N → ℝ≥0) := by
          funext i
          simp [large_construction_data.norm_estimate_quadratic_remainder, hPs, hP₂]
        rw [e, additive_combinatorics_sieve.weighted_sum_smul_linearity, additive_combinatorics_sieve.scale_one_gives_second w.W one_point_weighted_sum_probabilistic_independence_bounds one_point_weighted_sum_probabilistic_independence_bounds.1]
        simp only [large_construction_data.place_scaled_matrix, hPs, if_false, large_construction_data.function_definable]
      rw [ht]
      exact power_param _ one_point_weighted_sum_probabilistic_independence_bounds one_point_weighted_sum_probabilistic_independence_bounds.1 hR _ p
  have hwt : ∀ p : transcendental_witness L, 0 ≤ w.normalized_log_norm_field_ext_galois_submodule p := fun p => by
    unfold Ext.normalized_log_norm_field_ext_galois_submodule
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
  have hb : ∀ y, combine_integrals (D.ν X) y =
      ∑ p ∈ D.Ps ∪ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (D.place_scaled_matrix X p)) := by
    intro y
    unfold combine_integrals
    rw [large_construction_data.ν, support_of_finite_product_eq]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [mk_finite_support_n_at_prime _ hp]
  rw [hb, hb, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h_lift_preserves_pair p hp) (hwt p)

end additive_combinatorics_sieve.Field.field_galois_approximation.field_nonzero_log_bound
