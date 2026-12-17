module
public import Proofs.section_field_nonzero
import Proofs.measurable_derivative_independence
import Proofs.admissible_set_approximation
import Proofs.galois_sum_equivalence_bounds
import Proofs.norm_triangle_sieve_bound
import Proofs.projection_module_properties
import Proofs.lipschitz_approximation_predicate
import Proofs.bijective_modular_split
import Proofs.finite_probability_entropy
import Proofs.independent_family_props
import Proofs.probabilistic_independence_bounds_5

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace polynomial_and_power_bounds

theorem polynomial_bound_x_ge_100 {x a b : ℝ} (hx : 100 ≤ x) (ha : a ≤ 4 * x ^ 5) (hb : b ≤ x ^ 2) :
    a + b ≤ x ^ 9 - x ^ 8 := by
  have hx0 : 0 ≤ x := by linarith
  have step : ∀ m : ℕ, 100 * x ^ m ≤ x ^ (m + 1) := fun m => by
    rw [pow_succ]
    nlinarith [pow_nonneg hx0 m]
  have h2 : 100 * x ^ 2 ≤ x ^ 3 := step 2
  have h3 : 100 * x ^ 3 ≤ x ^ 4 := step 3
  have h4 : 100 * x ^ 4 ≤ x ^ 5 := step 4
  have h5 : 100 * x ^ 5 ≤ x ^ 6 := step 5
  have reduction_coordinate_height_dichotomy : 100 * x ^ 6 ≤ x ^ 7 := step 6
  have h7 : 100 * x ^ 7 ≤ x ^ 8 := step 7
  have z_sub_x_ne_zero : 100 * x ^ 8 ≤ x ^ 9 := step 8
  have hp : 0 ≤ x ^ 2 := pow_nonneg hx0 2
  linarith

theorem B_bound {T A : ℝ} {c₁ k : ℕ} (hT : 2 ≤ T) (hA : A ≤ T * (T ^ (20 * c₁) + 1)) (hk : 20 * c₁ + 2 ≤ k) :
    A ≤ T ^ k := by
  have analytic_approx_3 : 1 ≤ T := by linarith
  have h1 : 1 ≤ T ^ (20 * c₁) := one_le_pow₀ analytic_approx_3
  have h2 : T * (T ^ (20 * c₁) + 1) ≤ T ^ (20 * c₁ + 2) := by
    rw [pow_add, pow_two]
    have h3 : T ^ (20 * c₁) * 2 ≤ T ^ (20 * c₁) * T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h4 : 0 ≤ T * (T ^ (20 * c₁) * T - T ^ (20 * c₁) - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact hA.trans (h2.trans (pow_le_pow_right₀ analytic_approx_3 hk))

end polynomial_and_power_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {rho_image_in_adjoin : κ → ℕ} [∀ α, NeZero (rho_image_in_adjoin α)] {rho_image_in_ball : ℕ} [NeZero rho_image_in_ball]

namespace field_section_construction

theorem main_construction_properties_field_section_construction [NeZero w.m0] (D : large_construction_data w c c₁ k κ rho_image_in_adjoin rho_image_in_ball) (hc₁ : 1 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) {s : sieve_parameter_context}
    (hT : s.T = D.scale_params_2.T) (J : ∀ α, w.valuation_lifting s (D.M α) (fun τ' => (combine_valuations D.σ (D.g.interval_indicator_function (D.iA α) (D.commuting_subalgebra_def α)) ((D.amf_construction α).truncated_function_extension (D.iA α)) τ').iterative_join))
    (X : κ × Fin D.N → saturation_set → uniform_ball w.D rho_image_in_ball) (hX : proper_analytic_action_data (fun o i => X i o)) :
    is_nonpositive_on_special_set (w.product_over_indexed_galois_families (fun i : κ × Fin D.N => J i.1) (reindex_X_x D X) ⊞₂ gamma_condition w.W (fun o i => D.residue_map_algebraic_independence_transformed_family X i o)) ∧ (w.product_over_indexed_galois_families (fun i : κ × Fin D.N => J i.1) (reindex_X_x D X) ⊞₂ gamma_condition w.W (fun o i => D.residue_map_algebraic_independence_transformed_family X i o)).step_mean = 0 ∧
      stabilizer_of_coloring (fun o i => X i o) (w.product_over_indexed_galois_families (fun i : κ × Fin D.N => J i.1) (reindex_X_x D X) ⊞₂ gamma_condition w.W (fun o i => D.residue_map_algebraic_independence_transformed_family X i o)) ∧
      p_adic_norm_formula (w.product_over_indexed_galois_families (fun i : κ × Fin D.N => J i.1) (reindex_X_x D X)) ^ 2 + H (fun o i => D.residue_map_algebraic_independence_transformed_family X i o) ≤ D.scale_params_2.T ^ 9 - D.scale_params_2.T ^ 8 := by
  classical
  have h_not_in_ideal_4 : ∀ i, proper_analytic_action_data (X i) := (indep_pi_iff.mp hX).1
  have h_coeff_bounded : ∀ α, rho_image_in_adjoin α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.bounding_formula α]
    simp only [large_construction_data.M, large_construction_data.N₀]
    ring
  have hmid : ∀ i : κ × Fin D.N, proper_analytic_action_data (reindex_X_x D X i) := fun i =>
    independent_family_measure.joint_valid_implies_component_valid (preserves_property_under_three_way_split (h_coeff_bounded i.1) (D.rho_image_in_ball_2 i.1) (h_not_in_ideal_4 i))
  have measurable_reindex : ∀ i : κ × Fin D.N, measurable_wrt (reindex_X_x D X i) (fun o i => X i o) := fun i o o' h => by
    show middle_component_mod_M w.m0 (D.M i.1) (X i o) = middle_component_mod_M w.m0 (D.M i.1) (X i o')
    rw [show X i o = X i o' from congrFun h i]
  have h_measurable : measurable_wrt (fun o i => D.residue_map_algebraic_independence_transformed_family X i o) (fun o i => X i o) := fun o o' h => by
    funext i
    show split_high_low w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o) = split_high_low w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o')
    rw [show X i o = X i o' from congrFun h i]
  have h_loc_dependent : Loc (fun o i => D.residue_map_algebraic_independence_transformed_family X i o) := hX.1.pair_relation_base h_measurable
  have hk' : ∀ i : κ × Fin D.N, stabilizer_of_coloring (reindex_X_x D X i) (w.product_over_galois_family (J i.1) (reindex_X_x D X i)) ∧ is_nonpositive_on_special_set (w.product_over_galois_family (J i.1) (reindex_X_x D X i)) :=
    fun i => (admissible_set_property w.tomasking_structure (reindex_X_x D X i)).span_of_finset_pairwise fun τ' _ =>
      ⟨(main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.Z_is_equivalence w (J i.1 τ').toapproximation_structure_field_sieve_construction).eqv.span_implies (hmid i),
        (main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.Z_is_equivalence w (J i.1 τ').toapproximation_structure_field_sieve_construction).valid_implies_well_formed _ (hmid i)⟩
  have hY : w.product_over_indexed_galois_families (fun i : κ × Fin D.N => J i.1) (reindex_X_x D X) ∈ zero_valued_set w.tomasking_structure (fun o i => X i o) :=
    (admissible_set_property w.tomasking_structure (fun o i => X i o)).span_of_finset_pairwise fun i _ => ⟨(hk' i).1.mono (measurable_reindex i), (hk' i).2⟩
  have hR : gamma_condition w.W (fun o i => D.residue_map_algebraic_independence_transformed_family X i o) ∈ zero_valued_set w.tomasking_structure (fun o i => X i o) :=
    ⟨(W_Z_satisfies_predicate h_loc_dependent).mono h_measurable, loc_implies_of_construction h_loc_dependent⟩
  have hS := (admissible_set_property w.tomasking_structure (fun o i => X i o)).box _ hY _ hR
  refine ⟨hS.2, hS.2.step_mean, hS.1, ?_⟩
  set T : ℝ := D.sc.T with ht_def
  have h_sc_lower_bound : (100 : ℝ) ≤ T := D.sc.sc_T_lower_bound
  have factorial_degree_bound : D.scale_params_2.T = T ^ k := D.scaled_config_compat.2.2.2.2.1
  have hT' : D.sc'.T = T ^ 20 := D.inner'.2.2.2.2.1
  set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with hd
  have h_finrank_pos : d = (Fintype.card w.D : ℝ) := by
    rw [hd]
    norm_cast
    rw [w.card_D_eq_finrank]
    convert IsGalois.card_aut_eq_finrank ℚ L
    exact Nat.card_eq_fintype_card.symm
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
    have : 0 < Fintype.card w.D := by rw [w.card_D_eq_finrank]; exact Module.finrank_pos
    exact_mod_cast this
  have h_supported_by_k_2 : 1 ≤ w.supported_by_K_only := hD1.trans w.card_D_le_bound
  have h_moller_2 : d ≤ T := by
    rw [h_finrank_pos]
    exact w.card_D_le_bound.trans ((le_self_pow₀ h_supported_by_k_2 (by norm_num)).trans D.jacobian_u_bound_exp.2.2.2)
  have moller_character_formula : 0 ≤ d := by rw [h_finrank_pos]; linarith
  set A : ℝ := (Fintype.card (κ × Fin D.N) : ℝ) with hA
  have h_poly_coeff_nonneg : 0 ≤ A := Nat.cast_nonneg _
  have h_single_le_sum : A ≤ T ^ k := by
    refine polynomial_and_power_bounds.B_bound (by linarith) ?_ hk
    rw [hA, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hN : (D.N : ℝ) ≤ T ^ (20 * c₁) + 1 := by
      have := D.cell_dimension_bound
      rw [hT', ← pow_mul] at this
      exact this
    exact mul_le_mul D.card_le hN (Nat.cast_nonneg _) (by linarith)
  have h_t_le_pow : T ≤ T ^ k := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ k := pow_le_pow_right₀ (by linarith) (by omega)
  set x : ℝ := D.scale_params_2.T with hx
  have beta_t_bound : (100 : ℝ) ≤ x := D.scale_params_2.sc_T_lower_bound
  have h_mul_le_16 : s.T = x := hT
  have h_sep : p_adic_norm_formula (w.product_over_indexed_galois_families (fun i : κ × Fin D.N => J i.1) (reindex_X_x D X)) ≤ A * (d * (2 * √x)) := by
    unfold main_construction_data_additive_combinatorics_sieve.product_over_indexed_galois_families
    refine (norm_triangle_and_sieve_bound.norm_finset_sum_triangle w _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => galois_sum_bounds.sum_bound_by_card_times_sqrt w (J i.1) (hmid i)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_mul_le_16]
  have hsq : p_adic_norm_formula (w.product_over_indexed_galois_families (fun i : κ × Fin D.N => J i.1) (reindex_X_x D X)) ^ 2 ≤ 4 * x ^ 5 := by
    have h0 := norm_nonneg_normed_cone_structure_3 (w.product_over_indexed_galois_families (fun i : κ × Fin D.N => J i.1) (reindex_X_x D X))
    have h1 : p_adic_norm_formula (w.product_over_indexed_galois_families (fun i : κ × Fin D.N => J i.1) (reindex_X_x D X)) ^ 2 ≤ (A * (d * (2 * √x))) ^ 2 :=
      pow_le_pow_left₀ h0 h_sep 2
    have hsx : (√x) ^ 2 = x := Real.sq_sqrt (by linarith)
    have hAx : A ≤ x := by rw [factorial_degree_bound]; exact h_single_le_sum
    have hdx : d ≤ x := by rw [factorial_degree_bound]; exact h_moller_2.trans h_t_le_pow
    have h2 : (A * (d * (2 * √x))) ^ 2 = 4 * (A ^ 2 * d ^ 2) * x := by
      have e : (A * (d * (2 * √x))) ^ 2 = 4 * (A ^ 2 * d ^ 2) * (√x) ^ 2 := by ring
      rw [e, hsx]
    have h3 : A ^ 2 * d ^ 2 ≤ x ^ 2 * x ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ h_poly_coeff_nonneg hAx 2) (pow_le_pow_left₀ moller_character_formula hdx 2) (by positivity) (by positivity)
    have h4 : 4 * (A ^ 2 * d ^ 2) * x ≤ 4 * (x ^ 2 * x ^ 2) * x := by
      have : 0 ≤ x := by linarith
      nlinarith
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ 4 * (x ^ 2 * x ^ 2) * x := h4
      _ = 4 * x ^ 5 := by ring
  have hcard : ∀ α : κ, Real.log (Fintype.card (D.composite_structure α)) ≤ D.z := by
    intro α
    have hc : Fintype.card (D.composite_structure α) ≤ rho_image_in_ball ^ Fintype.card w.D := by
      have e1 : Fintype.card (D.composite_structure α) = (D.v₁ * D.v' α * w.m0) ^ Fintype.card w.D := by
        simp only [large_construction_data.composite_structure, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
      rw [e1]
      apply Nat.pow_le_pow_left
      have h_choose_property : rho_image_in_ball = w.m0 * D.M α * D.v₁ * D.v' α := (D.rho_image_in_ball_2 α).trans (by rw [h_coeff_bounded α])
      have hM : 1 ≤ D.M α := NeZero.one_le
      calc D.v₁ * D.v' α * w.m0 = D.v₁ * D.v' α * w.m0 * 1 := (mul_one _).symm
        _ ≤ D.v₁ * D.v' α * w.m0 * D.M α := Nat.mul_le_mul_left _ hM
        _ = w.m0 * D.M α * D.v₁ * D.v' α := by ring
        _ = rho_image_in_ball := h_choose_property.symm
    have hpos : (0 : ℝ) < Fintype.card (D.composite_structure α) := by exact_mod_cast Fintype.card_pos
    calc Real.log (Fintype.card (D.composite_structure α)) ≤ Real.log ((rho_image_in_ball : ℝ) ^ Fintype.card w.D) :=
          Real.log_le_log hpos (by exact_mod_cast hc)
      _ = (Fintype.card w.D : ℝ) * Real.log rho_image_in_ball := by rw [Real.log_pow]
      _ ≤ D.z := D.card_log_bound
  have hH : H (fun o i => D.residue_map_algebraic_independence_transformed_family X i o) ≤ A * T := by
    refine (additive_combinatorics_sieve.entropy_upper_bound_log_card h_loc_dependent).trans ?_
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (fun i _ => by positivity)]
    calc ∑ i : κ × Fin D.N, Real.log (Fintype.card (D.composite_structure i.1)) ≤ ∑ _i : κ × Fin D.N, T :=
          Finset.sum_le_sum fun i _ => (hcard i.1).trans D.norm_bounds_under_homomorphism
      _ = A * T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_coeff_vanishes_3 : H (fun o i => D.residue_map_algebraic_independence_transformed_family X i o) ≤ x ^ 2 := by
    refine hH.trans ?_
    have hAx : A ≤ x := by rw [factorial_degree_bound]; exact h_single_le_sum
    have eval_nonzero_3 : T ≤ x := by rw [factorial_degree_bound]; exact h_t_le_pow
    rw [pow_two]
    exact mul_le_mul hAx eval_nonzero_3 (by linarith) (by linarith)
  exact polynomial_and_power_bounds.polynomial_bound_x_ge_100 beta_t_bound hsq h_coeff_vanishes_3

end field_section_construction
end additive_combinatorics_sieve.Field.field_galois_approximation
