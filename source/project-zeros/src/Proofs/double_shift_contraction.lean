module

public import Proofs.pigeonhole_mod_lift
import Proofs.tower_transform_y_functional
import Proofs.tower_map_additivity
import Proofs.crt_distance_bound
import Proofs.metric_approximation_bounds
import Proofs.shift_weight_algebra
import Proofs.midpoint_distance_inequalities
import Proofs.equidistribution_distance
import Proofs.midpoint_metric_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.double_shift_contraction

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.metric_distance_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private def double_shift_map (V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (x : w.A.M.F) : w.A.M.F :=
  step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 2 ((x ⊞₂ (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1)) ⊞₂
    (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2))

private theorem first_component_in {V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : uniform_random_variable V) (c : ℝ≥0) :
    stabilizer_of_coloring V (c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1)) := by
  have hu := (modular_pair_constructions.pair_independence_from_joint hV).1
  exact stabilizer_of_coloring.mono ((approximation_data_field_sieve_construction.scaled_cycle (w := w) c).fix _ hu) fun ω ω' h => by simp only [h]

private theorem second_component_in_double_shift_contraction {V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : uniform_random_variable V) (c : ℝ≥0) :
    stabilizer_of_coloring V (c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2)) := by
  have hu := (modular_pair_constructions.pair_independence_from_joint hV).2.1
  exact stabilizer_of_coloring.mono ((approximation_data_field_sieve_construction.scaled_cycle (w := w) c).fix _ hu) fun ω ω' h => by simp only [h]

private theorem double_shift_is_contraction {V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : uniform_random_variable V) {x y : w.A.M.F}
    (hx : stabilizer_of_coloring V x) (hy : stabilizer_of_coloring V y) : dist (double_shift_map V x) (double_shift_map V y) ≤ dist x y := by
  have h1 := first_component_in (w := w) hV 2
  have h2 := second_component_in_double_shift_contraction (w := w) hV 2
  have fx := weighted_triple_approximation.indep_add_mem (weighted_triple_approximation.indep_add_mem hx h1) h2
  have successor_x := weighted_triple_approximation.indep_add_mem (weighted_triple_approximation.indep_add_mem hy h1) h2
  refine (flow_is_contraction (fx.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hV.1) (successor_x.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hV.1) 2).trans ?_
  refine (op_lipschitz _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  refine (op_lipschitz _ _ _ _).trans ?_
  rw [dist_self, add_zero]

private theorem double_shift_bounded_by_first_shift {V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : uniform_random_variable V) {x y : w.A.M.F}
    (hx : stabilizer_of_coloring V x) (hy : stabilizer_of_coloring V y) :
    dist (double_shift_map V x) (double_shift_map V y) ≤
      dist (x ⊞₂ (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1))
        (y ⊞₂ (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1)) := by
  have h1 := first_component_in (w := w) hV 2
  have h2 := second_component_in_double_shift_contraction (w := w) hV 2
  have fx := weighted_triple_approximation.indep_add_mem (weighted_triple_approximation.indep_add_mem hx h1) h2
  have successor_x := weighted_triple_approximation.indep_add_mem (weighted_triple_approximation.indep_add_mem hy h1) h2
  refine (flow_is_contraction (fx.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hV.1) (successor_x.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hV.1) 2).trans ?_
  refine (op_lipschitz _ _ _ _).trans ?_
  rw [dist_self, add_zero]

private theorem double_shift_preserves {V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : uniform_random_variable V) {x : w.A.M.F}
    (hx : stabilizer_of_coloring V x) : stabilizer_of_coloring V (double_shift_map V x) :=
  flow_preserves_measurability hV.1 (weighted_triple_approximation.indep_add_mem (weighted_triple_approximation.indep_add_mem hx (first_component_in (w := w) hV 2)) (second_component_in_double_shift_contraction (w := w) hV 2)) 2

private theorem tower_swap_additivity {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (h_siegel_exists : 0 < θ)
    (ζ' : ∀ α, structure_with_cell_distance_bound w sc (q' α) (a α)) {V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : uniform_random_variable V) :
    step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ ((θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V ⊞₂ (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y (fun o => (V o).2)) ⊞₂
      θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1)) =
      θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1) ⊞₂ (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y (fun o => (V o).2) := by
  have h_subset_4 : Indep (fun o => (V o).1) (fun o => (V o).2) := (modular_pair_constructions.pair_independence_from_joint hV).2.2
  have h_mem_z : uniform_random_variable fun o => (V o).1 := (modular_pair_constructions.pair_independence_from_joint hV).1
  have h_det_unit : uniform_random_variable fun o => (V o).2 := (modular_pair_constructions.pair_independence_from_joint hV).2.1
  have h_height_bound_17 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2) :=
    (indep_pair_map_add_and_orthogonal h_subset_4).1
  have h_stabilizer_fixed_point_5 : stabilizer_of_coloring (fun o => (V o).2) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y (fun o => (V o).2)) :=
    (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).fix _ h_det_unit
  have h_stabilizer_7 : stabilizer_of_coloring (fun o => (V o).2) (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2)) :=
    (approximation_data_field_sieve_construction.scaled_cycle (w := w) θ).fix _ h_det_unit
  have h_height_bound_3 := weighted_triple_approximation.indep_add_mem h_stabilizer_7 h_stabilizer_fixed_point_5
  have i_two_ge_one := (indep_conditional_expectation_orthogonality h_subset_4.symm h_height_bound_3).2
  have alpha_plus_three_le_two_pow_i_two := (indep_conditional_expectation_orthogonality h_subset_4.symm h_stabilizer_fixed_point_5).2
  have index_type_d_lower_bound_one := (indep_pair_map_add_and_orthogonal (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_subset_4).2
  have e1 : θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V ⊞₂ (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y (fun o => (V o).2) =
      θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1) ⊞₂ (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2) ⊞₂
        (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y (fun o => (V o).2)) := by
    rw [h_height_bound_17, smul_dist_add]
    refine commutativity_under_conditions ?_
    rw [inner_smul_left_nnreal, inner_smul_left_nnreal, inner_smul_left_nnreal, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure _ (_ ⊞₂ _), i_two_ge_one, index_type_d_lower_bound_one, inner_symm_normed_cone_structure, alpha_plus_three_le_two_pow_i_two]
    simp
  have e2 : (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1) ⊞₂ (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2) ⊞₂
        (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y (fun o => (V o).2))) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1) =
      (θ + θ) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1) ⊞₂ (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2) ⊞₂
        (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y (fun o => (V o).2)) := by
    rw [op_commutativity (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1)), commutativity_under_conditions, op_smul_add, op_commutativity]
    rw [op_smul_add, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, i_two_ge_one]
    simp
  rw [e1, e2, flow_shift_identity h_mem_z h_subset_4 h_height_bound_3 le_add_self, add_tsub_cancel_right]
  congr 1
  have hN := pairing_pattern_structure.shift_weight_algebra.split_shift_decomposition θ θ h_siegel_exists le_rfl (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction) _ h_det_unit
  rw [tsub_self] at hN
  have hN' := dist_le_zero.1 hN
  rw [op_commutativity]
  refine hN'.trans ?_
  show (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y (fun o => (V o).2) ⊞₂ (0 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => id ((V o).2)) = _
  rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_zero_right]

theorem existence_of_good_zeta {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ₀ : (sc.T)⁻¹ ≤ θ) (hθ : θ ≤ 1) (hT : sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (a α)) (ζ' : ∀ α, structure_with_cell_distance_bound w sc (q' α) (a α)) (hζ : ∀ α, approximation_structure_zmod_equidistribution_main (ζ α))
    (hζ' : ∀ α, approximation_structure_zmod_equidistribution_main (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.field_sieve_data sc (Q α) (a α)) :
    corner_distance_structure (lift_to_product_zmod θ q' (perturbed_element_construction θ id (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)))
      (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.scaled_cycle θ) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction)) (sieve_decay_power sc 3 * √(Fintype.card σ)) := by
  intro V hV
  obtain ⟨h_mem_z, h_det_unit, h_subset_4⟩ := modular_pair_constructions.pair_independence_from_joint hV
  have h_proper_analytic_action_9 : uniform_random_variable fun o => (V o).1 := h_mem_z
  have h_circle_map_eq : uniform_random_variable fun o => (V o).2 := h_det_unit
  have h_indep_12 : Indep (fun o => (V o).1) (fun o => (V o).2) := h_subset_4
  obtain ⟨h_dual_deriv_2, -, hDX⟩ := modular_pair_constructions.pair_independence_from_joint (independence_add_right hV)
  have h_is_unit_6 : uniform_random_variable fun o => zmod_shift_add (V o).1 (V o).2 := h_dual_deriv_2
  have h_indep_zmod_2 : Indep (fun o => zmod_shift_add (V o).1 (V o).2) (fun o => (V o).2) := hDX
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have h_siegel_exists : 0 < θ := by
    have : (0 : ℝ) < θ := lt_of_lt_of_le (inv_pos.2 valuation_subring_integral) hθ₀
    exact_mod_cast this
  set P := (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y (fun o => zmod_shift_add (V o).1 (V o).2) with h_p_def_3
  set P' := (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y (fun o => (V o).2) with h_p_def
  set u := θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V with hu_def
  have h_stabilizer_19 : stabilizer_of_coloring (fun o => zmod_shift_add (V o).1 (V o).2) P := (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).fix _ h_is_unit_6
  have h_stabilizer_39 : stabilizer_of_coloring V P := stabilizer_of_coloring.mono h_stabilizer_19 fun ω ω' h => by rw [h]
  have stabilizer_fixed_pt_18 : stabilizer_of_coloring (fun o => (V o).2) P' := (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).fix _ h_circle_map_eq
  have h_stabilizer_mono_4 : stabilizer_of_coloring V P' := stabilizer_of_coloring.mono stabilizer_fixed_pt_18 fun ω ω' h => by rw [h]
  have h_fix_stabilizer : stabilizer_of_coloring V u := (approximation_data_field_sieve_construction.scaled_cycle (w := w) θ).fix V hV
  have kernel_quotient_eq_2 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (fun o => zmod_shift_add (V o).1 (V o).2) (fun o => (V o).2)) =
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => zmod_shift_add (V o).1 (V o).2) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2) :=
    (indep_pair_map_add_and_orthogonal h_indep_zmod_2).1
  have h_approx_cond_14 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (fun o => zmod_shift_add (V o).1 (V o).2) (fun o => (V o).2)) =
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V := invariant_under_component_swap V
  have hip := indep_conditional_expectation_orthogonality (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_indep_zmod_2 h_stabilizer_19
  have h_height_bound_17 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V =
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2) := (indep_pair_map_add_and_orthogonal h_indep_12).1
  have hM : (P ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => id (zmod_shift_add (V o).1 (V o).2))) ⊞₂
      θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2) = u ⊞₂ P := by
    have e : (fun o => id (zmod_shift_add (V o).1 (V o).2)) = fun o => zmod_shift_add (V o).1 (V o).2 := rfl
    rw [e, commutativity_under_conditions, ← smul_dist_add, ← kernel_quotient_eq_2, h_approx_cond_14, op_commutativity]
    rw [← smul_dist_add, ← kernel_quotient_eq_2, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, hip.1, hip.2]
    simp
  show dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (double_shift_map V ((P ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
      (fun o => id (zmod_shift_add (V o).1 (V o).2))) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2)) ⊞₂
      θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1))) (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1) ⊞₂ P') ≤ _
  rw [hM]
  have hinj : Function.Injective fun x : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (x.1, x.2) :=
    fun x y h => by simpa using h
  have w_analytic_at : double_shift_map V ((2 : ℝ≥0) • u) = (2 : ℝ≥0) • u := by
    have e : (2 : ℝ≥0) • u = (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.scaled_cycle (w := w) (2 * θ)) (approximation_data_field_sieve_construction.scaled_cycle (w := w) (2 * θ))).Y V := by
      show _ = (2 * θ) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1) ⊞₂ (2 * θ) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2)
      rw [hu_def, smul_smul, h_height_bound_17, smul_dist_add]
    rw [e]
    exact transform_Y_invariant_under_indep_decomp 2 hinj _ V hV h_indep_12 ((approximation_data_field_sieve_construction.scaled_cycle (w := w) (2 * θ)).fix _ h_proper_analytic_action_9)
      ((approximation_data_field_sieve_construction.scaled_cycle (w := w) (2 * θ)).fix _ h_circle_map_eq) ((approximation_data_field_sieve_construction.scaled_cycle (w := w) (2 * θ)).mean _ h_proper_analytic_action_9)
      ((approximation_data_field_sieve_construction.scaled_cycle (w := w) (2 * θ)).mean _ h_circle_map_eq) rfl
  have h_monic_family : double_shift_map V ((2 : ℝ≥0) • P') = (2 : ℝ≥0) • P' := by
    have e : (2 : ℝ≥0) • P' = (matrix_word_data.preimage_2 Prod.snd matrix_word_data.prod_snd_is_valid
        (approximation_data_field_sieve_construction.smul (2 : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction))).Y V := rfl
    rw [e]
    exact transform_Y_invariant_under_indep_decomp 2 hinj _ V hV h_indep_12 (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _)
      ((approximation_data_field_sieve_construction.smul (2 : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction)).fix _ h_circle_map_eq) step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
      ((approximation_data_field_sieve_construction.smul (2 : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction)).mean _ h_circle_map_eq) (midpoint_zero_left _).symm
  have h2u : stabilizer_of_coloring V ((2 : ℝ≥0) • u) := (fixed_set_of_cocycle_nonempty_closed V).1.smul 2 u h_fix_stabilizer
  have two_p_ne_zero : stabilizer_of_coloring V ((2 : ℝ≥0) • P) := (fixed_set_of_cocycle_nonempty_closed V).1.smul 2 P h_stabilizer_39
  have h_naive_height_eq : stabilizer_of_coloring V ((2 : ℝ≥0) • P') := (fixed_set_of_cocycle_nonempty_closed V).1.smul 2 P' h_stabilizer_mono_4
  have isderm_implies_homogeneity : stabilizer_of_coloring V (u ⊞₂ P) := weighted_triple_approximation.indep_add_mem h_fix_stabilizer h_stabilizer_39
  have hmid := midpoint_convex_combination_identity u P
  have ha : dist (double_shift_map V (u ⊞₂ P)) ((2 : ℝ≥0) • u) ≤
      dist (katet_metric_space.mid ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • u) := by
    rw [← hmid]
    conv_lhs => rw [← w_analytic_at]
    exact double_shift_is_contraction hV isderm_implies_homogeneity h2u
  have hb : dist (double_shift_map V (u ⊞₂ P)) (double_shift_map V ((2 : ℝ≥0) • P)) ≤
      dist (katet_metric_space.mid ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P) := by
    rw [← hmid]
    exact double_shift_is_contraction hV isderm_implies_homogeneity two_p_ne_zero
  have derivation_valuation_transfer_from_hypotheses := distance_bound_main_metric_distance_bounds hT ζ ζ' hζ hζ' hq hQ pair_second_component _J hV
  have approx_comap_prop : dist (double_shift_map V ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P') ≤ 2 * (√(Fintype.card σ) * sieve_decay_power sc 2) := by
    have eval_rename_sum_inr_eq_aeval_map : dist ((2 : ℝ≥0) • P ⊞₂ (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1))
        ((2 : ℝ≥0) • P' ⊞₂ (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1)) =
        2 * dist (P ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1)) (P' ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1)) := by
      rw [← smul_dist_add, ← smul_dist_add, normed_smul_metric_space.dist_smul_nnreal]
      norm_num
    calc dist (double_shift_map V ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P')
        = dist (double_shift_map V ((2 : ℝ≥0) • P)) (double_shift_map V ((2 : ℝ≥0) • P')) := by rw [h_monic_family]
      _ ≤ _ := double_shift_bounded_by_first_shift hV two_p_ne_zero h_naive_height_eq
      _ = _ := eval_rename_sum_inr_eq_aeval_map
      _ ≤ _ := by linarith
  have hdc := dist_bound_product_moduli hθ ζ ζ' hζ hζ' hV
  have hd : dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P) ≤ dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P') +
      2 * √(6 * Fintype.card σ / sc.T) := by
    rw [normed_smul_metric_space.dist_smul_nnreal, normed_smul_metric_space.dist_smul_nnreal]
    push_cast
    linarith
  have hε₁ : 0 ≤ 2 * (√(Fintype.card σ) * sieve_decay_power sc 2) :=
    mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg valuation_subring_integral.le _))
  have hε₂ : 0 ≤ 2 * √(6 * Fintype.card σ / sc.T) := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hsq := midpoint_perturbation_bound hε₁ hε₂ ha hb approx_comap_prop hd
  rw [← midpoint_convex_combination_identity u P'] at hsq
  rw [← tower_swap_additivity h_siegel_exists ζ' hV]
  have stabilizer_fixed_pt_8 : stabilizer_of_coloring V (double_shift_map V (u ⊞₂ P) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1)) :=
    weighted_triple_approximation.indep_add_mem (double_shift_preserves hV isderm_implies_homogeneity) (first_component_in (w := w) hV θ)
  have huF : stabilizer_of_coloring V ((u ⊞₂ P') ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1)) :=
    weighted_triple_approximation.indep_add_mem (weighted_triple_approximation.indep_add_mem h_fix_stabilizer h_stabilizer_mono_4) (first_component_in (w := w) hV θ)
  refine (flow_is_contraction (stabilizer_fixed_pt_8.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hV.1) (huF.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hV.1) θ).trans ?_
  refine (op_lipschitz _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  have log_height_upper_bound_height_bounds_and_monotonicity := dist_bound_product_uniform hθ hT ζ' hζ' hq hQ pair_second_component _J hV
  have modular_difference_expression_derivative : dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P') ≤ 2 * √(6 * Fintype.card σ * (sc.T ^ (1 / 1000 : ℝ) + 1)) := by
    rw [normed_smul_metric_space.dist_smul_nnreal]
    push_cast
    linarith
  refine le_trans ?_ (sqrt_bound_with_d_and_s hT (Nat.cast_nonneg _) modular_difference_expression_derivative dist_nonneg)
  exact Real.le_sqrt_of_sq_le hsq

end spectral_character_approximation.zmod_equidistribution_main.double_shift_contraction
