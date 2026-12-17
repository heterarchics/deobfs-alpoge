module

public import Proofs.zmod_lift_equidistribution
public import Proofs.predicate_height_bounds
public import Proofs.rational_approx_zmod_lift
public import Proofs.normed_cone_structure
public import Proofs.convex_cone_partial_sums
public import Proofs.independent_family_props
public import Proofs.independent_rename_partition
public import Proofs.kernel_equivariance_local
public import Proofs.group_action_independence
public import Proofs.projection_norm_lipschitz
public import Proofs.joint_measure_shifts
public import Proofs.step_function_integration
public import Proofs.entropy_distance_bounds_3
public import Proofs.distance_correction_invariance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace locality_smoothed_measure

section Vars

variable {Γ₁ Γ₂ : Type}

theorem locality_preserved_under_approximation {Z : product_finite_type → Γ₁} {Z' : product_finite_type → Γ₂} (h : Loc Z) (h' : measurable_wrt Z' Z) : Loc Z' := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => h' x y (hI hxy)⟩

theorem loc_of_pair {Z : product_finite_type → Γ₁} {Z' : product_finite_type → Γ₂} (h : Loc Z) (h' : Loc Z') : Loc (shifted_pair Z Z') := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := h'
  refine ⟨I ∪ J, fun x y hxy => ?_⟩
  have h1 : Z x = Z y := hI fun i hi => hxy i (by rw [Finset.coe_union]; exact Or.inl hi)
  have h2 : Z' x = Z' y := left_kernel_of_one_minus_eps fun i hi => hxy i (by rw [Finset.coe_union]; exact Or.inr hi)
  show (Z x, Z' x) = (Z y, Z' y)
  rw [h1, h2]

theorem outer_measure_monotone_crt_zmod_function_equivalences {P P' : product_finite_type → Prop} (h : ∀ o, P o → P' o) : probability_x P ≤ probability_x P' :=
  measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

end Vars

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def p_adic_lift_bound (v : option_int_type) : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) where
  toFun p := (p.1, add_int_to_zmod p.2 (apply_sieve_equidistribution v (lift p.1)))
  invFun p := (p.1, add_int_to_zmod p.2 (-apply_sieve_equidistribution v (lift p.1)))
  left_inv p := Prod.ext rfl (funext fun α => by simp [add_int_to_zmod])
  right_inv p := Prod.ext rfl (funext fun α => by simp [add_int_to_zmod])

theorem shifted_family_satisfies_condition_pos (v : option_int_type) {X : product_finite_type → ∀ α, ZMod (q' α)} {U : product_finite_type → ∀ α, ZMod (q α)} (h : uniform_random_variable (shifted_pair X U)) :
    uniform_random_variable (shifted_pair X fun o => add_int_to_zmod (U o) (apply_sieve_equidistribution v (lift (X o)))) :=
  independent_family_measure.indep_equiv_map h (p_adic_lift_bound v)

theorem shifted_family_satisfies_condition_neg (v : option_int_type) {X : product_finite_type → ∀ α, ZMod (q' α)} {A : product_finite_type → ∀ α, ZMod (q α)}
    (h : uniform_random_variable (shifted_pair X A)) : uniform_random_variable (shifted_pair X fun o => add_int_to_zmod (A o) (-apply_sieve_equidistribution v (lift (X o)))) :=
  independent_family_measure.indep_equiv_map h (p_adic_lift_bound v).symm

def smoothed_measure (ρ₀ : ℝ≥0) (U : product_finite_type → ∀ α, ZMod (q α)) : w.A.M.F :=
  span_of_finset_pairwise (Finset.range r) (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (U o)) ⊞₂
    ρ₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U

theorem smoothed_measure_is_local (ρ₀ : ℝ≥0) {U : product_finite_type → ∀ α, ZMod (q α)} (hU : Loc U) : stabilizer_of_coloring U (smoothed_measure (w := w) ρ₀ U) := by
  refine weighted_triple_approximation.indep_add_mem ?_ (weighted_triple_approximation.scalar_mul_preserves_vanishing (W_Z_satisfies_predicate hU) ρ₀)
  exact convex_cone_with_addition.span_of_finset_pairwise (fixed_set_of_cocycle_nonempty_closed U).1 fun i _ =>
    stabilizer_of_coloring.mono (W_Z_satisfies_predicate (locality_preserved_under_approximation hU fun _ _ h => congrArg (restrict_zmod_family i) h)) fun _ _ h => congrArg (restrict_zmod_family i) h

theorem smoothed_measure_vanishes_at_origin (ρ₀ : ℝ≥0) {U : product_finite_type → ∀ α, ZMod (q α)} (hU : Loc U) : (smoothed_measure (w := w) ρ₀ U).step_mean = 0 := by
  unfold smoothed_measure
  rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, matrix_word_data.tow_mean_of_local_zero _ hU, mul_zero, add_zero, additive_combinatorics_sieve.sum_zero_mean]
  exact Finset.sum_eq_zero fun i _ =>
    matrix_word_data.tow_mean_of_local_zero _ (locality_preserved_under_approximation hU fun _ _ h => congrArg (restrict_zmod_family i) h)

theorem dist_bound_via_discretization {T : Type} (π : (∀ α, ZMod (q α)) → T) {U U' : product_finite_type → ∀ α, ZMod (q α)} (hU : Loc U)
    (hU' : Loc U') {τ S : ℝ} (hτ : 0 ≤ τ) (h : probability_x (fun o => U o ≠ U' o) ≤ τ)
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => π (U o)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => π (U' o)) ≤ 2 * sqrt_three_tau_power_plus_tau_h τ S := by
  classical
  have hl : ∀ {V : product_finite_type → ∀ α, ZMod (q α)}, Loc V → Loc fun o => π (V o) := fun hV =>
    locality_preserved_under_approximation hV fun _ _ h => congrArg π h
  have hp : ∀ {V V' : product_finite_type → ∀ α, ZMod (q α)}, probability_x (fun o => V o ≠ V' o) ≤ τ →
      probability_x (fun o => π (V o) ≠ id (π (V' o))) ≤ τ := fun hV =>
    (outer_measure_monotone_crt_zmod_function_equivalences fun o ho he => ho (by rw [he]; rfl)).trans hV
  have h' : probability_x (fun o => U' o ≠ U o) ≤ τ :=
    (outer_measure_monotone_crt_zmod_function_equivalences fun o ho he => ho he.symm).trans h
  have hc : Real.log ((Finset.univ.image π).card : ℝ) ≤ S := by
    have h1 : ((Finset.univ.image π).card : ℝ) ≤ ∏ α, (q α : ℝ) := by
      have := Finset.card_image_le (s := Finset.univ) (f := π)
      rw [Finset.card_univ, Fintype.card_pi] at this
      simp only [ZMod.card] at this
      exact_mod_cast this
    have h0 : (0 : ℝ) < (Finset.univ.image π).card := by
      exact_mod_cast Finset.card_pos.mpr (Finset.univ_nonempty.image π)
    exact (Real.log_le_log h0 h1).trans hS
  exact additive_combinatorics_sieve.distance_bound_via_mutual_maps w.A.toadmissible_structure_entropy_decomposition_determinant (hl hU) (hl hU') id id (Finset.univ.image π)
    (Finset.univ.image π) (fun o => Finset.mem_image_of_mem π (Finset.mem_univ _))
    (fun o => Finset.mem_image_of_mem π (Finset.mem_univ _)) hτ (hp h) (hp h') hc hc

theorem dist_bound_via_smoothed_measure (ρ₀ : ℝ≥0) {U U' : product_finite_type → ∀ α, ZMod (q α)} (hU : Loc U) (hU' : Loc U') {τ S : ℝ}
    (hτ : 0 ≤ τ) (h : probability_x (fun o => U o ≠ U' o) ≤ τ) (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    dist (smoothed_measure (w := w) ρ₀ U) (smoothed_measure ρ₀ U') ≤ 2 * ((r : ℝ) + ρ₀) * sqrt_three_tau_power_plus_tau_h τ S := by
  have height_bound_bilinear : ∀ i : ℕ, dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (U o))
      (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (U' o)) ≤ 2 * sqrt_three_tau_power_plus_tau_h τ S := fun i =>
    dist_bound_via_discretization (restrict_zmod_family i) hU hU' hτ h hS
  have term_dcreeo : dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U') ≤ 2 * sqrt_three_tau_power_plus_tau_h τ S :=
    dist_bound_via_discretization id hU hU' hτ h hS
  unfold smoothed_measure
  calc _ ≤ dist (span_of_finset_pairwise (Finset.range r) fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (U o))
          (span_of_finset_pairwise (Finset.range r) fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (U' o)) +
        dist (ρ₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U) (ρ₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U') := normed_smul_metric_space.op_lipschitz _ _ _ _
    _ ≤ ∑ i ∈ Finset.range r, dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (U o))
          (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (U' o)) +
        ρ₀ * dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U') :=
      add_le_add (dist_weighted_avg_le_sum_dist _ _ _) (le_of_eq (normed_smul_metric_space.dist_smul_nnreal _ _ _))
    _ ≤ ∑ _i ∈ Finset.range r, 2 * sqrt_three_tau_power_plus_tau_h τ S + ρ₀ * (2 * sqrt_three_tau_power_plus_tau_h τ S) :=
      add_le_add (Finset.sum_le_sum fun i _ => height_bound_bilinear i) (mul_le_mul_of_nonneg_left term_dcreeo ρ₀.2)
    _ = 2 * ((r : ℝ) + ρ₀) * sqrt_three_tau_power_plus_tau_h τ S := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

theorem transformed_Y_eval_pos_shift (v : option_int_type) (ρ₀ : ℝ≥0) (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) {X : product_finite_type → ∀ α, ZMod (q' α)}
    {U : product_finite_type → ∀ α, ZMod (q α)} (h : uniform_random_variable (shifted_pair X U)) :
    (indicator_map q' v ρ₀ Y).Y X = preserves_truncation X (Y.Y (fun o => add_int_to_zmod (U o) (apply_sieve_equidistribution v (lift (X o)))) ⊞₂ smoothed_measure ρ₀ U) :=
  matrix_word_data.push_y_evaluates_component (mk_lifted_product_field v ρ₀ Y) X U h

theorem transformed_Y_eval_neg_shift (v : option_int_type) (ρ₀ : ℝ≥0) (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) {X : product_finite_type → ∀ α, ZMod (q' α)}
    {A : product_finite_type → ∀ α, ZMod (q α)} (h : uniform_random_variable (shifted_pair X A)) :
    (indicator_map q' v ρ₀ Y).Y X =
      preserves_truncation X (Y.Y A ⊞₂ smoothed_measure ρ₀ fun o => add_int_to_zmod (A o) (-apply_sieve_equidistribution v (lift (X o)))) := by
  rw [transformed_Y_eval_pos_shift v ρ₀ Y (shifted_family_satisfies_condition_neg v h)]
  have hb : (fun o => add_int_to_zmod (add_int_to_zmod (A o) (-apply_sieve_equidistribution v (lift (X o)))) (apply_sieve_equidistribution v (lift (X o)))) = A :=
    funext fun o => funext fun α => by simp [add_int_to_zmod]
  rw [hb]

end locality_smoothed_measure

open locality_smoothed_measure

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem transform_preserves_approximation (v : option_int_type) (ρ₀ : ℝ≥0) {Y Y' : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {e : ℝ} (h : corner_distance_structure Y Y' e) :
    corner_distance_structure (indicator_map q' v ρ₀ Y) (indicator_map q' v ρ₀ Y') e := by
  intro X hX
  obtain ⟨U, hU, hUX⟩ := exists_independent_rename (∀ α, ZMod (q α)) hX.1
  have h_x_le_u : uniform_random_variable (shifted_pair X U) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hX, hU, hUX.symm⟩
  have hA := independent_family_measure.pair_independent_snd (shifted_family_satisfies_condition_pos v h_x_le_u)
  rw [transformed_Y_eval_pos_shift v ρ₀ Y h_x_le_u, transformed_Y_eval_pos_shift v ρ₀ Y' h_x_le_u]
  exact (weighted_triple_approximation.conditional_expectation_is_contraction _ _ _).trans ((weighted_triple_approximation.binary_op_lipschitz_left _ _ _).trans (h _ hA))

theorem transformed_Y_spread_bound (v : option_int_type) (ρ₀ : ℝ≥0) (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) {S : ℝ}
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    valuation_ordering_property (indicator_map q' v ρ₀ Y) S (2 * (r + ρ₀)) 0 := by
  intro X X' hX hX' τ g_nonzero_tau _ hτ
  obtain ⟨A, hA, h_mul_le_16⟩ := exists_independent_rename (∀ α, ZMod (q α)) (loc_of_pair hX.1 hX'.1)
  have h_analytic_2 : uniform_random_variable (shifted_pair X A) := indep_pair_iff_probabilistic_independence_bounds_3.mpr
    ⟨hX, hA, (h_mul_le_16.mono (independent_family_measure.indep_self A) (independent_family_measure.indep_left X X')).symm⟩
  have h_analytic_action_6 : uniform_random_variable (shifted_pair X' A) := indep_pair_iff_probabilistic_independence_bounds_3.mpr
    ⟨hX', hA, (h_mul_le_16.mono (independent_family_measure.indep_self A) (independent_family_measure.indep_right X X')).symm⟩
  have h_sum_elim_eq : ∀ Z : product_finite_type → ∀ α, ZMod (q' α),
      measurable_wrt (fun o => add_int_to_zmod (A o) (-apply_sieve_equidistribution v (lift (Z o)))) (shifted_pair A Z) := fun Z ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    simp only [h1, h2]
  have hloc : ∀ Z : product_finite_type → ∀ α, ZMod (q' α), Loc Z → Loc fun o => add_int_to_zmod (A o) (-apply_sieve_equidistribution v (lift (Z o))) :=
    fun Z one_point_weighted_sum_probabilistic_independence_bounds => locality_preserved_under_approximation (loc_of_pair hA.1 one_point_weighted_sum_probabilistic_independence_bounds) (h_sum_elim_eq Z)
  have hfix : ∀ Z : product_finite_type → ∀ α, ZMod (q' α), Loc Z →
      stabilizer_of_coloring (shifted_pair A Z) (Y.Y A ⊞₂ smoothed_measure ρ₀ fun o => add_int_to_zmod (A o) (-apply_sieve_equidistribution v (lift (Z o)))) := fun Z one_point_weighted_sum_probabilistic_independence_bounds =>
    weighted_triple_approximation.indep_add_mem (stabilizer_of_coloring.mono (Y.fix A hA) (independent_family_measure.indep_left A Z))
      (stabilizer_of_coloring.mono (smoothed_measure_is_local ρ₀ (hloc Z one_point_weighted_sum_probabilistic_independence_bounds)) (h_sum_elim_eq Z))
  rw [transformed_Y_eval_neg_shift v ρ₀ Y h_analytic_2, transformed_Y_eval_neg_shift v ρ₀ Y h_analytic_action_6,
    ← weighted_triple_approximation.projection_coincidence_under_independence h_mul_le_16 (independent_family_measure.indep_left X X') (hfix X hX.1),
    ← weighted_triple_approximation.projection_coincidence_under_independence h_mul_le_16 (independent_family_measure.indep_right X X') (hfix X' hX'.1)]
  have h_log_cubed_eq_2 : probability_x (fun o => add_int_to_zmod (A o) (-apply_sieve_equidistribution v (lift (X o))) ≠ add_int_to_zmod (A o) (-apply_sieve_equidistribution v (lift (X' o))))
      ≤ τ := (outer_measure_monotone_crt_zmod_function_equivalences fun o ho he => ho (by rw [he])).trans hτ
  have hd := dist_bound_via_smoothed_measure (w := w) ρ₀ (hloc X hX.1) (hloc X' hX'.1) g_nonzero_tau h_log_cubed_eq_2 hS
  calc _ ≤ _ := weighted_triple_approximation.conditional_expectation_is_contraction _ _ _
    _ ≤ _ := weighted_triple_approximation.add_left_lipschitz _ _ _
    _ ≤ 2 * ((r : ℝ) + ρ₀) * sqrt_three_tau_power_plus_tau_h τ S := hd
    _ = 0 + 2 * ((r : ℝ) + ρ₀) * sqrt_three_tau_power_plus_tau_h τ S := (zero_add _).symm

theorem transformed_Y_entropy_bound {S S₁ δ : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ δ) (v : option_int_type) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ S₁)
    {σ : ℝ} (hσ : 1 ≤ σ) (h_growth_2 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 2 ≤ S₁)
    (hD : D + (r + 2) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : shift_invariance_bounds Y R D o) :
    shift_invariance_bounds (indicator_map q' v ρ₀ Y) (R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 2)
      (D + (r + 2) * S₁ ^ 6 * Real.log S) (o + (2 * (r + ρ₀) + r + 3) * δ) := by
  have h0 : 0 ≤ S₁ ^ 6 * Real.log S :=
    mul_nonneg (pow_nonneg (by linarith [hr.h_height_lower_bound_2]) 6) (Real.log_nonneg (by linarith [hr.s_lower_bound_2]))
  have hpre := rational_approximation_lift.update_under_extension (q' := q') hr v ρ₀ hρ hσ h_growth_2 hH (by linarith) (by linarith) h
  refine predicate_monotone_upper_predicate_height_bounds (predicate_push_bound hr (by linarith) (by linarith) hpre) ?_ ?_ ?_
  · linarith [hr.delta_le_one_3]
  · linarith
  · linarith

theorem transform_does_not_increase_complexity (v : option_int_type) (ρ₀ : ℝ≥0) (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) :
    y_common_value (indicator_map q' v ρ₀ Y) ≤ y_common_value Y := by
  obtain ⟨X, -, -, hX, -⟩ := exists_power_r_divisors (∀ α, ZMod (q' α)) ∅
  obtain ⟨U, hU, hUX⟩ := exists_independent_rename (∀ α, ZMod (q α)) hX.1
  have h_x_le_u : uniform_random_variable (shifted_pair X U) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hX, hU, hUX.symm⟩
  have hA := independent_family_measure.pair_independent_snd (shifted_family_satisfies_condition_pos v h_x_le_u)
  rw [matrix_word_data.y_common_value_witness _ X hX, matrix_word_data.y_common_value_witness Y _ hA, transformed_Y_eval_pos_shift v ρ₀ Y h_x_le_u]
  have hQ : preserves_truncation X (smoothed_measure (w := w) ρ₀ U) = 0 := by
    rw [independent_averaging_eq_base hUX.symm (smoothed_measure_is_local ρ₀ hU.1)]
    have hm := field_lifting_and_implicit_function.norm_of_projection_le_self (A := w.A) (smoothed_measure ρ₀ U)
    rw [smoothed_measure_vanishes_at_origin ρ₀ hU.1, abs_zero] at hm
    exact normed_smul_metric_space.norm_eq_zero_iff_normed_cone_structure.mp (le_antisymm hm (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _))
  calc norm_from_origin (preserves_truncation X (Y.Y _ ⊞₂ smoothed_measure ρ₀ U)) = dist (preserves_truncation X (Y.Y _ ⊞₂ smoothed_measure ρ₀ U)) (preserves_truncation X (smoothed_measure ρ₀ U)) := by
        rw [hQ]; rfl
    _ ≤ dist (Y.Y _ ⊞₂ smoothed_measure ρ₀ U) (smoothed_measure ρ₀ U) := weighted_triple_approximation.conditional_expectation_is_contraction _ _ _
    _ = norm_from_origin (Y.Y _) := by rw [normed_smul_metric_space.op_commutativity, dist_comm, normed_smul_metric_space.dist_op_right]

end spectral_character_approximation.sieve_equidistribution
