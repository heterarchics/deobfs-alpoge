module

public import Proofs.pigeonhole_mod_lift
public import Proofs.tower_transform_y_functional
public import Proofs.norm_spectral_gap_bound
public import Proofs.shift_weight_algebra
public import Proofs.convolution_measurable_entropy
public import Proofs.kernel_equivariance_local

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.norm_triangle_and_projection_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem triangle_inequality_norm (x x' : w.A.M.F) : norm_from_origin x ≤ dist x x' + norm_from_origin x' := by
  rw [← zmod_equidistribution_main.crt_combining_and_approximation_framework.dist_zero_eq_norm_spectral_gap_y_bound x, ← zmod_equidistribution_main.crt_combining_and_approximation_framework.dist_zero_eq_norm_spectral_gap_y_bound x']
  exact dist_triangle _ _ _

theorem midpoint_norm_nonpos {Γ : Type} [Fintype Γ] (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    norm_from_origin (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant (1 / 2) ((1 / 2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X)) ≤ 0 := by
  have key := pairing_pattern_structure.shift_weight_algebra.split_shift_decomposition (w := w) (1 / 2) (1 / 2) (by norm_num) le_rfl
    (zero_2 : approximation_data_field_sieve_construction w Γ) X hX
  have e1 : (scale_tower (1 / 2) (perturbed_element_construction (1 / 2) id (zero_2 : approximation_data_field_sieve_construction w Γ))).Y X =
      step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant (1 / 2) ((1 / 2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) := by
    show step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant (1 / 2) ((0 : w.A.M.F) ⊞₂ (1 / 2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o)) = _
    rw [entropy_decomposition_determinant.normed_smul_metric_space.midpoint_zero_left]
    rfl
  have e2 : norm_from_origin ((perturbed_element_construction (1 / 2 - 1 / 2) id (zero_2 : approximation_data_field_sieve_construction w Γ)).Y X) ≤ 0 := by
    show norm_from_origin ((0 : w.A.M.F) ⊞₂ (1 / 2 - 1 / 2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o)) ≤ 0
    rw [entropy_decomposition_determinant.normed_smul_metric_space.midpoint_zero_left, tsub_self, norm_smul_nnreal]
    simp
  rw [e1] at key
  have h3 := triangle_inequality_norm (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant (1 / 2) ((1 / 2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X))
    ((perturbed_element_construction (1 / 2 - 1 / 2) id (zero_2 : approximation_data_field_sieve_construction w Γ)).Y X)
  linarith

theorem projection_norm_nonpos (V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : uniform_random_variable V) :
    norm_from_origin ((zmod_equidistribution_main.lift_to_product_zmod (1 / 2) q' (zero_2 : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))).Y V) ≤ 0 := by
  have hP : uniform_random_variable (shifted_pair (fun o => (V o).1) (fun o => (V o).2)) := hV
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, hX', hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hP
  set u : w.A.M.F := (1 / 2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2) with hu
  have hfix : stabilizer_of_coloring (fun o => (V o).2) u := by
    have h := perturbed_fixes_X (1 / 2) id (zero_2 : approximation_data_field_sieve_construction w (∀ α, ZMod (q' α))) (fun o => (V o).2) hX'
    simpa only [zero_2, entropy_decomposition_determinant.normed_smul_metric_space.midpoint_zero_left, id] using h
  have h_sieve_weight_2 : u.step_mean = 0 := by
    have h := perturbed_mean_is_zero (1 / 2) id (zero_2 : approximation_data_field_sieve_construction w (∀ α, ZMod (q' α))) (fun o => (V o).2) hX'
    simpa only [zero_2, entropy_decomposition_determinant.normed_smul_metric_space.midpoint_zero_left, id] using h
  have hinj : Function.Injective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (a.1, a.2) :=
    fun a b h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have h_norm_bound_13 : (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime (1 / 2) q' (zero_2 : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))))).Y V =
      (0 : w.A.M.F) ⊞₂ u :=
    transform_Y_invariant_under_indep_decomp 2 hinj _ V hV hI (zmod_equidistribution_main.independence_norm_misc.holds_for_zero_good_regime_eventual_bounds _) hfix zero_mean_is_zero h_sieve_weight_2 rfl
  have h_k_g_snd : (zmod_equidistribution_main.lift_to_product_zmod (1 / 2) q' (zero_2 : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))).Y V =
      step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant (1 / 2) ((1 / 2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1) ⊞₂ u) := by
    show step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant (1 / 2) ((single_step 2 Prod.fst Prod.snd
      (product_structure_q_qprime (1 / 2) q' (zero_2 : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))))).Y V ⊞₂
        (1 / 2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).1) = _
    rw [h_norm_bound_13, entropy_decomposition_determinant.normed_smul_metric_space.midpoint_zero_left, entropy_decomposition_determinant.normed_smul_metric_space.op_commutativity]
  rw [h_k_g_snd, flow_shift_identity one_point_weighted_sum_probabilistic_independence_bounds hI hfix le_rfl, tsub_self]
  refine (zmod_equidistribution_main.independence_norm_misc.norm_subadditive_norm_group_action_properties _ _).trans ?_
  rw [norm_smul_nnreal]
  have := midpoint_norm_nonpos (w := w) (fun o => (V o).2) hX'
  simp only [NNReal.coe_zero, zero_mul, zero_add]
  exact this

theorem projection_norm_leq_original (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) : y_common_value (zmod_equidistribution_main.lift_to_product_zmod (1 / 2) q' y) ≤ y_common_value y := by
  by_cases hex : ∃ V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)), uniform_random_variable V
  · obtain ⟨V, hV⟩ := hex
    have hN : corner_distance_structure y (zero_2 : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (y_common_value y) := by
      intro X hX
      change dist (y.Y X) 0 ≤ y_common_value y
      rw [zmod_equidistribution_main.crt_combining_and_approximation_framework.dist_zero_eq_norm_spectral_gap_y_bound, y_common_value_witness y X hX]
    have hS := zmod_equidistribution_main.corner_distance_structure.lift_to_product_zmod (1 / 2) (q' := q') hN V hV
    rw [y_common_value_witness _ V hV]
    have h1 := triangle_inequality_norm ((zmod_equidistribution_main.lift_to_product_zmod (1 / 2) q' y).Y V)
      ((zmod_equidistribution_main.lift_to_product_zmod (1 / 2) q' (zero_2 : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))).Y V)
    have h2 := projection_norm_nonpos (w := w) (q := q) (q' := q') V hV
    linarith
  · have h0 : y_common_value (zmod_equidistribution_main.lift_to_product_zmod (1 / 2) q' y) = 0 := by
      unfold y_common_value
      rw [dif_neg hex]
    have h1 : 0 ≤ y_common_value y := by
      unfold y_common_value
      split_ifs
      · exact norm_nonneg_normed_cone_structure_3 _
      · exact le_rfl
    rw [h0]
    exact h1

end spectral_character_approximation.sieve_construction_estimates.norm_triangle_and_projection_bounds
