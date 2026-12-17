module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.tower_transform_y_functional
public import Proofs.approximation_transfer_2
public import Proofs.y_map_distance_bound
public import Proofs.composed_map_dist_bound
public import Proofs.power_growth_independence
public import Proofs.isometry_distance_bounds_2
public import Proofs.quadratic_form_distance_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

namespace pairwise_distinct_projections

theorem pairwise_add_compose {Θ R : Type} [Fintype Θ] [AddGroup Θ] [Fintype R] (h : R → Θ) {Y : product_finite_type → Θ × R}
    (hY : uniform_random_variable Y) : uniform_random_variable fun o => (Y o).1 + h (Y o).2 := by
  have hp : uniform_random_variable (shifted_pair (fun o => (Y o).1) (fun o => (Y o).2)) := hY
  have := (Indep.rel_update (indep_fst hp) (indep_pair_iff_probabilistic_independence_bounds_3.1 hp).2.2 fun c => Equiv.addRight (h c)).1
  simpa using this

theorem pairwise_snd {Θ R : Type} [Fintype Θ] [Fintype R] {Y : product_finite_type → Θ × R} (hY : uniform_random_variable Y) :
    uniform_random_variable fun o => (Y o).2 :=
  pair_independent_snd (E := fun o => (Y o).1) (E' := fun o => (Y o).2) hY

theorem pairwise_fst {Θ R : Type} [Fintype Θ] [Fintype R] {Y : product_finite_type → Θ × R} (hY : uniform_random_variable Y) :
    uniform_random_variable fun o => (Y o).1 :=
  indep_fst (E := fun o => (Y o).1) (E' := fun o => (Y o).2) hY

end pairwise_distinct_projections

theorem zmod_convolution_distance_bound {g : ℕ → ℝ → ℝ≥0} (h_sum_le_tower : ∀ m μ, a m μ ≤ g m μ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : sieve_condition sc) (torsion_character_quotient_representation : w.field_sieve_data sc Q a) (analytic_tangent_kernel_series : w.field_sieve_data sc Q g)
    {Q' : ℕ} [NeZero Q'] (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (log_q_bound_6 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (approx_cond_one_pt : w.field_sieve_data sc Q' a) {ζ : structure_with_cell_distance_bound w sc q a}
    (hζ : approximation_structure_zmod_equidistribution_main ζ) {B : product_finite_type → ZMod Q} {X : product_finite_type → ZMod q} (hBX : uniform_random_variable fun o => (B o, X o)) :
    dist (ζ.Y X ⊞₂ analytic_tangent_kernel_series.Y B) (torsion_character_quotient_representation.Y (fun o => B o + ((X o).val : ZMod Q)) ⊞₂ analytic_tangent_kernel_series.Y B) ≤ sieve_decay_power sc 1 := by
  classical
  have cast_expansion_eq : (8 : ℝ) ^ 24 ≤ sc.T :=
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (8 : ℝ) ≤ 10) 24).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 24 ≤ 5000))).trans hT.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) cast_expansion_eq
  have valuation_subring_integral : 0 < sc.T := by linarith only [analytic_approx]
  obtain ⟨W, h_unique_2, h_surj_4⟩ := exists_independent_rename (ZMod Q') hBX.1
  have h_trace_mem : uniform_random_variable fun o => (W o, (B o, X o)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_unique_2, hBX, h_surj_4⟩
  have block_determinant_construction : ∀ Y : product_finite_type → ZMod Q' × (ZMod Q × ZMod q), uniform_random_variable Y →
      uniform_random_variable fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') + (((Y o).2.1).val : ZMod Q') := by
    intro Y hY
    have h := pairwise_distinct_projections.pairwise_add_compose (fun r : ZMod Q × ZMod q => ((r.2.val : ZMod Q') + (r.1.val : ZMod Q'))) hY
    simpa only [add_assoc] using h
  have uH : ∀ Y : product_finite_type → ZMod Q' × (ZMod Q × ZMod q), uniform_random_variable Y →
      uniform_random_variable fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') := fun Y hY =>
    pairwise_distinct_projections.pairwise_add_compose (fun r : ZMod Q × ZMod q => (r.2.val : ZMod Q')) hY
  have h_proper_action_17 : ∀ Y : product_finite_type → ZMod Q' × (ZMod Q × ZMod q), uniform_random_variable Y →
      uniform_random_variable fun o => (Y o).2.1 + (((Y o).2.2).val : ZMod Q) := fun Y hY =>
    pairwise_distinct_projections.pairwise_add_compose (fun x : ZMod q => (x.val : ZMod Q)) (pairwise_distinct_projections.pairwise_snd hY)
  have mem_g_inr : ∀ Y : product_finite_type → ZMod Q' × (ZMod Q × ZMod q), uniform_random_variable Y → uniform_random_variable fun o => (Y o).2.1 := fun Y hY =>
    pairwise_distinct_projections.pairwise_fst (pairwise_distinct_projections.pairwise_snd hY)
  have twisted_action : ∀ Y : product_finite_type → ZMod Q' × (ZMod Q × ZMod q), uniform_random_variable Y → uniform_random_variable fun o => (Y o).2.2 := fun Y hY =>
    pairwise_distinct_projections.pairwise_snd (pairwise_distinct_projections.pairwise_snd hY)
  let product_term_definition : approximation_data_field_sieve_construction w (ZMod Q' × (ZMod Q × ZMod q)) := approx_cond_one_pt.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.preimage_2
    (fun y => y.1 + ((y.2.2).val : ZMod Q') + ((y.2.1).val : ZMod Q')) block_determinant_construction
  let H1 : approximation_data_field_sieve_construction w (ZMod Q' × (ZMod Q × ZMod q)) := approx_cond_one_pt.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.preimage_2
    (fun y => y.1 + ((y.2.2).val : ZMod Q')) uH
  let good_tuple_reindex : approximation_data_field_sieve_construction w (ZMod Q' × (ZMod Q × ZMod q)) := torsion_character_quotient_representation.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.preimage_2
    (fun y => y.2.1 + ((y.2.2).val : ZMod Q)) h_proper_action_17
  let wronskian_valuation_bounds : approximation_data_field_sieve_construction w (ZMod Q' × (ZMod Q × ZMod q)) := analytic_tangent_kernel_series.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.preimage_2 (fun y => y.2.1) mem_g_inr
  let quotient_eval_jacobian_determinant : approximation_data_field_sieve_construction w (ZMod Q' × (ZMod Q × ZMod q)) := ζ.toapproximation_data_field_sieve_construction.preimage_2 (fun y => y.2.2) twisted_action
  have h_norm_bound_13 : ∀ (ρ : ℝ≥0) (y : approximation_data_field_sieve_construction w (ZMod Q' × (ZMod Q × ZMod q)))
      (Y : product_finite_type → ZMod Q' × (ZMod Q × ZMod q)),
      uniform_random_variable Y → stabilizer_of_coloring (fun o => (Y o).2) (y.Y Y) → (single_step ρ Prod.fst Prod.snd y).Y Y = y.Y Y := by
    intro ρ y Y hY hfix
    have hp : uniform_random_variable (shifted_pair (fun o => (Y o).1) (fun o => (Y o).2)) := hY
    exact transform_Y_invariant_under_indep_decomp ρ (fun u v h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) y Y hY
      (indep_pair_iff_probabilistic_independence_bounds_3.1 hp).2.2 (zero_fixes_every_X _) hfix zero_mean_is_zero (y.mean Y hY) (midpoint_zero_left _).symm
  have stabilizer_fixed_pt_7 : ∀ Y : product_finite_type → ZMod Q' × (ZMod Q × ZMod q), uniform_random_variable Y → stabilizer_of_coloring (fun o => (Y o).2) (good_tuple_reindex.Y Y) :=
    fun Y hY => stabilizer_of_coloring.mono (torsion_character_quotient_representation.fix _ (h_proper_action_17 Y hY)) (loc_composed_measurable _ (fun r : ZMod Q × ZMod q => r.1 + (r.2.val : ZMod Q)))
  have h_stabilizer_fixed_pt_11 : ∀ Y : product_finite_type → ZMod Q' × (ZMod Q × ZMod q), uniform_random_variable Y → stabilizer_of_coloring (fun o => (Y o).2) (wronskian_valuation_bounds.Y Y) :=
    fun Y hY => stabilizer_of_coloring.mono (analytic_tangent_kernel_series.fix _ (mem_g_inr Y hY)) (loc_composed_measurable _ (fun r : ZMod Q × ZMod q => r.1))
  have h_stabilizer_fixed_pt_13 : ∀ Y : product_finite_type → ZMod Q' × (ZMod Q × ZMod q), uniform_random_variable Y → stabilizer_of_coloring (fun o => (Y o).2) (quotient_eval_jacobian_determinant.Y Y) :=
    fun Y hY => stabilizer_of_coloring.mono (ζ.fix _ (twisted_action Y hY)) (loc_composed_measurable _ (fun r : ZMod Q × ZMod q => r.2))
  have h_mul_le_26 : (2 : ℝ) ≤ √sc.T := (Real.le_sqrt (by norm_num) valuation_subring_integral.le).2 (by nlinarith only [cast_expansion_eq])
  have log_q_le_half_t : Real.log Q' ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    nlinarith only [log_q_bound_6, h1, h_mul_le_26, Real.mul_self_sqrt valuation_subring_integral.le]
  have h_q_le_q_4 : (q : ℝ) * sc.T ^ 10 ≤ Q' :=
    hQ.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ analytic_approx)) hQ')
  have hA1 : corner_distance_structure (perturbed_element_construction 1 Prod.fst product_term_definition) (perturbed_element_construction 1 Prod.fst good_tuple_reindex) (2 / sc.T) := by
    intro Y hY
    have h := distance_bounds_composed_maps.y_map_distance_two_over_T hQ hQ' log_q_bound_6 hT torsion_character_quotient_representation approx_cond_one_pt (W := fun o => (Y o).1)
      (B := fun o => (Y o).2.1) (X := fun o => (Y o).2.2) hY
    show dist (product_term_definition.Y Y ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (Y o).1)
      (good_tuple_reindex.Y Y ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (Y o).1) ≤ 2 / sc.T
    rw [one_smul]
    exact h
  have hN1 : corner_distance_structure (single_step 1 Prod.fst Prod.snd product_term_definition) good_tuple_reindex (2 / sc.T) := by
    intro Y hY
    have h := corner_distance_structure.scale_tower 1 (corner_distance_structure.perturbed_element_construction 1 Prod.snd hA1) Y hY
    rw [← h_norm_bound_13 1 good_tuple_reindex Y hY (stabilizer_fixed_pt_7 Y hY)]
    exact h
  have hN2 : corner_distance_structure (single_step 1 Prod.fst Prod.snd wronskian_valuation_bounds) wronskian_valuation_bounds (2 / sc.T) := by
    intro Y hY
    rw [h_norm_bound_13 1 wronskian_valuation_bounds Y hY (h_stabilizer_fixed_pt_11 Y hY), dist_self]
    positivity
  have coeff_map_2 : corner_distance_structure (perturbed_element_construction 1 Prod.fst H1) (perturbed_element_construction 1 Prod.fst quotient_eval_jacobian_determinant) (1 / sc.T) := by
    intro Y hY
    have hp : uniform_random_variable (shifted_pair (fun o => (Y o).1) (fun o => (Y o).2)) := hY
    have w_subset_x : uniform_random_variable fun o => ((Y o).1, (Y o).2.2) :=
      indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨pairwise_distinct_projections.pairwise_fst hY, twisted_action Y hY, Indep.mono (indep_pair_iff_probabilistic_independence_bounds_3.1 hp).2.2 (indep_self _)
        (loc_composed_measurable _ (fun r : ZMod Q × ZMod q => r.2))⟩
    have h := ζ.cell Q' h_q_le_q_4 log_q_le_half_t approx_cond_one_pt (fun o => (Y o).1) (fun o => (Y o).2.2) w_subset_x
    have h_approx_cond_14 : shift_label (fun o => (Y o).1) (lift_vec_to_O fun o => (Y o).2.2) = fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') := by
      funext o
      simp [shift_label, lift_vec_to_O]
    rw [h_approx_cond_14] at h
    show dist (H1.Y Y ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (Y o).1)
      (quotient_eval_jacobian_determinant.Y Y ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (Y o).1) ≤ 1 / sc.T
    rw [one_smul]
    exact h
  have h_scaled_bound_8 : corner_distance_structure (single_step 1 Prod.fst Prod.snd H1) quotient_eval_jacobian_determinant (2 / sc.T) := by
    intro Y hY
    have h := corner_distance_structure.scale_tower 1 (corner_distance_structure.perturbed_element_construction 1 Prod.snd coeff_map_2) Y hY
    rw [← h_norm_bound_13 1 quotient_eval_jacobian_determinant Y hY (h_stabilizer_fixed_pt_13 Y hY)]
    exact h.trans (div_le_div_of_nonneg_right (by norm_num) valuation_subring_integral.le)
  have ideal_power_membership_2 : corner_distance_structure (add product_term_definition wronskian_valuation_bounds) (add H1 wronskian_valuation_bounds) (100 / sc.T) := fun Y hY =>
    distance_bounds_composed_maps.dist_bound_triple_composed_map h_sum_le_tower hQ' hT approx_cond_one_pt analytic_tangent_kernel_series (W := fun o => (Y o).1) (B := fun o => (Y o).2.1)
      (X := fun o => (Y o).2.2) hY
  have hM1 := distance_bounds_composed_maps.add_approx_triangle_ineq (y₁ := product_term_definition) (y₂ := wronskian_valuation_bounds) (tensor_compat_var := good_tuple_reindex) (y₂' := wronskian_valuation_bounds)
    (ε := 2 / sc.T) (s := sc.T ^ (-(3 / 4 : ℝ))) (by positivity) (by positivity) hN1 hN2 h_trace_mem
    (distance_bounds_composed_maps.dist_bound_with_modular_construction h_sum_le_tower hQ pair_second_component hT torsion_character_quotient_representation analytic_tangent_kernel_series hQ' log_q_bound_6 approx_cond_one_pt hζ h_trace_mem)
  have hM2 := distance_bounds_composed_maps.add_approx_triangle_ineq (y₁ := H1) (y₂ := wronskian_valuation_bounds) (tensor_compat_var := quotient_eval_jacobian_determinant) (y₂' := wronskian_valuation_bounds)
    (ε := 2 / sc.T) (s := sc.T ^ (-(3 / 4 : ℝ))) (by positivity) (by positivity) h_scaled_bound_8 hN2 h_trace_mem
    (distance_bounds_composed_maps.dist_bound_via_zeta h_q_le_q_4 log_q_bound_6 hT analytic_tangent_kernel_series approx_cond_one_pt hζ h_trace_mem)
  have hS := corner_distance_structure.single_step 2 Prod.fst Prod.snd ideal_power_membership_2 _ h_trace_mem
  have h_norm_sq_bound_2 : norm_from_origin (good_tuple_reindex.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    distance_bounds_composed_maps.quadratic_form_bound_distance_bounds_composed_maps hT torsion_character_quotient_representation (h_proper_action_17 _ h_trace_mem)
  have norm_squared_bound : norm_from_origin (wronskian_valuation_bounds.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    distance_bounds_composed_maps.quadratic_form_bound_distance_bounds_composed_maps hT analytic_tangent_kernel_series (mem_g_inr _ h_trace_mem)
  have h_norm_eq_2 : norm_from_origin (quotient_eval_jacobian_determinant.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    distance_bounds_composed_maps.quadratic_form_bound_zeta hT torsion_character_quotient_representation hζ (twisted_action _ h_trace_mem)
  have hdn : ∀ x y : w.A.M.F, dist x y ^ 2 ≤ 2 * (norm_from_origin x ^ 2 + norm_from_origin y ^ 2) := by
    intro x y
    have h1 := dist_triangle x 0 y
    have h2 : dist (0 : w.A.M.F) y = norm_from_origin y := dist_comm _ _
    have h0 : dist x 0 = norm_from_origin x := rfl
    have hx : 0 ≤ norm_from_origin x := dist_nonneg
    have hy : 0 ≤ norm_from_origin y := dist_nonneg
    have hd : 0 ≤ dist x y := dist_nonneg
    nlinarith [sq_nonneg (norm_from_origin x - norm_from_origin y)]
  set N : ℝ := sc.T ^ (1 / 1000 : ℝ) with card_def_x
  set u : ℝ := sc.T ^ (-(1 / 24 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos valuation_subring_integral _
  have power_in_span : ∀ k : ℕ, u ^ k = sc.T ^ (-(1 / 24 : ℝ) * k) := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
  have h_u_pow_24 : u ^ 24 = sc.T⁻¹ := by rw [power_in_span]; norm_num; exact Real.rpow_neg_one _
  have h_u_pow_eq : u ^ 18 = sc.T ^ (-(3 / 4 : ℝ)) := by rw [power_in_span]; norm_num
  have h_succ_bound : u ^ 8 = sieve_decay_power sc 1 := by rw [power_in_span, sieve_decay_power, pow_one]; norm_num
  have hN1 : 1 ≤ N := Real.one_le_rpow analytic_approx (by norm_num)
  have h_nu_in_lattice : N * u ≤ 1 := by
    rw [card_def_x, hu, ← Real.rpow_add valuation_subring_integral]
    exact Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have h_u_le_eighth : u ≤ 1 / 8 := by
    by_contra h
    push_neg at h
    have h1 := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (24 : ℕ) ≠ 0)
    rw [h_u_pow_24] at h1
    have h2 : sc.T⁻¹ ≤ ((8 : ℝ) ^ 24)⁻¹ := inv_anti₀ (by positivity) cast_expansion_eq
    have h3 : ((1 : ℝ) / 8) ^ 24 = ((8 : ℝ) ^ 24)⁻¹ := by norm_num
    linarith only [h1, h2, h3]
  have hε : 2 / sc.T = 2 * u ^ 24 := by rw [h_u_pow_24, div_eq_mul_inv]
  have h_u_le_pow5 : u ^ 5 ≤ 1 / 24 := (pow_le_pow_left₀ hu0.le h_u_le_eighth 5).trans (by norm_num)
  have u_pow_bound : u ^ 30 ≤ 1 / 16 := (pow_le_pow_left₀ hu0.le h_u_le_eighth 30).trans (by norm_num)
  have h_u_ge_sixteen : u ^ 16 ≤ 1 / 200 := (pow_le_pow_left₀ hu0.le h_u_le_eighth 16).trans (by norm_num)
  have h_pow_le_n_3 : u ^ 18 ≤ N := le_trans (pow_le_one₀ hu0.le (h_u_le_eighth.trans (by norm_num))) hN1
  have key : ∀ d D : ℝ, 0 ≤ d → D ^ 2 ≤ 8 * N →
      d ^ 2 ≤ sc.T ^ (-(3 / 4 : ℝ)) + 4 * (2 / sc.T) * √(D ^ 2 + sc.T ^ (-(3 / 4 : ℝ))) + 4 * (2 / sc.T) ^ 2 →
      d ≤ 2 * u ^ 9 := by
    intro d D hd hD h
    rw [← h_u_pow_eq, hε] at h
    have hsq : √(D ^ 2 + u ^ 18) ≤ 3 * N := by
      calc √(D ^ 2 + u ^ 18) ≤ √((3 * N) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hD, h_pow_le_n_3, hN1])
        _ = 3 * N := Real.sqrt_sq (by positivity)
    have e1 : 4 * (2 * u ^ 24) * √(D ^ 2 + u ^ 18) ≤ u ^ 18 := by
      calc 4 * (2 * u ^ 24) * √(D ^ 2 + u ^ 18) ≤ 4 * (2 * u ^ 24) * (3 * N) := by gcongr
        _ = 24 * u ^ 5 * u ^ 18 * (N * u) := by ring
        _ ≤ 24 * (1 / 24) * u ^ 18 * 1 := by gcongr
        _ = u ^ 18 := by ring
    have e2 : 4 * (2 * u ^ 24) ^ 2 ≤ u ^ 18 := by
      calc 4 * (2 * u ^ 24) ^ 2 = 16 * u ^ 30 * u ^ 18 := by ring
        _ ≤ 16 * (1 / 16) * u ^ 18 := by gcongr
        _ = u ^ 18 := by ring
    have h3 : d ^ 2 ≤ (2 * u ^ 9) ^ 2 := by nlinarith only [h, e1, e2, pow_pos hu0 18]
    exact (pow_le_pow_iff_left₀ hd (by positivity) two_ne_zero).1 h3
  have hD1 : dist (good_tuple_reindex.Y fun o => (W o, (B o, X o))) (wronskian_valuation_bounds.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 8 * N := by
    have := hdn (good_tuple_reindex.Y fun o => (W o, (B o, X o))) (wronskian_valuation_bounds.Y fun o => (W o, (B o, X o)))
    linarith only [this, h_norm_sq_bound_2, norm_squared_bound]
  have local_cont_diff_congruence_2 : dist (quotient_eval_jacobian_determinant.Y fun o => (W o, (B o, X o))) (wronskian_valuation_bounds.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 8 * N := by
    have := hdn (quotient_eval_jacobian_determinant.Y fun o => (W o, (B o, X o))) (wronskian_valuation_bounds.Y fun o => (W o, (B o, X o)))
    linarith only [this, h_norm_eq_2, norm_squared_bound]
  have ceiling_quotient_formula := key _ _ dist_nonneg hD1 hM1
  have degree_formula_local_embedding_approximation := key _ _ dist_nonneg local_cont_diff_congruence_2 hM2
  change dist ((add quotient_eval_jacobian_determinant wronskian_valuation_bounds).Y fun o => (W o, (B o, X o))) ((add good_tuple_reindex wronskian_valuation_bounds).Y fun o => (W o, (B o, X o))) ≤ sieve_decay_power sc 1
  rw [← h_succ_bound]
  have hS' : dist ((single_step 2 Prod.fst Prod.snd (add H1 wronskian_valuation_bounds)).Y fun o => (W o, (B o, X o)))
      ((single_step 2 Prod.fst Prod.snd (add product_term_definition wronskian_valuation_bounds)).Y fun o => (W o, (B o, X o))) ≤ 100 * u ^ 24 := by
    rw [dist_comm, h_u_pow_24, ← div_eq_mul_inv]
    exact hS
  have action_intertwines_real := degree_formula_local_embedding_approximation
  rw [dist_comm] at action_intertwines_real
  calc _ ≤ _ := dist_triangle4 _ ((single_step 2 Prod.fst Prod.snd (add H1 wronskian_valuation_bounds)).Y fun o => (W o, (B o, X o)))
        ((single_step 2 Prod.fst Prod.snd (add product_term_definition wronskian_valuation_bounds)).Y fun o => (W o, (B o, X o))) _
    _ ≤ 2 * u ^ 9 + 100 * u ^ 24 + 2 * u ^ 9 := by gcongr
    _ = u ^ 8 * (4 * u + 100 * u ^ 16) := by ring
    _ ≤ u ^ 8 * 1 := by
        gcongr
        nlinarith only [h_u_le_eighth, h_u_ge_sixteen]
    _ = u ^ 8 := by ring

end spectral_character_approximation.zmod_equidistribution_main
