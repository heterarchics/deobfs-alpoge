import Proofs.convolution_indicators

section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction.main_sieve_estimate
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds probabilistic_independence_bounds.modular_pair_constructions
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l η' l' : ℝ} {D : dense_data_structure W} {G : modular_function_space W j}

class measurable_set_class where
  S : Set ℝ
  lp_element_measurable : MeasurableSet S
variable [K : measurable_set_class]
def teichmuller_product (η l : ℝ) : ℝ → ℝ≥0 := K.S.indicator (probabilistic_independence_bounds.teichmuller_product η l)
theorem indicator_identity (η l : ℝ) : measurable_bdd_above_condition p (teichmuller_product η l) := (probabilistic_independence_bounds.indicator_identity η l).admissible_indicator K.lp_element_measurable
section section_name_11
variable {modular_pair_construction h_pair_function : ℝ → ℝ≥0}
theorem indicator_function_difference_identity (hb : pair_function_structure p η' l' modular_pair_construction h_pair_function) (h' : probabilistic_independence_bounds.sieve_parameter_conditions p η' l')
    (i : ℕ) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    piecewise_gamma_weight η l j (main_comparison p l') (K.S.indicator modular_pair_construction) i μ - scaled_width_nnreal η' l' =
        piecewise_gamma_weight η l j (upper_endpoint_nnreal η' l') (teichmuller_product η' l') i μ ∧
      piecewise_gamma_weight η l j (main_comparison p l') (K.S.indicator h_pair_function) i μ - scaled_width_nnreal η' l' =
          piecewise_gamma_weight η l j (upper_endpoint_nnreal η' l') 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have plus : K.S.indicator modular_pair_construction μ - scaled_width_nnreal η' l' = teichmuller_product η' l' μ := by
    by_cases hS : μ ∈ K.S <;> simp [teichmuller_product, hS, v₂]
  have minus : K.S.indicator h_pair_function μ - scaled_width_nnreal η' l' = 0 := by
    by_cases hS : μ ∈ K.S <;> simp [hS, tsub_eq_zero_of_le v₁]
  rw [decomposition_modular_pair_constructions_2 h']
  by_cases hw : μ ∈ shift_join η l
  · rcases lt_trichotomy i j with lt | rfl | gt
    · simp [piecewise_gamma_weight, interval_indicator_probabilistic_independence_bounds_2, ite_apply, hw, lt, lt.ne]
    · simp [piecewise_gamma_weight, interval_indicator_probabilistic_independence_bounds_2, ite_apply, hw, plus, minus]
    · simp [piecewise_gamma_weight, interval_indicator_probabilistic_independence_bounds_2, ite_apply, hw, gt.ne', gt.not_gt]
  · by_cases i₀ : i = 0 <;> simp [piecewise_gamma_weight, interval_indicator_probabilistic_independence_bounds_2, ite_apply, hw, i₀, plus, minus]
theorem indicator_product_identity_modular_pair_constructions (hb : pair_function_structure p η' l' modular_pair_construction h_pair_function) (h' : probabilistic_independence_bounds.sieve_parameter_conditions p η' l') {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (K.S.indicator modular_pair_construction μ * teichmuller_product η' l' μ : ℝ) =
        teichmuller_product η' l' μ * teichmuller_product η' l' μ + scaled_width_nnreal η' l' * teichmuller_product η' l' μ := by
  by_cases hS : μ ∈ K.S
  · simpa [teichmuller_product, hS] using hb.indicator_product_identity_modular_pair_constructions h' (Set.subset_univ _) hμ
  · simp [teichmuller_product, hS]
end section_name_11

def operator_T_N_F_good_function_structure (O : valuation_lift_structure D η l G) (η' l' : ℝ) (a b : finsupp_zmod_p_pow p j) : O.T.N.F :=
  upper_endpoint_nnreal η' l' • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (teichmuller_product η' l') (reduce_mod_p_probabilistic_independence_bounds_2 a)
def W_M_F_construction_good_function_structure (D : dense_data_structure W) (η l : ℝ) (j : ℕ) (η' l' : ℝ) : W.M.F :=
  sup_value D η l j (upper_endpoint_nnreal η' l') (teichmuller_product η' l') (modular_function_lifted_from_index p j 0) ⊞₂ sup_value D η l j (upper_endpoint_nnreal η' l') 0 (modular_function_lifted_from_index p j 1)

variable [W.IsDense] (O : valuation_lift_structure D η l G) (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG
theorem squared_norm_T_N_F : norm_from_origin (operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)) ^ 2 =
    upper_endpoint_nnreal η' l' ^ 2 * (2 * (j * eval_option_pl_u η)) + ∫ μ, (teichmuller_product η' l' μ * teichmuller_product η' l' μ : ℝ) ∂inverse_density_measure p := by
  rw [operator_T_N_F_good_function_structure, norm_add_sq_x, norm_smul_normed_cone_structure, mul_pow, G_prime_zero_one_norm_squared O h hG, ← dist_self_eq_norm_sq (O.Z.F _ _),
    O.Z.f_f_invariant_under_relation (indicator_identity η' l') (indicator_identity η' l') (nonzero_on_basis 0), O.C_measure_equals h hG, bregman_smul_left,
    ((Z_of_G_prime_sum O h hG (nonzero_on_basis 0) (nonzero_on_basis 1)).invariant_extends_to_all_levels (indicator_identity η' l')).1 _ (nonzero_on_basis 0)]
  ring
omit hG in
theorem squared_norm_W_M_F : norm_from_origin (W_M_F_construction_good_function_structure D η l j η' l') ^ 2 =
    upper_endpoint_nnreal η' l' ^ 2 * (2 * (j * eval_option_pl_u η)) + ∫ μ, (teichmuller_product η' l' μ * teichmuller_product η' l' μ : ℝ) ∂inverse_density_measure p := by
  have zero : measurable_bdd_above_condition p 0 := measurable_bdd_above_condition.const 0
  rw [← dist_self_eq_norm_sq, W_M_F_construction_good_function_structure, sup_value, sup_value, (multi_convolution_additive_decomposition D (trunc_preserves_property_p (indicator_identity η' l')) (trunc_preserves_property_p zero)
    (trunc_preserves_property_p (indicator_identity η' l')) (trunc_preserves_property_p zero) (pair_relation_modular_pair_constructions zero_ne_one).bool_generator).2,
        ← sup_value, ← sup_value,
    bilinear_form_formula_probabilistic_independence_bounds_2 h (indicator_identity η' l') (indicator_identity η' l') (singleton_relation 0).bool_generator,
        bilinear_form_formula_probabilistic_independence_bounds_2 h zero zero (singleton_relation 1).bool_generator]
  simp
  ring

variable {O} (h' : probabilistic_independence_bounds.sieve_parameter_conditions p η' l') {modular_pair_construction h_pair_function : ℝ → ℝ≥0} {u : W.M.F}
include h'
theorem preservation_under_iteration (hu : eventually_approximation_probabilistic_independence_bounds G 1 (finsupp_sum_single {0, 1} (main_comparison p l')) u) (i : ℕ) :
    eventually_approximation_probabilistic_independence_bounds G 1 (finsupp_sum_single {0, 1} (upper_endpoint_nnreal η' l')) (shifted_indicator_add j (scaled_width_nnreal η' l') u i) := by
  refine predicate_invariant_under_equiv_modular_pair_constructions h hG (eval_eq_at_one_on_two_element_set i) ?_
  have e : finsupp_sum_single {0, 1} (upper_endpoint_nnreal η' l') = finsupp_sum_single {0, 1} (main_comparison p l') +
      (scaled_width_nnreal η' l' : ℝ) • (Finsupp.single 0 (-1) + Finsupp.single 1 (-1)) := by
    rw [finsupp_sum_pair_split zero_ne_one, finsupp_sum_pair_split zero_ne_one, decomposition_modular_pair_constructions_2 h', smul_add, add_add_add_comm]
    simp
  rw [e]
  exact (predicate_invariant_under_equiv_modular_pair_constructions h hG (eval_eq_at_one_on_two_element_set i).symm hu).box h hG ((relation_holds_for_shifted_index h hG i).smul h hG (scaled_width_nnreal η' l'))

theorem quadratic_integral_bound (hb : pair_function_structure p η' l' modular_pair_construction h_pair_function)
    (hu : step_function_structure_matrix_step_filtration_foundations O (main_comparison p l') (K.S.indicator modular_pair_construction) (K.S.indicator h_pair_function) u) (i : ℕ) :
    norm_from_origin (operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)) ^ 2 ≤
                     inner_product_form (O.full_step_window_sub (shifted_indicator_add j (scaled_width_nnreal η' l') u i)) (operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)) := by
  have hψ := indicator_identity (p := p) η' l'
  have g₀ := pair_relation_modular_pair_constructions (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 g₀.bool_generator
  have eval_with_bound := Z_of_G_prime_sum O h hG (nonzero_on_basis 0) (nonzero_on_basis 1)
  set V := O.G' (single_finsupp_probabilistic_independence_bounds 0) ⊞₂ O.G' (single_finsupp_probabilistic_independence_bounds 1) with hV
  set ψ := O.Z.F (teichmuller_product η' l') (reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p j)) with h_partition_cover
  set n := zmod_pair_indicator W j (2 * i + 2) (2 * i + 3) with hn
  have n₁ : -(2 * (j * eval_option_pl_u η)) ≤ inner_product_form (O.full_step_window_sub n) V := by
    rw [hV, G_prime_sum_equals_operator_of_G_up_sum O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (operator_distance_non_decreasing O _ _)
    have f₀ := (G_up_j_plus_1_property h hG).eqv.flat_implies u₀
    have f₁ := (G_up_j_plus_1_property h hG).eqv.flat_implies u₁
    have par : _ + _ = _ := top_plus_implies (W := W)
        (is_relation_implies_modular_pair_constructions_3 (pair_is_property i) (pair_map_preserves_equivalence (G_up_j_plus_1_property h hG).eqv (G_up_j_plus_1_property h hG).eqv g₀.bool_generator))
    rw [pair_index_formula, (pair_is_property i).top, dist_symm_normed_cone_structure,
        additivity_of_projection_probabilistic_independence_bounds_3 g₀.bool_generator (f₀.mono (relation_left_projection _ _)) (f₁.mono (relation_right_projection _ _)),
      (independent_gaussian_additivity ind).1, indep_component_cancellation ind (loc_implies_of_map u₀.1) (satisfies_probabilistic_independence_bounds_2 u₀.1) (satisfies_probabilistic_independence_bounds_2 u₁.1) f₁, add2_comm,
      indep_component_cancellation ind.symm (loc_implies_of_map u₁.1) (satisfies_probabilistic_independence_bounds_2 u₁.1) (satisfies_probabilistic_independence_bounds_2 u₀.1) f₀,
          (hG.G_up_n_properties h j.le_succ).2.2.2.2.1 _ u₀,
      (hG.G_up_n_properties h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [dist_symm_normed_cone_structure]
    linarith
  have n₂ : -∫ μ, (teichmuller_product η' l' μ : ℝ) ∂inverse_density_measure p ≤ inner_product_form (O.full_step_window_sub n) ψ := by
    have m₀ := (O.top_val h hG hψ (transvection_even_odd p j i) 0 0).2
    have m₁ := (O.top_val h hG hψ (transvection_even_odd p j i) 1 0).2
    rw [(transvection_even_odd_action i).2.2 0 (by omega) (by omega), O.C_measure_equals h hG] at m₀ m₁
    rw [hn, ← pair_index_formula, pair_valuation_decomposition _ zero_ne_one, valuation_lift_structure.full_step_window_sub,
      (map_preserves_dist_and_structure h hG O.T (membership_implies_in_set (single_support_modular_pair_constructions h hG _ 0)) (membership_implies_in_set (single_support_modular_pair_constructions h hG _ 1))).2.1,
          dist_symm_normed_cone_structure]
    refine le_trans (le_of_eq ?_) (inner_add_le_right _ _ _)
    rw [dist_symm_normed_cone_structure, dist_symm_normed_cone_structure ψ, m₀, m₁]
    simp
  have c₁ : main_comparison p l' * (2 * (j * eval_option_pl_u η)) ≤ inner_product_form V (O.full_step_window_sub u) := by
    rw [hu.full_step_window_sub]
    refine le_trans ?_ ((add_le_add le_rfl (inner_add_le_right _ _ _)).trans (inner_add_le_right _ _ _))
    rw [bregman_smul_right, dist_self_eq_norm_sq, G_prime_zero_one_norm_squared O h hG, (eval_with_bound.invariant_extends_to_all_levels (hb.hp.admissible_indicator K.lp_element_measurable)).1 _ (by simp),
      (eval_with_bound.invariant_extends_to_all_levels (hb.hm.admissible_indicator K.lp_element_measurable)).1 _ (by simp)]
    simp
  have c₂ : ∫ μ, (teichmuller_product η' l' μ * teichmuller_product η' l' μ : ℝ) ∂inverse_density_measure p + scaled_width_nnreal η' l' * ∫ μ,
      (teichmuller_product η' l' μ : ℝ) ∂inverse_density_measure p ≤
      inner_product_form ψ (O.full_step_window_sub u) := by
    rw [hu.full_step_window_sub]
    refine le_trans ?_ ((add_le_add le_rfl (inner_add_le_right _ _ _)).trans (inner_add_le_right _ _ _))
    have hd : (Finsupp.single 0 1 : finsupp_zmod_p p) ≠ 0 := by simp
    have hθ : measurable_bdd_above_condition p fun _ => scaled_width_nnreal η' l' := measurable_bdd_above_condition.const _
    have add := inner_add_le_right (O.Z.F (teichmuller_product η' l') (Finsupp.single 0 1))
        (O.Z.F (teichmuller_product η' l') (Finsupp.single 0 1))
      (O.Z.F (fun _ => scaled_width_nnreal η' l') (Finsupp.single 0 1))
    rw [← O.Z.indicator_add_union hψ hθ hd, O.Z.f_f_invariant_under_relation hψ hψ hd, O.Z.f_f_invariant_under_relation hψ hθ hd, O.Z.f_f_invariant_under_relation hψ (hψ.add hθ) hd,
      integral_mul_const, mul_comm] at add
    rw [bregman_smul_right, dist_symm_normed_cone_structure, h_partition_cover, (eval_with_bound.invariant_extends_to_all_levels hψ).1 _ (nonzero_on_basis 0), single_image,
      O.Z.f_f_invariant_under_relation hψ (hb.hp.admissible_indicator K.lp_element_measurable) hd,
          O.Z.pairing_f_f_orthogonal hψ (hb.hm.admissible_indicator K.lp_element_measurable) (single_linear_independent zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.C_measure_equals h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae O.Z.m from O.Z.complement_Ico_measure_zero] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [indicator_product_identity_modular_pair_constructions hb h' hμ]
  rw [shifted_indicator_add, valuation_lift_structure.full_step_window_sub, (map_preserves_dist_and_structure h hG O.T (membership_implies_in_set (predicate_invariant_under_equiv_modular_pair_constructions h hG (eval_eq_at_one_on_two_element_set i).symm hu.lift_finsupp_single))
    (membership_implies_in_set ((relation_holds_for_shifted_index h hG i).smul h hG (scaled_width_nnreal η' l')))).2.1, O.T.limit_map_preserves_smul, squared_norm_T_N_F O h hG,
        dist_symm_normed_cone_structure]
  refine le_trans ?_ (inner_add_le_right _ _ _)
  have b₁ := inner_add_le_right (O.full_step_window_sub u) (upper_endpoint_nnreal η' l' • V) ψ
  have b₂ := inner_add_le_right (O.full_step_window_sub n) (upper_endpoint_nnreal η' l' • V) ψ
  rw [bregman_smul_right] at b₁ b₂
  rw [bregman_smul_right, operator_T_N_F_good_function_structure, ← hV, ← h_partition_cover, dist_symm_normed_cone_structure _ (O.full_step_window_sub u), dist_symm_normed_cone_structure _ (O.full_step_window_sub n)]
  rw [dist_symm_normed_cone_structure] at c₁ c₂
  rw [decomposition_modular_pair_constructions_2 h', NNReal.coe_add] at c₁
  have r := (upper_endpoint_nnreal η' l').coe_nonneg
  have t := (scaled_width_nnreal η' l').coe_nonneg
  linarith [mul_le_mul_of_nonneg_left c₁ r, mul_le_mul_of_nonneg_left b₂ t,
      mul_le_mul_of_nonneg_left n₂ t,
    mul_le_mul_of_nonneg_left n₁ (mul_nonneg t r)]

structure structure_good_function (O : valuation_lift_structure D η l G) (η' l' : ℝ) (u Φ : W.M.F) : Prop where
  curry_pair : Φ ∈ closure_of_finsupp_set G 1 {0, 1} (upper_endpoint_nnreal η' l')
  full_step_window_sub : O.full_step_window_sub Φ = operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)
  on : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (pair_index_finset p j 0 1) Φ
  of_target : witt_congruence_pair (binary_split_indicator W j) Φ (W_M_F_construction_good_function_structure D η l j η' l')
  cut : stabilizer_of_fixed_point (pair_zmod_lift p j 0 1) Φ → step_indicator_diff_orthogonal_pair_lattice_steps W (scaled_width_nnreal η' l') u = Φ

theorem full_limit_construction (hb : pair_function_structure p η' l' modular_pair_construction h_pair_function)
    (hu : step_function_structure_matrix_step_filtration_foundations O (main_comparison p l') (K.S.indicator modular_pair_construction) (K.S.indicator h_pair_function) u) : ∃ Φ, structure_good_function O η' l' u Φ := by
  have hp : 3 ≤ p := by linarith [h.prime_bound]
  have invariant_extends_to_all_levels := fun {a} (ha : measurable_bdd_above_condition p a) =>
      trunc_preserves_property_p (η := η) (l := l) (j := j) (ϱ := main_comparison p l') ha
  obtain ⟨C, up⟩ := zmod_truncate D hp (invariant_extends_to_all_levels (hb.hp.admissible_indicator K.lp_element_measurable)) (invariant_extends_to_all_levels (hb.hm.admissible_indicator K.lp_element_measurable))
      (scaled_width_nnreal η' l') hu.fix hu.of_target
    (ξ := W_M_F_construction_good_function_structure D η l j η' l') (by
      rw [W_M_F_construction_good_function_structure, sup_value, sup_value]
      congr 1
      · exact multi_convolution_profile_equality D (trunc_preserves_property_p (indicator_identity η' l'))
          (fun i => (invariant_extends_to_all_levels (hb.hp.admissible_indicator K.lp_element_measurable) i).sub_2 measurable_const)
          (fun i _ μ hμ => (indicator_function_difference_identity hb h' i hμ).1.symm) (singleton_relation 0).bool_generator
      · exact multi_convolution_profile_equality D (trunc_preserves_property_p (measurable_bdd_above_condition.const 0))
          (fun i => (invariant_extends_to_all_levels (hb.hm.admissible_indicator K.lp_element_measurable) i).sub_2 measurable_const)
          (fun i _ μ hμ => (indicator_function_difference_identity hb h' i hμ).2.symm) (singleton_relation 1).bool_generator)
  set index_map_x := operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)
  set β : ℕ → ℕ → W.M.F := fun m N => map_stab (fun i => shifted_indicator_add j (scaled_width_nnreal η' l') u (m + i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have lift_finsupp_single : ∀ m N, eventually_approximation_probabilistic_independence_bounds G 1 (finsupp_sum_single {0, 1} (upper_endpoint_nnreal η' l')) (β m N) := fun m N =>
    eventually_approximation_probabilistic_independence_bounds.step_mem_chain h hG (fun i => preservation_under_iteration h hG h' hu.lift_finsupp_single (m + i)) N
  have low : ∀ m N, norm_from_origin index_map_x ^ 2 ≤ inner_product_form (O.full_step_window_sub (β m N)) index_map_x := fun m N => by
    rw [hβ, valuation_lift_structure.full_step_window_sub, map_commutes_with_partial_sum_probabilistic_independence_bounds h hG O.T fun i => membership_implies_in_set (preservation_under_iteration h hG h' hu.lift_finsupp_single (m + i))]
    exact lower_bound_preserved_under_truncation (fun i => quadratic_integral_bound h hG h' hb hu (m + i)) N
  have monoid_inequality_bound : ∀ m N, dist (O.full_step_window_sub (β m N)) index_map_x ^ 2 + r m N ^ 2 ≤ C / (N + 1) := fun m N => by
    have := r₁ m N
    rw [squared_norm_W_M_F h, ← squared_norm_T_N_F O h hG] at this
    rw [dist_sq_formula_geodesic_square_embedding, operator_preserves_norm]
    linarith [low m N]
  have ε : Tendsto (fun N : ℕ => √(C / (N + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have h_window_sub_tendsto : ∀ m, Tendsto (fun N => O.full_step_window_sub (β m N)) atTop (𝓝 index_map_x) :=
      fun m => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg)
        (fun N => Real.le_sqrt_of_sq_le (by nlinarith [monoid_inequality_bound m N])) ε)
  have iso : ∀ {x y}, x ∈ closure_approximable_set G 1 → y ∈ closure_approximable_set G 1 → dist (O.full_step_window_sub x) (O.full_step_window_sub y) = dist x y :=
      fun hx hy =>
    (map_preserves_dist_and_structure h hG O.T hx hy).1
  obtain ⟨Φ, lim⟩ : ∃ Φ, Tendsto (β 0) atTop (𝓝 Φ) := by
    refine cauchySeq_tendsto_of_complete ?_
    have := (h_window_sub_tendsto 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (membership_implies_in_set (lift_finsupp_single 0 _)) (membership_implies_in_set (lift_finsupp_single 0 _))] using this
  have curry_pair : Φ ∈ closure_of_finsupp_set G 1 {0, 1} (upper_endpoint_nnreal η' l') :=
      mem_closure_of_tendsto lim (Eventually.of_forall (lift_finsupp_single 0))
  have full_step_window_sub : O.full_step_window_sub Φ = index_map_x := by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (h_window_sub_tendsto 0)
    simpa only [iso (membership_implies_in_set (lift_finsupp_single 0 _)) (closure_of_finsupp_set.closure_subset_range curry_pair)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim' : ∀ m, Tendsto (β m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← full_step_window_sub, iso (membership_implies_in_set (lift_finsupp_single m _)) (closure_of_finsupp_set.closure_subset_range curry_pair)] using
        tendsto_iff_dist_tendsto_zero.1 (h_window_sub_tendsto m))
  have on : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (pair_index_finset p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := exists_periodic_extremal_path (p := p) (j := j) I
    refine (fixed_point_set_nonempty_closed {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (barycenter_inequalities _ N).2.2.2 _ ((fixed_point_set_nonempty_closed {γ}).1.cone_is_star_convex (fixed_point_set_nonempty_closed {γ}).2) fun i _ _ e => ?_
    exact e ▸ on_union_of_indexed_sets hu.fix _ (m + i) γ I hγ
        (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  refine ⟨Φ, curry_pair, full_step_window_sub, on, le_antisymm ?_ (seminorm_nonneg_probabilistic_independence_bounds _ _ _), fun fix => ?_⟩
  · have t₁ := tendsto_iff_dist_tendsto_zero.1 lim
    have t₂ : Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [monoid_inequality_bound 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr : ∀ i, step_indicator_diff_orthogonal_pair_lattice_steps W (scaled_width_nnreal η' l') u = proj_onto_config_range (pair_zmod_lift p j 0 1) (shifted_indicator_add j (scaled_width_nnreal η' l') u i) :=
        fun i => by
      rw [step_indicator_diff_as_Ioc_indicators (pair_is_property i) hu.fix, pair_index_formula, shifted_indicator_add]
    have cone := config_range_nonempty_closed (X := W.M.F) (pair_zmod_lift p j 0 1)
    have h₁ : norm_from_origin (step_indicator_diff_orthogonal_pair_lattice_steps W (scaled_width_nnreal η' l') u) ^ 2 ≤ inner_product_form Φ (step_indicator_diff_orthogonal_pair_lattice_steps W (scaled_width_nnreal η' l') u) :=
      lower_bound_preserved_under_limit lim fun N => lower_bound_preserved_under_truncation (fun i => by
          rw [pr (0 + i)]; exact (projection_properties_probabilistic_independence_bounds_2 cone.1 cone.2 _).2.1.ge) N
    have h₂ := (projection_properties_probabilistic_independence_bounds_2 cone.1 cone.2 (shifted_indicator_add j (scaled_width_nnreal η' l') u 0)).2.2.2.2 Φ fix
    have h₃ := quadratic_integral_bound h hG h' hb hu 0
    rw [← proj_onto_config_range, ← pr 0] at h₂
    rw [show operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1) = O.full_step_window_sub Φ from full_step_window_sub.symm, operator_preserves_norm,
      (map_preserves_dist_and_structure h hG O.T (membership_implies_in_set (preservation_under_iteration h hG h' hu.lift_finsupp_single 0)) (closure_of_finsupp_set.closure_subset_range curry_pair)).2.2] at h₃
    have h₄ := dist_sq_formula_geodesic_square_embedding Φ (step_indicator_diff_orthogonal_pair_lattice_steps W (scaled_width_nnreal η' l') u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (by linarith) (sq_nonneg _)))).symm

end bounded_height_framework.E.lattice_approximation_construction.main_sieve_estimate

end

end

section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction.main_sieve_estimate
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds probabilistic_independence_bounds.modular_pair_constructions
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l η' l' : ℝ} {D : dense_data_structure W} {G : modular_function_space W j}
variable [K : measurable_set_class]

variable [W.IsDense] {O : valuation_lift_structure D η l G} (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {u Φ : W.M.F}
omit h hG in
theorem structure_good_function.top_and_satisfy (hΦ : structure_good_function O η' l' u Φ) : is_nonpositive_on_special_set Φ := by
  obtain ⟨Ξ, h_dense_subspace, R⟩ := dense_subspace_existence W j 2
  have p₁ := trunc_preserves_property_p (η := η) (l := l) (j := j) (ϱ := upper_endpoint_nnreal η' l') (indicator_identity (p := p) η' l')
  have p₂ := trunc_preserves_property_p (η := η) (l := l) (j := j) (ϱ := upper_endpoint_nnreal η' l') (measurable_bdd_above_condition.const (p := p) 0)
  have g₀ := pair_relation_modular_pair_constructions (p := p) (j := j) zero_ne_one
  have of_target : witt_congruence_pair Ξ Φ (W_M_F_construction_good_function_structure D η l j η' l') := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (g₀.atom_in_empty_support (pair_map_preserves_equivalence (weighted_measure_well_defined p₁).eqv (weighted_measure_well_defined p₂).eqv g₀.bool_generator))).trans hΦ.of_target
  simpa using of_target.top_and_satisfy R.H_dominates_image ((filter_rel_image_nonempty R.H_dominates_image).box _ (R.shifted_vector_is_feasible D p₁ two_pos) _
      (R.shifted_vector_is_feasible D p₂ one_lt_two))
    (pair_map_preserves_independence (weighted_measure_well_defined p₁) (weighted_measure_well_defined p₂) g₀.bool_generator) R.inv 0

include h hG
theorem structure_good_function.move (hΦ : structure_good_function O η' l' u Φ) (g : transfer_structure_congruence p j) : density_x _ even_embedding g • Φ ∈ closure_of_finsupp_set G g {0, 1} (upper_endpoint_nnreal η' l') ∧
    O.full_step_window_sub (density_x _ even_embedding g • Φ) = operator_T_N_F_good_function_structure O η' l' (step_update g 0) (step_update g 1) ∧ (pair_construction_modular_pair_constructions g 0 1).is_pull_family (density_x _ even_embedding g • Φ) := by
  refine ⟨by simpa using closure_of_finsupp_set.move h hG hΦ.curry_pair g, ?_, by simpa [partition_block.is_pull_family, pair_construction_modular_pair_constructions] using hΦ.on⟩
  rw [valuation_lift_structure.full_step_window_sub, ← module_action_eq_smul, ← O.T.action_commutes_with_limit, ← valuation_lift_structure.full_step_window_sub, hΦ.full_step_window_sub, operator_T_N_F_good_function_structure, operator_T_N_F_good_function_structure,
      ← g_prime_commutes_with_g_action h hG g (nonzero_on_basis 0),
    ← g_prime_commutes_with_g_action h hG g (nonzero_on_basis 1), ← O.action_step_commute h hG (indicator_identity η' l') g (nonzero_on_basis 0)]
  simp only [group_action_on_matroid.to_module_map, finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, finite_strict_complete_distance.isometry_preserves_smul_matroid_filtration_valuation]

theorem shift_additivity_pair (i : ℕ) :
    operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds (2 * i + 2)) (single_finsupp_probabilistic_independence_bounds 1 + single_finsupp_probabilistic_independence_bounds (2 * i + 3)) ⊞₂ operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds (2 * i + 2))
                                           (single_finsupp_probabilistic_independence_bounds (2 * i + 3)) =
      operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1) ⊞₂ operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds (2 * i + 2)) (single_finsupp_probabilistic_independence_bounds (2 * i + 3)) := by
  have hψ := indicator_identity (p := p) η' l'
  obtain ⟨b₀, b₁, b₂⟩ := transvection_zero_one_action (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have eval_with_bound : ∀ {a b : finsupp_zmod_p_pow p j}, reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0 → reduce_mod_p_probabilistic_independence_bounds_2 b ≠ 0 →
      O.Z.is_invariant (upper_endpoint_nnreal η' l' • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.invariant_set_is_open.cone.smul _ _ (Z_of_G_prime_sum O h hG ha hb)
  have ind := finite_product_ghost_components (transvection_zero_one p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have iterated_covering_nonvanishing : LinearIndependent (ZMod p) ![reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p j), reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds (2 * i + 2) : finsupp_zmod_p_pow p j)] :=
    finite_product_ghost_components 1 (by omega)
  have V := binary_operation_decomposition_modular_pair_constructions (O := O) h hG (transvection_zero_one p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have V' := binary_operation_decomposition_modular_pair_constructions (O := O) h hG 1 0 1 (2 * i + 2) (2 * i + 3)
  have flat := (hG.G_up_n_properties h j.le_succ).2.1
  have e := pair_map_monotone (G_up_j_plus_1_property h hG) (G_up_j_plus_1_property h hG) (G_up_j_plus_1_property h hG).eqv (G_up_j_plus_1_property h hG).eqv flat flat _ _
    ((pair_relation_modular_pair_constructions zero_ne_one).shifted_pair (pair_relation_modular_pair_constructions (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
        (disjoint_pair_finsets (by omega))).bool_generator
  rw [b₀, b₃] at ind
  rw [b₀, b₁, b₃, b₄, lift_to_zmod_p_pow, lift_to_zmod_p_pow, eval_poly_add_gl2_transform_polynomials, eval_poly_add_gl2_transform_polynomials] at V
  rw [operator_T_N_F_good_function_structure, operator_T_N_F_good_function_structure, operator_T_N_F_good_function_structure, filter_add_commute_independent hψ (eval_with_bound (b₀ ▸ eval_coeff_nonzero _ 0) (b₁ ▸ eval_coeff_nonzero _ 1))
      (eval_with_bound (nonzero_on_basis _) (nonzero_on_basis _)) ind (i := 0) (by simp [coeff_additive_scaled_grid_lattice, single_image])
          (by simp [single_image]),
    filter_add_commute_independent hψ (eval_with_bound (nonzero_on_basis _) (nonzero_on_basis _)) (eval_with_bound (nonzero_on_basis _) (nonzero_on_basis _)) iterated_covering_nonvanishing
        (i := 0)
      (by simp [single_image]) (by simp [single_image]), coeff_additive_scaled_grid_lattice, O.Z.f_add_d_shifts_under_independent_pair hψ iterated_covering_nonvanishing, ← smul_sup_2,
          ← smul_sup_2, V]
  exact congrArg₂ (fun x y => upper_endpoint_nnreal η' l' • x ⊞₂ y) ((congrArg O.full_step_window_sub e).trans V'.symm) rfl

theorem structure_good_function.flat (hΦ : structure_good_function O η' l' u Φ) (i : ℕ) :
    density_x _ even_embedding (transvection_even_odd p j i * double_swap_composite p j i) • Φ ⊞₂ density_x _ even_embedding (double_swap_composite p j i) • Φ =
    Φ ⊞₂ density_x _ even_embedding (double_swap_composite p j i) • Φ := by
  obtain ⟨a₀, a₁, -⟩ := transvection_even_odd_action (p := p) (j := j) i
  obtain ⟨b₀, b₁, b₂⟩ := transvection_zero_one_action (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := double_swap_action (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have e₀ : step_update (transvection_even_odd p j i * double_swap_composite p j i) 0 = single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds (2 * i + 2) := by rw [operator_mul_apply, c₀, ← a₀]
  have e₁ : step_update (transvection_even_odd p j i * double_swap_composite p j i) 1 = single_finsupp_probabilistic_independence_bounds 1 + single_finsupp_probabilistic_independence_bounds (2 * i + 3) := by rw [operator_mul_apply, c₁, ← a₁]
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (transvection_even_odd p j i * double_swap_composite p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (double_swap_composite p j i)
  have disjoint_spans_preserved : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by simp
  have m₃ := closure_of_finsupp_set.to_subspace_family h hG (span_pair_equality (e₀.trans b₀.symm) (e₁.trans b₁.symm)) m₁
  have m₄ := closure_of_finsupp_set.to_subspace_family h hG (span_pair_equality (c₀.trans b₃.symm) (c₁.trans b₄.symm)) m₂
  have h_closure := closure_of_finsupp_set.to_subspace_family h hG (span_pair_equality (g' := 1) c₀ c₁) m₂
  have sp : multiplicative_submultiplicative (transvection_zero_one p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) =
      multiplicative_submultiplicative 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have one := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) =>
        mem_finitely_supported_submodule_iff (1 : transfer_structure_congruence p j) hl
    have frobenius_ring_hom := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) =>
        mem_finitely_supported_submodule_iff (transvection_zero_one p j i) hl
    refine mutual_span_equality ?_ ?_ <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and,
          forall_eq] at one frobenius_ring_hom ⊢
    · rw [b₀, b₁, b₃, b₄]
      exact ⟨⟨add_mem one.1.1 one.2.1, add_mem one.1.2 one.2.2⟩, one.2⟩
    · rw [b₀, b₁, b₃, b₄] at frobenius_ring_hom
      exact ⟨⟨(Submodule.add_mem_iff_left _ frobenius_ring_hom.2.1).1 frobenius_ring_hom.1.1,
        (Submodule.add_mem_iff_left _ frobenius_ring_hom.2.2).1 frobenius_ring_hom.1.2⟩, frobenius_ring_hom.2⟩
  rw [← dist_eq_zero, ← (map_preserves_dist_and_structure h hG O.T (closure_of_finsupp_set.closure_subset_range (closure_of_finsupp_set.to_subspace_family h hG sp (closure_of_finsupp_set.box h hG disjoint_spans_preserved m₃ m₄)))
      (closure_of_finsupp_set.closure_subset_range (closure_of_finsupp_set.box h hG disjoint_spans_preserved hΦ.curry_pair h_closure))).1, (map_preserves_dist_and_structure h hG O.T (closure_of_finsupp_set.closure_subset_range m₃) (closure_of_finsupp_set.closure_subset_range m₄)).2.1,
    (map_preserves_dist_and_structure h hG O.T (closure_of_finsupp_set.closure_subset_range hΦ.curry_pair) (closure_of_finsupp_set.closure_subset_range h_closure)).2.1, dist_eq_zero]
  change O.full_step_window_sub _ ⊞₂ O.full_step_window_sub _ = O.full_step_window_sub _ ⊞₂ O.full_step_window_sub _
  rw [g₁, g₂, hΦ.full_step_window_sub, e₀, e₁, c₀, c₁, shift_additivity_pair h hG]

theorem structure_good_function.flat_implies (hΦ : structure_good_function O η' l' u Φ) : stabilizer_of_fixed_point (pair_zmod_lift p j 0 1) Φ := fun γ hγ => by
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, tail_span⟩ := exists_periodic_extremal_path (p := p) (j := j) I
  replace tail_span := tail_span i le_rfl
  obtain ⟨a₀, a₁, a₂⟩ := transvection_even_odd_action (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := double_swap_action (p := p) (j := j) i
  have capped_dyadic_ratio := pair_relation_modular_pair_constructions (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : product_finite_type → Γ}, loc_rename γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have k₀ := keep hγ
  have k₁ := keep (Renaming.renaming_fixes_disjoint hI tail_span.symm capped_dyadic_ratio.floor_difference)
  have block_to_move_alt := swap_preserves_span (g := double_swap_composite p j i) (by omega) c₂ c₃ c₄
  have cov' := swap_preserves_span (g := transvection_even_odd p j i * double_swap_composite p j i) (m := 2 * i + 2) (m' := 2 * i + 3) (by omega)
    (by rw [operator_mul_apply, c₂]; exact a₂ 0 (by omega) (by omega))
        (by rw [operator_mul_apply, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [operator_mul_apply, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have is := pair_is_relation (double_swap_composite p j i) zero_ne_one
  have is' := pair_is_relation (transvection_even_odd p j i * double_swap_composite p j i) zero_ne_one
  rw [c₀, c₁] at is
  rw [operator_mul_apply, operator_mul_apply, c₀, c₁, ← step_update, ← step_update, a₀, a₁, lift_to_zmod_p_pow, lift_to_zmod_p_pow, eval_poly_add_gl2_transform_polynomials, eval_poly_add_gl2_transform_polynomials] at is'
  have on : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (pair_index_finset p j (2 * i + 2) (2 * i + 3)) (density_x _ even_embedding (double_swap_composite p j i) • Φ) :=
    membership_iff_independent.1 ((partition_block.fixes_congr_of_eq_data (is.symm.trans capped_dyadic_ratio.is) block_to_move_alt _).1 (hΦ.move h hG _).2.2)
  have fixed : γ • density_x _ even_embedding (transvection_even_odd p j i * double_swap_composite p j i) • Φ = density_x _ even_embedding (transvection_even_odd p j i * double_swap_composite p j i) • Φ :=
    group_action_fixpoint (hΦ.move h hG _).2.2 (fun ω => is' ▸ Prod.ext
        (congrArg₂ (· + ·) (congrArg Prod.fst (k₀ ω)) (congrArg Prod.fst (k₁ ω)))
        (congrArg₂ (· + ·) (congrArg Prod.snd (k₀ ω)) (congrArg Prod.snd (k₁ ω))))
      fun a b e => cov' ▸ renaming_preserves_relation_modular_pair_constructions hI tail_span (cov' ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [smul_add_2] at e
  rw [fixed, on γ I hI tail_span, hΦ.flat h hG i] at e
  have off := hΦ.on.sqrt_2 (W := W) (disjoint_pair_finsets (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  rw [← dist_eq_zero, ← (isometry_and_assoc_shift (hΦ.top_and_satisfy.g _) (membership_iff_independent.2 on) (second_component_iff_independent.2 (off.g hI tail_span))
      (second_component_iff_independent.2 off)).1,
    add2_comm, ← e, add2_comm, dist_self]

end bounded_height_framework.E.lattice_approximation_construction.main_sieve_estimate

end

end
