module

public import Proofs.teichmuller_lift_props

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l : ℝ} {D : dense_data_structure W} {G : modular_function_space W j}

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {u : ℕ → X} {x z : X} {c : ℝ}
theorem lower_bound_preserved_under_truncation (h : ∀ i, c ≤ inner_product_form (u i) z) (N : ℕ) : c ≤ inner_product_form (map_stab u N) z := by
  refine le_trans ?_ ((barycenter_inequalities u N).1 z)
  rw [le_div_iff₀ (by positivity)]
  simpa [mul_comm] using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ => h i
omit [katet_metric_space X] in
theorem lower_bound_preserved_under_limit (lim : Tendsto u atTop (𝓝 x)) (h : ∀ i, c ≤ inner_product_form (u i) z) : c ≤ inner_product_form x z :=
  ge_of_tendsto' ((inner_continuous_normed_cone_structure_2.tendsto (x, z)).comp (lim.prodMk_nhds tendsto_const_nhds)) h
end Cone

def operator_T_N_F_good_function_structure (O : valuation_lift_structure D η l G) (a b : finsupp_zmod_p_pow p j) : O.T.N.F :=
  upper_endpoint_nnreal η l • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (teichmuller_product η l) (reduce_mod_p_probabilistic_independence_bounds_2 a)
def W_M_F_construction_good_function_structure (D : dense_data_structure W) (η l : ℝ) (j : ℕ) : W.M.F :=
  sup_value D η l j (upper_endpoint_nnreal η l) (teichmuller_product η l) (modular_function_lifted_from_index p j 0) ⊞₂ sup_value D η l j (upper_endpoint_nnreal η l) 0 (modular_function_lifted_from_index p j 1)

theorem operator_distance_non_decreasing (O : valuation_lift_structure D η l G) (u u' : W.M.F) : inner_product_form u u' ≤ inner_product_form (O.full_step_window_sub u) (O.full_step_window_sub u') :=
  (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ u u').1
theorem operator_preserves_norm (O : valuation_lift_structure D η l G) (u : W.M.F) : norm_from_origin (O.full_step_window_sub u) = norm_from_origin u := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ u u).2

variable [W.IsDense] (O : valuation_lift_structure D η l G) (h : sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG
theorem G_up_j_plus_1_property : eqv_and_measurable_structure (G.up (j + 1)) := (hG.G_up_n_properties h j.le_succ).1
theorem G_prime_sum_equals_operator_of_G_up_sum {a b : ℕ} (hab : a ≠ b) :
    O.G' (single_finsupp_probabilistic_independence_bounds a) ⊞₂ O.G' (single_finsupp_probabilistic_independence_bounds b) = O.full_step_window_sub (G.up (j + 1) (modular_function_lifted_from_index p j a) ⊞₂ G.up (j + 1) (modular_function_lifted_from_index p j b)) :=
  (gprime_join_of_distinct O h hG 1 hab).trans (by rw [mf_from_group_finset, finsum_pair hab]; rfl)
theorem Z_of_G_prime_sum {a b : finsupp_zmod_p_pow p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) (hb : reduce_mod_p_probabilistic_independence_bounds_2 b ≠ 0) : O.Z.is_invariant (O.G' a ⊞₂ O.G' b) :=
  O.Z.invariant_set_is_open.cone.box _ (O.nonzero_elem_has_nonzero_measure h hG ha) _ (O.nonzero_elem_has_nonzero_measure h hG hb)
theorem G_up_norm_squared {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable L) : norm_from_origin (G.up (j + 1) L) ^ 2 = j * eval_option_pl_u η :=
  hG.rep_norm_squared h (hL.comp (lift_map_is_injective j.le_succ))
theorem G_up_orthogonality {L L' : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable (shifted_pair L L')) :
    inner_product_form (G.up (j + 1) L) (G.up (j + 1) L') = 0 :=
  let ⟨u, u', i⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hL
  inner_prod_independent_families i ((G_up_j_plus_1_property h hG).top_and_satisfy L u) ((G_up_j_plus_1_property h hG).eqv.path_independent_of_z u) ((G_up_j_plus_1_property h hG).eqv.path_independent_of_z u')
theorem G_prime_zero_one_norm_squared : norm_from_origin (O.G' (single_finsupp_probabilistic_independence_bounds 0) ⊞₂ O.G' (single_finsupp_probabilistic_independence_bounds 1)) ^ 2 = 2 * (j * eval_option_pl_u η) := by
  rw [G_prime_sum_equals_operator_of_G_up_sum O h hG zero_ne_one, operator_preserves_norm, norm_add_sq_x, G_up_norm_squared h hG (singleton_relation 0).pair_AD_satisfies, G_up_norm_squared h hG (singleton_relation 1).pair_AD_satisfies,
    G_up_orthogonality h hG (pair_relation_modular_pair_constructions zero_ne_one).pair_AD_satisfies]
  ring
theorem squared_norm_T_N_F : norm_from_origin (operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)) ^ 2 =
    upper_endpoint_nnreal η l ^ 2 * (2 * (j * eval_option_pl_u η)) + ∫ μ, (teichmuller_product η l μ * teichmuller_product η l μ : ℝ) ∂inverse_density_measure p := by
  rw [operator_T_N_F_good_function_structure, norm_add_sq_x, norm_smul_normed_cone_structure, mul_pow, G_prime_zero_one_norm_squared O h hG, ← dist_self_eq_norm_sq (O.Z.F _ _),
    O.Z.f_f_invariant_under_relation (satisfies_probabilistic_independence_bounds_4 η l) (satisfies_probabilistic_independence_bounds_4 η l) (nonzero_on_basis 0), O.C_measure_equals h hG, bregman_smul_left,
    ((Z_of_G_prime_sum O h hG (nonzero_on_basis 0) (nonzero_on_basis 1)).invariant_extends_to_all_levels (satisfies_probabilistic_independence_bounds_4 η l)).1 _ (nonzero_on_basis 0)]
  ring
omit hG in
theorem squared_norm_W_M_F : norm_from_origin (W_M_F_construction_good_function_structure D η l j) ^ 2 =
    upper_endpoint_nnreal η l ^ 2 * (2 * (j * eval_option_pl_u η)) + ∫ μ, (teichmuller_product η l μ * teichmuller_product η l μ : ℝ) ∂inverse_density_measure p := by
  have zero : measurable_bdd_above_condition p 0 := measurable_bdd_above_condition.const 0
  rw [← dist_self_eq_norm_sq, W_M_F_construction_good_function_structure, sup_value, sup_value, (multi_convolution_additive_decomposition D (trunc_preserves_property_p (satisfies_probabilistic_independence_bounds_4 η l)) (trunc_preserves_property_p zero)
    (trunc_preserves_property_p (satisfies_probabilistic_independence_bounds_4 η l)) (trunc_preserves_property_p zero) (pair_relation_modular_pair_constructions zero_ne_one).pair_AD_satisfies).2, ← sup_value, ← sup_value,
    bilinear_form_formula_probabilistic_independence_bounds_2 h (satisfies_probabilistic_independence_bounds_4 η l) (satisfies_probabilistic_independence_bounds_4 η l) (singleton_relation 0).pair_AD_satisfies, bilinear_form_formula_probabilistic_independence_bounds_2 h zero zero (singleton_relation 1).pair_AD_satisfies]
  simp
  ring

theorem single_support_modular_pair_constructions (g : transfer_structure_congruence p j) (a : ℕ) : eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single a (-1)) ((mk_pair_via_embedding even_embedding g a).tag_negate W) := by
  have := is_probabilistic_independence_bounds_2 h hG g (Finsupp.single a (-((1 : ℝ≥0) : ℝ)))
  rwa [single_neg_scalar_action, one_smul] at this
omit [Fact p.Prime] [W.IsDense] h hG in
theorem eval_eq_at_one_on_two_element_set (i : ℕ) : multiplicative_submultiplicative (transvection_even_odd p j i) {0, 1} = multiplicative_submultiplicative 1 {0, 1} :=
  span_pair_equality ((transvection_even_odd_action i).2.2 0 (by omega) (by omega)) ((transvection_even_odd_action i).2.2 1 (by omega) (by omega))
theorem relation_holds_for_shifted_index (i : ℕ) : eventually_approximation_probabilistic_independence_bounds G (transvection_even_odd p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (zmod_pair_indicator W j (2 * i + 2) (2 * i + 3)) := by
  rw [← pair_index_formula, pair_valuation_decomposition _ zero_ne_one]
  exact (single_support_modular_pair_constructions h hG _ 0).box h hG (single_support_modular_pair_constructions h hG _ 1)

variable {O} {modular_pair_construction h_pair_function : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
theorem preservation_under_iteration (hu : eventually_approximation_probabilistic_independence_bounds G 1 (finsupp_sum_single {0, 1} (main_comparison p l)) u) (i : ℕ) :
    eventually_approximation_probabilistic_independence_bounds G 1 (finsupp_sum_single {0, 1} (upper_endpoint_nnreal η l)) (shifted_indicator_add j (root_element η l) u i) := by
  refine predicate_invariant_under_equiv_modular_pair_constructions h hG (eval_eq_at_one_on_two_element_set i) ?_
  have e : finsupp_sum_single {0, 1} (upper_endpoint_nnreal η l) = finsupp_sum_single {0, 1} (main_comparison p l) +
      (root_element η l : ℝ) • (Finsupp.single 0 (-1) + Finsupp.single 1 (-1)) := by
    rw [finsupp_sum_pair_split zero_ne_one, finsupp_sum_pair_split zero_ne_one, decomposition_modular_pair_constructions_2 h, smul_add, add_add_add_comm]
    simp
  rw [e]
  exact (predicate_invariant_under_equiv_modular_pair_constructions h hG (eval_eq_at_one_on_two_element_set i).symm hu).box h hG ((relation_holds_for_shifted_index h hG i).smul h hG (root_element η l))

theorem quadratic_integral_bound (hb : pair_function_structure p η l modular_pair_construction h_pair_function) (hS : MeasurableSet S) (hA : shift_join η l ⊆ S)
    (hu : step_function_structure_matrix_step_filtration_foundations O (main_comparison p l) (S.indicator modular_pair_construction) (S.indicator h_pair_function) u) (i : ℕ) :
    norm_from_origin (operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)) ^ 2 ≤ inner_product_form (O.full_step_window_sub (shifted_indicator_add j (root_element η l) u i)) (operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)) := by
  have hψ := satisfies_probabilistic_independence_bounds_4 (p := p) η l
  have g₀ := pair_relation_modular_pair_constructions (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 g₀.pair_AD_satisfies
  have eval_with_bound := Z_of_G_prime_sum O h hG (nonzero_on_basis 0) (nonzero_on_basis 1)
  set V := O.G' (single_finsupp_probabilistic_independence_bounds 0) ⊞₂ O.G' (single_finsupp_probabilistic_independence_bounds 1) with hV
  set ψ := O.Z.F (teichmuller_product η l) (reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p j)) with h_partition_cover
  set n := zmod_pair_indicator W j (2 * i + 2) (2 * i + 3) with hn
  have n₁ : -(2 * (j * eval_option_pl_u η)) ≤ inner_product_form (O.full_step_window_sub n) V := by
    rw [hV, G_prime_sum_equals_operator_of_G_up_sum O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (operator_distance_non_decreasing O _ _)
    have f₀ := (G_up_j_plus_1_property h hG).eqv.path_independent_of_z u₀
    have f₁ := (G_up_j_plus_1_property h hG).eqv.path_independent_of_z u₁
    have par : _ + _ = _ := top_plus_implies (W := W) (is_relation_implies_modular_pair_constructions_3 (pair_is_property i) (pair_map_preserves_equivalence (G_up_j_plus_1_property h hG).eqv (G_up_j_plus_1_property h hG).eqv g₀.pair_AD_satisfies))
    rw [pair_index_formula, (pair_is_property i).top, dist_symm_normed_cone_structure, additivity_of_projection_probabilistic_independence_bounds_3 g₀.pair_AD_satisfies (f₀.mono (relation_left_projection _ _)) (f₁.mono (relation_right_projection _ _)),
      (independent_gaussian_additivity ind).1, indep_component_cancellation ind (loc_implies_of_map u₀.1) (satisfies_probabilistic_independence_bounds_2 u₀.1) (satisfies_probabilistic_independence_bounds_2 u₁.1) f₁, add2_comm,
      indep_component_cancellation ind.symm (loc_implies_of_map u₁.1) (satisfies_probabilistic_independence_bounds_2 u₁.1) (satisfies_probabilistic_independence_bounds_2 u₀.1) f₀, (hG.G_up_n_properties h j.le_succ).2.2.2.2.1 _ u₀,
      (hG.G_up_n_properties h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [dist_symm_normed_cone_structure]
    linarith
  have n₂ : -∫ μ, (teichmuller_product η l μ : ℝ) ∂inverse_density_measure p ≤ inner_product_form (O.full_step_window_sub n) ψ := by
    have m₀ := (O.top_val h hG hψ (transvection_even_odd p j i) 0 0).2
    have m₁ := (O.top_val h hG hψ (transvection_even_odd p j i) 1 0).2
    rw [(transvection_even_odd_action i).2.2 0 (by omega) (by omega), O.C_measure_equals h hG] at m₀ m₁
    rw [hn, ← pair_index_formula, pair_valuation_decomposition _ zero_ne_one, valuation_lift_structure.full_step_window_sub,
      (map_preserves_dist_and_structure h hG O.T (membership_implies_in_set (single_support_modular_pair_constructions h hG _ 0)) (membership_implies_in_set (single_support_modular_pair_constructions h hG _ 1))).2.1, dist_symm_normed_cone_structure]
    refine le_trans (le_of_eq ?_) (inner_add_le_right _ _ _)
    rw [dist_symm_normed_cone_structure, dist_symm_normed_cone_structure ψ, m₀, m₁]
    simp
  have c₁ : main_comparison p l * (2 * (j * eval_option_pl_u η)) ≤ inner_product_form V (O.full_step_window_sub u) := by
    rw [hu.full_step_window_sub]
    refine le_trans ?_ ((add_le_add le_rfl (inner_add_le_right _ _ _)).trans (inner_add_le_right _ _ _))
    rw [bregman_smul_right, dist_self_eq_norm_sq, G_prime_zero_one_norm_squared O h hG, (eval_with_bound.invariant_extends_to_all_levels (hb.hp.admissible_indicator hS)).1 _ (by simp),
      (eval_with_bound.invariant_extends_to_all_levels (hb.hm.admissible_indicator hS)).1 _ (by simp)]
    simp
  have c₂ : ∫ μ, (teichmuller_product η l μ * teichmuller_product η l μ : ℝ) ∂inverse_density_measure p + root_element η l * ∫ μ, (teichmuller_product η l μ : ℝ) ∂inverse_density_measure p ≤ inner_product_form ψ (O.full_step_window_sub u) := by
    rw [hu.full_step_window_sub]
    refine le_trans ?_ ((add_le_add le_rfl (inner_add_le_right _ _ _)).trans (inner_add_le_right _ _ _))
    have hd : (Finsupp.single 0 1 : finsupp_zmod_p p) ≠ 0 := by simp
    have hθ : measurable_bdd_above_condition p fun _ => root_element η l := measurable_bdd_above_condition.const _
    have add := inner_add_le_right (O.Z.F (teichmuller_product η l) (Finsupp.single 0 1)) (O.Z.F (teichmuller_product η l) (Finsupp.single 0 1))
      (O.Z.F (fun _ => root_element η l) (Finsupp.single 0 1))
    rw [← O.Z.indicator_add_union hψ hθ hd, O.Z.f_f_invariant_under_relation hψ hψ hd, O.Z.f_f_invariant_under_relation hψ hθ hd, O.Z.f_f_invariant_under_relation hψ (hψ.add hθ) hd,
      integral_mul_const, mul_comm] at add
    rw [bregman_smul_right, dist_symm_normed_cone_structure, h_partition_cover, (eval_with_bound.invariant_extends_to_all_levels hψ).1 _ (nonzero_on_basis 0), single_image,
      O.Z.f_f_invariant_under_relation hψ (hb.hp.admissible_indicator hS) hd, O.Z.pairing_f_f_orthogonal hψ (hb.hm.admissible_indicator hS) (single_linear_independent zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.C_measure_equals h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae O.Z.m from O.Z.complement_Ico_measure_zero] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [hb.indicator_product_identity_modular_pair_constructions h hA hμ]
  rw [shifted_indicator_add, valuation_lift_structure.full_step_window_sub, (map_preserves_dist_and_structure h hG O.T (membership_implies_in_set (predicate_invariant_under_equiv_modular_pair_constructions h hG (eval_eq_at_one_on_two_element_set i).symm hu.lift_finsupp_single))
    (membership_implies_in_set ((relation_holds_for_shifted_index h hG i).smul h hG (root_element η l)))).2.1, O.T.limit_map_preserves_smul, squared_norm_T_N_F O h hG, dist_symm_normed_cone_structure]
  refine le_trans ?_ (inner_add_le_right _ _ _)
  have b₁ := inner_add_le_right (O.full_step_window_sub u) (upper_endpoint_nnreal η l • V) ψ
  have b₂ := inner_add_le_right (O.full_step_window_sub n) (upper_endpoint_nnreal η l • V) ψ
  rw [bregman_smul_right] at b₁ b₂
  rw [bregman_smul_right, operator_T_N_F_good_function_structure, ← hV, ← h_partition_cover, dist_symm_normed_cone_structure _ (O.full_step_window_sub u), dist_symm_normed_cone_structure _ (O.full_step_window_sub n)]
  rw [dist_symm_normed_cone_structure] at c₁ c₂
  rw [decomposition_modular_pair_constructions_2 h, NNReal.coe_add] at c₁
  have r := (upper_endpoint_nnreal η l).coe_nonneg
  have t := (root_element η l).coe_nonneg
  linarith [mul_le_mul_of_nonneg_left c₁ r, mul_le_mul_of_nonneg_left b₂ t, mul_le_mul_of_nonneg_left n₂ t,
    mul_le_mul_of_nonneg_left n₁ (mul_nonneg t r)]

structure structure_good_function (O : valuation_lift_structure D η l G) (u Φ : W.M.F) : Prop where
  curry_pair : Φ ∈ closure_of_finsupp_set G 1 {0, 1} (upper_endpoint_nnreal η l)
  full_step_window_sub : O.full_step_window_sub Φ = operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)
  on : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (pair_index_finset p j 0 1) Φ
  of_target : witt_congruence_pair (binary_split_indicator W j) Φ (W_M_F_construction_good_function_structure D η l j)
  cut : stabilizer_of_fixed_point (pair_zmod_lift p j 0 1) Φ → step_indicator_diff_orthogonal_pair_lattice_steps W (root_element η l) u = Φ

theorem full_limit_construction (hb : pair_function_structure p η l modular_pair_construction h_pair_function) (hS : MeasurableSet S) (hA : shift_join η l ⊆ S)
    (hu : step_function_structure_matrix_step_filtration_foundations O (main_comparison p l) (S.indicator modular_pair_construction) (S.indicator h_pair_function) u) : ∃ Φ, structure_good_function O u Φ := by
  have hp : 3 ≤ p := by linarith [h.prime_bound]
  have invariant_extends_to_all_levels := fun {a} (ha : measurable_bdd_above_condition p a) => trunc_preserves_property_p (η := η) (l := l) (j := j) (ϱ := main_comparison p l) ha
  obtain ⟨C, up⟩ := zmod_truncate D hp (invariant_extends_to_all_levels (hb.hp.admissible_indicator hS)) (invariant_extends_to_all_levels (hb.hm.admissible_indicator hS)) (root_element η l) hu.fix hu.of_target
    (ξ := W_M_F_construction_good_function_structure D η l j) (by
      rw [W_M_F_construction_good_function_structure, sup_value, sup_value]
      congr 1
      · exact multi_convolution_profile_equality D (trunc_preserves_property_p (satisfies_probabilistic_independence_bounds_4 η l))
          (fun i => (invariant_extends_to_all_levels (hb.hp.admissible_indicator hS) i).sub_2 measurable_const)
          (fun i hi μ hμ => (hb.to_nat_primrec h hA hi hμ).1.symm) (singleton_relation 0).pair_AD_satisfies
      · exact multi_convolution_profile_equality D (trunc_preserves_property_p (measurable_bdd_above_condition.const 0))
          (fun i => (invariant_extends_to_all_levels (hb.hm.admissible_indicator hS) i).sub_2 measurable_const)
          (fun i hi μ hμ => (hb.to_nat_primrec h hA hi hμ).2.symm) (singleton_relation 1).pair_AD_satisfies)
  set index_map_x := operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1)
  set β : ℕ → ℕ → W.M.F := fun m N => map_stab (fun i => shifted_indicator_add j (root_element η l) u (m + i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have lift_finsupp_single : ∀ m N, eventually_approximation_probabilistic_independence_bounds G 1 (finsupp_sum_single {0, 1} (upper_endpoint_nnreal η l)) (β m N) := fun m N =>
    eventually_approximation_probabilistic_independence_bounds.step_mem_chain h hG (fun i => preservation_under_iteration h hG hu.lift_finsupp_single (m + i)) N
  have low : ∀ m N, norm_from_origin index_map_x ^ 2 ≤ inner_product_form (O.full_step_window_sub (β m N)) index_map_x := fun m N => by
    rw [hβ, valuation_lift_structure.full_step_window_sub, map_commutes_with_partial_sum_probabilistic_independence_bounds h hG O.T fun i => membership_implies_in_set (preservation_under_iteration h hG hu.lift_finsupp_single (m + i))]
    exact lower_bound_preserved_under_truncation (fun i => quadratic_integral_bound h hG hb hS hA hu (m + i)) N
  have monoid_inequality_bound : ∀ m N, dist (O.full_step_window_sub (β m N)) index_map_x ^ 2 + r m N ^ 2 ≤ C / (N + 1) := fun m N => by
    have := r₁ m N
    rw [squared_norm_W_M_F h, ← squared_norm_T_N_F O h hG] at this
    rw [dist_sq_formula_geodesic_square_embedding, operator_preserves_norm]
    linarith [low m N]
  have ε : Tendsto (fun N : ℕ => √(C / (N + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have h_window_sub_tendsto : ∀ m, Tendsto (fun N => O.full_step_window_sub (β m N)) atTop (𝓝 index_map_x) := fun m => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [monoid_inequality_bound m N])) ε)
  have iso : ∀ {x y}, x ∈ closure_approximable_set G 1 → y ∈ closure_approximable_set G 1 → dist (O.full_step_window_sub x) (O.full_step_window_sub y) = dist x y := fun hx hy =>
    (map_preserves_dist_and_structure h hG O.T hx hy).1
  obtain ⟨Φ, lim⟩ : ∃ Φ, Tendsto (β 0) atTop (𝓝 Φ) := by
    refine cauchySeq_tendsto_of_complete ?_
    have := (h_window_sub_tendsto 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (membership_implies_in_set (lift_finsupp_single 0 _)) (membership_implies_in_set (lift_finsupp_single 0 _))] using this
  have curry_pair : Φ ∈ closure_of_finsupp_set G 1 {0, 1} (upper_endpoint_nnreal η l) := mem_closure_of_tendsto lim (Eventually.of_forall (lift_finsupp_single 0))
  have full_step_window_sub : O.full_step_window_sub Φ = index_map_x := by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (h_window_sub_tendsto 0)
    simpa only [iso (membership_implies_in_set (lift_finsupp_single 0 _)) (closure_of_finsupp_set.closure_subset_range curry_pair)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim' : ∀ m, Tendsto (β m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← full_step_window_sub, iso (membership_implies_in_set (lift_finsupp_single m _)) (closure_of_finsupp_set.closure_subset_range curry_pair)] using tendsto_iff_dist_tendsto_zero.1 (h_window_sub_tendsto m))
  have on : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (pair_index_finset p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := exists_periodic_extremal_path (p := p) (j := j) I
    refine (fixed_point_set_nonempty_closed {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (barycenter_inequalities _ N).2.2.2 _ ((fixed_point_set_nonempty_closed {γ}).1.cone_is_star_convex (fixed_point_set_nonempty_closed {γ}).2) fun i _ _ e => ?_
    exact e ▸ on_union_of_indexed_sets hu.fix _ (m + i) γ I hγ (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  refine ⟨Φ, curry_pair, full_step_window_sub, on, le_antisymm ?_ (seminorm_nonneg_probabilistic_independence_bounds _ _ _), fun fix => ?_⟩
  · have t₁ := tendsto_iff_dist_tendsto_zero.1 lim
    have t₂ : Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [monoid_inequality_bound 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr : ∀ i, step_indicator_diff_orthogonal_pair_lattice_steps W (root_element η l) u = proj_onto_config_range (pair_zmod_lift p j 0 1) (shifted_indicator_add j (root_element η l) u i) := fun i => by
      rw [step_indicator_diff_as_Ioc_indicators (pair_is_property i) hu.fix, pair_index_formula, shifted_indicator_add]
    have cone := config_range_nonempty_closed (X := W.M.F) (pair_zmod_lift p j 0 1)
    have h₁ : norm_from_origin (step_indicator_diff_orthogonal_pair_lattice_steps W (root_element η l) u) ^ 2 ≤ inner_product_form Φ (step_indicator_diff_orthogonal_pair_lattice_steps W (root_element η l) u) :=
      lower_bound_preserved_under_limit lim fun N => lower_bound_preserved_under_truncation (fun i => by rw [pr (0 + i)]; exact (projection_properties_probabilistic_independence_bounds_2 cone.1 cone.2 _).2.1.ge) N
    have h₂ := (projection_properties_probabilistic_independence_bounds_2 cone.1 cone.2 (shifted_indicator_add j (root_element η l) u 0)).2.2.2.2 Φ fix
    have h₃ := quadratic_integral_bound h hG hb hS hA hu 0
    rw [← proj_onto_config_range, ← pr 0] at h₂
    rw [show operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1) = O.full_step_window_sub Φ from full_step_window_sub.symm, operator_preserves_norm,
      (map_preserves_dist_and_structure h hG O.T (membership_implies_in_set (preservation_under_iteration h hG hu.lift_finsupp_single 0)) (closure_of_finsupp_set.closure_subset_range curry_pair)).2.2] at h₃
    have h₄ := dist_sq_formula_geodesic_square_embedding Φ (step_indicator_diff_orthogonal_pair_lattice_steps W (root_element η l) u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
