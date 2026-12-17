module

public import Proofs.height_function_structure
public import Proofs.field_isometry_condition
public import Proofs.bilinear_form_lipschitz_bounds
public import Proofs.lattice_bilinear_reduction
public import Proofs.lattice_eval_orthogonal
public import Proofs.isometry_predicate_property
public import Proofs.reduction_map_monotonicity
public import Proofs.reduction_map_commutes
public import Proofs.periodic_sequence_growth
public import Proofs.sqrt_height_distance_bounds
public import Proofs.step_integral_minimizer
public import Proofs.lattice_step_functions

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.dense_embedding_data.prime_element_transform_preservation
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L}
  (S : dense_embedding_data h c p)

theorem pairing_inequality_dual {u u' : h.W.M.F} (hu : field_galois_approximation.field_surj_onto h u) (hu' : field_galois_approximation.field_surj_onto h u') (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u')
    (y : h.W.M.F) : inner_product_form (S.residual_map u) (S.residual_map y) ≤ -inner_product_form u' y := by
  have hu0 := field_galois_approximation.field_surj_onto.F_map_mean_zero hu
  have h_u_prime_ne_zero := field_galois_approximation.field_surj_onto.F_map_mean_zero hu'
  have hmM : top_val (h.W.M.Sub Unit) = 1 := S.pair_equiv_fin_mul.sub_unit_trivial
  have h_abs_m_eq : top_val (S.R.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact S.res.top_val_eq_one_2
  have step_mean_zero_15 : (S.res.field_map u).step_mean = 0 := (reduction_data_field_valuation_galois.restriction_preserves_invariants S.res u).1.trans hu0
  have pt : ∀ U : h.W.M.Sub Unit, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (S.res.red U)) (S.res.field_map u) ≤ -inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule U) u' := by
    intro U
    have e := bilinear_form_reduction_general S.res u U
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨x', hx', rfl⟩ := hu'
    have hl := S.line x x' hx hx' h_le_two_s_minus_t (S.pair_equiv_fin_mul.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule U)) (S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (step_function_structure_entropy_decomposition_determinant.of_submodule U) (step_function_structure_entropy_decomposition_determinant.of_submodule U)).2.1
    have choice_a_n1_bound := (S.pair_equiv_fin_mul.inner_product_and_distance_inequality (h.W.F x') (step_function_structure_entropy_decomposition_determinant.of_submodule U)).1
    have c1 := step_function_structure_entropy_decomposition_determinant.proj_mul_sub h_abs_m_eq (S.res.field_map (h.W.F x)) (step_function_structure_entropy_decomposition_determinant.of_submodule (S.res.red U))
    have c2 := step_function_structure_entropy_decomposition_determinant.proj_mul_sub hmM (h.W.F x') (step_function_structure_entropy_decomposition_determinant.of_submodule U)
    rw [step_mean_zero_15, zero_mul, sub_zero] at c1
    rw [h_u_prime_ne_zero, zero_mul, sub_zero] at c2
    rw [inner_symm_normed_cone_structure (step_function_structure_entropy_decomposition_determinant.of_submodule (S.res.red U)), inner_symm_normed_cone_structure (step_function_structure_entropy_decomposition_determinant.of_submodule U)]
    change S.pair_equiv_fin_mul.b (h.W.F x) (S.pair_equiv_fin_mul.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule U)) + S.pair_equiv_fin_mul.b (h.W.F x') (S.pair_equiv_fin_mul.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule U)) ≤ 0 at hl
    linarith
  have ftop : inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (S.res.red ⊤)) (S.res.field_map u) = 0 := by
    rw [S.res.red_preserves_top_additive_combinatorics_sieve, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm, step_mean_zero_15]
  have adjoin_composition_surjective_valuation_comap_integrality : -inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (⊤ : h.W.M.Sub Unit)) u' = 0 := by
    rw [step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm, h_u_prime_ne_zero, neg_zero]
  have fin : ∀ z : h.W.M.F, (Set.range z.step).Finite → inner_product_form (S.res.field_map u) (S.res.field_map z) ≤ -inner_product_form u' z := by
    intro z hz
    have e1 : step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (fun T => inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule T) (S.res.field_map u)) (S.res.field_map z) =
        step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (fun T => inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (S.res.red T)) (S.res.field_map u)) z := by
      unfold step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps
      simp only [reduction_data_field_valuation_galois.red_step_commutes, S.res.red_preserves_top_additive_combinatorics_sieve]
    have e2 : step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (fun T => -inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule T) u') z = -step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (fun T => inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule T) u') z := by
      unfold step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps
      have hr : ∀ a : ℝ, -inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (z.step a)) u' - -inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ⊤) u' =
          -(inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (z.step a)) u' - inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ⊤) u') := fun a => by ring
      simp_rw [hr]
      rw [MeasureTheory.integral_neg, MeasureTheory.integral_neg]
      ring
    have hm := step_integral_minimizer.monotone_comparison_step_integral_minimizer (f := fun T => inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (S.res.red T)) (S.res.field_map u))
      (g := fun T => -inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule T) u')
      (by simp only [reduction_data_field_valuation_galois.red_of_bot_is_bot, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties])
      (by simp only [step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties, neg_zero]) hz
      (fun a _ => pt (z.step a)) (fun a _ => by simp only [ftop, adjoin_composition_surjective_valuation_comap_integrality, sub_zero]; exact pt (z.step a))
    rw [inner_symm_normed_cone_structure (S.res.field_map u), step_function_structure_entropy_decomposition_determinant.eval_as_sup_over_principal_ideals, e1, inner_symm_normed_cone_structure u', step_function_structure_entropy_decomposition_determinant.eval_as_sup_over_principal_ideals, ← e2]
    exact hm
  show inner_product_form (S.res.field_map u) (S.res.field_map y) ≤ -inner_product_form u' y
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := norm_from_origin u + norm_from_origin u' + 1 with hK
  have hK0 : 0 < K := by have := norm_nonneg_normed_cone_structure_3 u; have := norm_nonneg_normed_cone_structure_3 u'; positivity
  obtain ⟨y₀, hy₀, hfin⟩ := Metric.dense_iff.mp step_function_structure_entropy_decomposition_determinant.finite_range_step_dense_orthogonal_pair_lattice_steps_3 y (ε / K) (div_pos hε hK0)
  have hd : dist y₀ y < ε / K := hy₀
  have moller_character_formula : 0 ≤ dist y₀ y := dist_nonneg
  have h0 := fin y₀ hfin
  have h1 := additive_combinatorics_sieve.inner_lipschitz_in_second_arg (S.res.field_map y) (S.res.field_map y₀) (S.res.field_map u)
  have hdr : dist (S.res.field_map y) (S.res.field_map y₀) ≤ dist y₀ y := by
    rw [dist_comm y₀]; exact reduction_data_field_valuation_galois.dist_nonexpanding_under S.res y y₀
  rw [(reduction_data_field_valuation_galois.restriction_preserves_invariants S.res u).2] at h1
  have h2 := additive_combinatorics_sieve.inner_lipschitz_in_second_arg y y₀ u'
  rw [dist_comm y y₀] at h2
  have norm_sq_eq_3 := norm_nonneg_normed_cone_structure_3 u
  have h3 : dist (S.res.field_map y) (S.res.field_map y₀) * norm_from_origin u ≤ dist y₀ y * norm_from_origin u := mul_le_mul_of_nonneg_right hdr norm_sq_eq_3
  have h4 : dist y₀ y * K ≤ ε := by
    have := mul_le_mul_of_nonneg_left hd.le hK0.le
    rw [mul_div_cancel₀ _ hK0.ne'] at this
    linarith [mul_comm K (dist y₀ y)]
  rw [inner_symm_normed_cone_structure (S.res.field_map u) (S.res.field_map y), inner_symm_normed_cone_structure (S.res.field_map u) (S.res.field_map y₀)] at *
  rw [inner_symm_normed_cone_structure u' y, inner_symm_normed_cone_structure u' y₀] at *
  have h5 : dist y₀ y * K = dist y₀ y * norm_from_origin u + dist y₀ y * norm_from_origin u' + dist y₀ y := by rw [hK]; ring
  have h_coeff_eq_5 : inner_product_form (S.res.field_map y) (S.res.field_map u) - inner_product_form (S.res.field_map y₀) (S.res.field_map u) ≤
      dist (S.res.field_map y) (S.res.field_map y₀) * norm_from_origin u := h1
  have h2' : inner_product_form y u' - inner_product_form y₀ u' ≤ dist y₀ y * norm_from_origin u' := h2
  have k_nonneg : inner_product_form (S.res.field_map y₀) (S.res.field_map u) ≤ -inner_product_form y₀ u' := h0
  have s1 : inner_product_form (S.res.field_map y) (S.res.field_map u) ≤ inner_product_form (S.res.field_map y₀) (S.res.field_map u) + dist y₀ y * norm_from_origin u := by
    linarith [h_coeff_eq_5, h3]
  have s2 : -inner_product_form y₀ u' ≤ -inner_product_form y u' + dist y₀ y * norm_from_origin u' := by linarith [h2']
  have main_theorem_chain_2_main_implication_chains : dist y₀ y * norm_from_origin u + dist y₀ y * norm_from_origin u' ≤ ε := by linarith [h4, h5, moller_character_formula]
  show inner_product_form (S.res.field_map y) (S.res.field_map u) ≤ -inner_product_form y u' + ε
  linarith [s1, s2, main_theorem_chain_2_main_implication_chains, k_nonneg]

theorem map_preserves_pairing_lattice_pairing_reduction {u u' : h.W.M.F} (hu : field_galois_approximation.field_surj_onto h u) (hu' : field_galois_approximation.field_surj_onto h u') (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u') :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.residual_map u) (S.residual_map u') := by
  have boolean_component_weight : inner_product_form (S.res.field_map u) (S.res.field_map u') ≤ -inner_product_form u' u' := pairing_inequality_dual S hu hu' h_le_two_s_minus_t u'
  have hk := (h_le_two_s_minus_t.step_partition_characterization u').1 h_le_two_s_minus_t.between_self
  unfold reduction_data_field_valuation_galois.field_map at boolean_component_weight
  have key := (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved (S.res.red (κ := Unit)) (fun U => S.res.preserves_lattice_configuration_box_element U) S.res.red_preserves_top_additive_combinatorics_sieve u u').1
  have e : inner_product_form (step_function_structure_entropy_decomposition_determinant.map_step_function (S.res.red (κ := Unit)) (fun U => S.res.preserves_lattice_configuration_box_element U) S.res.red_preserves_top_additive_combinatorics_sieve u)
      (step_function_structure_entropy_decomposition_determinant.map_step_function (S.res.red (κ := Unit)) (fun U => S.res.preserves_lattice_configuration_box_element U) S.res.red_preserves_top_additive_combinatorics_sieve u') = inner_product_form u u' := by
    rw [inner_symm_normed_cone_structure u' u] at hk
    linarith
  show step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.res.field_map u) (S.res.field_map u')
  unfold reduction_data_field_valuation_galois.field_map
  exact h_le_two_s_minus_t.map_step_function _ _ _ (step_function_structure_entropy_decomposition_determinant.norm_eq_implies_dist_eq _ _ _ e)

theorem map_preserves_kernel_and_addition {u u' y : h.W.M.F} (hu : field_galois_approximation.field_surj_onto h u) (hu' : field_galois_approximation.field_surj_onto h u') (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u')
    (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' y) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (S.residual_map u) (S.residual_map u') (S.residual_map y) ∧ inner_product_form (S.residual_map y) (S.residual_map u) = inner_product_form y u ∧
      S.residual_map (y ⊞₂ u) = S.residual_map y ⊞₂ S.residual_map u := by
  have hr : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.res.field_map u) (S.res.field_map u') := map_preserves_pairing_lattice_pairing_reduction S hu hu' h_le_two_s_minus_t
  show step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (S.res.field_map u) (S.res.field_map u') (S.res.field_map y) ∧ inner_product_form (S.res.field_map y) (S.res.field_map u) = inner_product_form y u ∧
    S.res.field_map (y ⊞₂ u) = S.res.field_map y ⊞₂ S.res.field_map u
  unfold reduction_data_field_valuation_galois.field_map at hr ⊢
  have key : ∀ a b : h.W.M.F, inner_product_form a b ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.map_step_function (S.res.red (κ := Unit)) (fun U => S.res.preserves_lattice_configuration_box_element U) S.res.red_preserves_top_additive_combinatorics_sieve a)
      (step_function_structure_entropy_decomposition_determinant.map_step_function (S.res.red (κ := Unit)) (fun U => S.res.preserves_lattice_configuration_box_element U) S.res.red_preserves_top_additive_combinatorics_sieve b) :=
    fun a b => (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ (fun U => S.res.preserves_lattice_configuration_box_element U) S.res.red_preserves_top_additive_combinatorics_sieve a b).1
  have transition_matrix_existence := (h_le_two_s_minus_t.step_partition_characterization y).1 hk
  have hle := hr.determinant_increases_distance (step_function_structure_entropy_decomposition_determinant.map_step_function (S.res.red (κ := Unit)) (fun U => S.res.preserves_lattice_configuration_box_element U) S.res.red_preserves_top_additive_combinatorics_sieve y)
  have h1 := key y u
  have h2 := key y u'
  have hip : inner_product_form (step_function_structure_entropy_decomposition_determinant.map_step_function (S.res.red (κ := Unit)) (fun U => S.res.preserves_lattice_configuration_box_element U) S.res.red_preserves_top_additive_combinatorics_sieve y)
      (step_function_structure_entropy_decomposition_determinant.map_step_function (S.res.red (κ := Unit)) (fun U => S.res.preserves_lattice_configuration_box_element U) S.res.red_preserves_top_additive_combinatorics_sieve u) = inner_product_form y u := by linarith
  refine ⟨(hr.step_partition_characterization _).2 (by linarith), hip, ?_⟩
  exact step_function_structure_entropy_decomposition_determinant.norm_preserving_implies_add_hom _ (fun U => S.res.preserves_lattice_configuration_box_element U) S.res.red_preserves_top_additive_combinatorics_sieve y u hip

end spectral_character_approximation.dense_embedding_data.prime_element_transform_preservation
