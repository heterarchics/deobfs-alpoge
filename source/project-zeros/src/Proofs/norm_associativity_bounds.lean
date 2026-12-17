module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.inner_product_boxplus_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.norm_associativity_integrability

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

section Cone

variable {E : Type*} [MetricSpace E] [normed_smul_metric_space E] [katet_metric_space E]

theorem norm_eq_dist_zero_norm_associativity_integrability (p : E) : norm_from_origin p = dist p 0 := by
  rw [← dist_op_right (0 : E) p, midpoint_zero_left, dist_comm]

theorem weight_subadditive_binary (p r : E) : norm_from_origin (p ⊞₂ r) ≤ norm_from_origin p + norm_from_origin r := by
  have h := op_lipschitz p r (0 : E) 0
  rw [op_zero_right] at h
  simpa only [← norm_eq_dist_zero_norm_associativity_integrability] using h

theorem norm_squared_difference_bound (p r : E) :
    |norm_from_origin p ^ 2 - norm_from_origin r ^ 2| ≤ dist p r * (norm_from_origin p + norm_from_origin r) := by
  have h : |norm_from_origin p - norm_from_origin r| ≤ dist p r := by
    rw [norm_eq_dist_zero_norm_associativity_integrability p, norm_eq_dist_zero_norm_associativity_integrability r]
    exact abs_dist_sub_le p r 0
  have e : norm_from_origin p ^ 2 - norm_from_origin r ^ 2 = (norm_from_origin p - norm_from_origin r) * (norm_from_origin p + norm_from_origin r) := by ring
  rw [e, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _))]
  exact mul_le_mul_of_nonneg_right h (add_nonneg (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _))

theorem associativity_defect_bounds (f g Θ : E) :
    dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 2 * (inner_product_form (f ⊞₂ g) Θ - inner_product_form f Θ - inner_product_form g Θ) ∧
    |inner_product_form f (g ⊞₂ Θ) - inner_product_form f g - inner_product_form f Θ - (inner_product_form (f ⊞₂ g) Θ - inner_product_form f Θ - inner_product_form g Θ)| ≤
      dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) * (norm_from_origin ((f ⊞₂ g) ⊞₂ Θ) + norm_from_origin (f ⊞₂ (g ⊞₂ Θ))) / 2 := by
  have n1 := norm_sq_expansion (f ⊞₂ g) Θ
  have norm_add_sq_inst := norm_sq_expansion f g
  have composite_ceil := norm_sq_expansion f (g ⊞₂ Θ)
  have h_norm_add_sq := norm_sq_expansion g Θ
  have i_two_ge_one := additive_pairing ((f ⊞₂ g) ⊞₂ Θ) f (g ⊞₂ Θ)
  have alpha_plus_three_le_two_pow_i_two := additive_pairing f (f ⊞₂ g) Θ
  have e2 := inner_product_identities.inner_op_left f g
  have index_type_d_lower_bound_one := additive_pairing (g ⊞₂ Θ) (f ⊞₂ g) Θ
  have k_times_index_type_d_bounded_by := additive_pairing (g ⊞₂ Θ) f g
  have bounded_rational_projection_from_linear_map := inner_product_identities.inner_op_left g Θ
  have bounded_height_and_index_main_implication : inner_product_form Θ (g ⊞₂ Θ) = norm_from_origin Θ ^ 2 + inner_product_form Θ g := by
    rw [op_commutativity g Θ]; exact inner_product_identities.inner_op_left Θ g
  have c1 := inner_symm_normed_cone_structure ((f ⊞₂ g) ⊞₂ Θ) f
  have c2 := inner_symm_normed_cone_structure ((f ⊞₂ g) ⊞₂ Θ) (g ⊞₂ Θ)
  have matrix_divisibility_implies_subspace_preservation := inner_symm_normed_cone_structure (g ⊞₂ Θ) f
  have four_element_fin_vector := inner_symm_normed_cone_structure (g ⊞₂ Θ) g
  have linear_bound_coefficient := inner_symm_normed_cone_structure (g ⊞₂ Θ) Θ
  have main_result_9 := inner_symm_normed_cone_structure Θ g
  have hd := dist_sq_expansion_normed_cone_structure ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ))
  refine ⟨by linarith, ?_⟩
  have hA : inner_product_form f (g ⊞₂ Θ) - inner_product_form f g - inner_product_form f Θ - (inner_product_form (f ⊞₂ g) Θ - inner_product_form f Θ - inner_product_form g Θ) =
      (norm_from_origin (f ⊞₂ (g ⊞₂ Θ)) ^ 2 - norm_from_origin ((f ⊞₂ g) ⊞₂ Θ) ^ 2) / 2 := by
    rw [n1, norm_add_sq_inst, composite_ceil, h_norm_add_sq]; ring
  rw [hA, abs_div, abs_two]
  have h3 := norm_squared_difference_bound (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ)
  rw [dist_comm, add_comm] at h3
  exact div_le_div_of_nonneg_right h3 (by norm_num)

theorem near_associativity_error_bound (f g Θ : E) {K δ : ℝ} (hf : norm_from_origin f ≤ K) (hg : norm_from_origin g ≤ K) (hΘ : norm_from_origin Θ ≤ K)
    (hδ : inner_product_form (f ⊞₂ g) Θ - inner_product_form f Θ - inner_product_form g Θ ≤ δ) :
    |inner_product_form (f ⊞₂ Θ) (g ⊞₂ Θ) - inner_product_form f g - inner_product_form f Θ - inner_product_form g Θ - norm_from_origin Θ ^ 2| ≤
      δ + 3 * K * √(2 * δ) + (δ + K * √(2 * δ)) + 4 * K * √(2 * (δ + K * √(2 * δ))) := by
  have hK : 0 ≤ K := (norm_nonneg_normed_cone_structure_3 f).trans hf
  obtain ⟨d1, a1⟩ := associativity_defect_bounds f g Θ
  obtain ⟨d2, a2⟩ := associativity_defect_bounds (g ⊞₂ Θ) f Θ
  have h_delta_nonneg_3 : 0 ≤ inner_product_form (f ⊞₂ g) Θ - inner_product_form f Θ - inner_product_form g Θ := by
    have := additive_pairing Θ f g
    rw [inner_symm_normed_cone_structure Θ f, inner_symm_normed_cone_structure Θ g, inner_symm_normed_cone_structure Θ (f ⊞₂ g)] at this
    linarith
  have hs1 := Real.sqrt_nonneg (2 * δ)
  have hD1 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ≤ √(2 * δ) := by
    rw [← Real.sqrt_sq (dist_nonneg (x := (f ⊞₂ g) ⊞₂ Θ) (y := f ⊞₂ (g ⊞₂ Θ)))]
    exact Real.sqrt_le_sqrt (by linarith)
  have hP1 : norm_from_origin ((f ⊞₂ g) ⊞₂ Θ) ≤ 3 * K := by
    have := weight_subadditive_binary (f ⊞₂ g) Θ; have := weight_subadditive_binary f g; linarith
  have hP2 : norm_from_origin (f ⊞₂ (g ⊞₂ Θ)) ≤ 3 * K := by
    have := weight_subadditive_binary f (g ⊞₂ Θ); have := weight_subadditive_binary g Θ; linarith
  have h_q_plus_one_bound : norm_from_origin (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ≤ 4 * K := by
    have := weight_subadditive_binary ((g ⊞₂ Θ) ⊞₂ f) Θ; have := weight_subadditive_binary (g ⊞₂ Θ) f
    have := weight_subadditive_binary g Θ; linarith
  have card_lower_bound_5 : norm_from_origin ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) ≤ 4 * K := by
    have := weight_subadditive_binary (g ⊞₂ Θ) (f ⊞₂ Θ); have := weight_subadditive_binary g Θ
    have := weight_subadditive_binary f Θ; linarith
  have e1 : |inner_product_form f (g ⊞₂ Θ) - inner_product_form f g - inner_product_form f Θ| ≤ δ + 3 * K * √(2 * δ) := by
    have hm : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) *
        (norm_from_origin ((f ⊞₂ g) ⊞₂ Θ) + norm_from_origin (f ⊞₂ (g ⊞₂ Θ))) ≤ √(2 * δ) * (6 * K) :=
      mul_le_mul hD1 (by linarith) (add_nonneg (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)) hs1
    rw [abs_le] at a1 ⊢
    constructor <;> nlinarith [a1.1, a1.2]
  have hδ1 : inner_product_form ((g ⊞₂ Θ) ⊞₂ f) Θ - inner_product_form (g ⊞₂ Θ) Θ - inner_product_form f Θ ≤ δ + K * √(2 * δ) := by
    have i_two_ge_one := inner_lipschitz_in_second_arg Θ (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ)
    have h_finrank_sum_eq : inner_product_form Θ ((f ⊞₂ g) ⊞₂ Θ) = norm_from_origin Θ ^ 2 + inner_product_form Θ (f ⊞₂ g) := by
      rw [op_commutativity (f ⊞₂ g) Θ]; exact inner_product_identities.inner_op_left Θ (f ⊞₂ g)
    have finrank_dual_sum : inner_product_form Θ (g ⊞₂ Θ) = norm_from_origin Θ ^ 2 + inner_product_form Θ g := by
      rw [op_commutativity g Θ]; exact inner_product_identities.inner_op_left Θ g
    have iterated_deriv_eq : norm_from_origin Θ * dist (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ) ≤ K * √(2 * δ) := by
      rw [dist_comm]; exact mul_le_mul hΘ hD1 dist_nonneg hK
    rw [op_commutativity (g ⊞₂ Θ) f, inner_symm_normed_cone_structure (f ⊞₂ (g ⊞₂ Θ)) Θ, inner_symm_normed_cone_structure (g ⊞₂ Θ) Θ, finrank_dual_sum, inner_symm_normed_cone_structure Θ g]
    rw [inner_symm_normed_cone_structure Θ (f ⊞₂ g)] at h_finrank_sum_eq
    linarith
  have delta_le_one_2 : 0 ≤ inner_product_form ((g ⊞₂ Θ) ⊞₂ f) Θ - inner_product_form (g ⊞₂ Θ) Θ - inner_product_form f Θ := by
    have := additive_pairing Θ (g ⊞₂ Θ) f
    rw [inner_symm_normed_cone_structure Θ (g ⊞₂ Θ), inner_symm_normed_cone_structure Θ f, inner_symm_normed_cone_structure Θ ((g ⊞₂ Θ) ⊞₂ f)] at this
    linarith
  have pfaffian_as_determinant_of_submatrix := Real.sqrt_nonneg (2 * (δ + K * √(2 * δ)))
  have local_cont_diff_congruence_2 : dist (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) ≤ √(2 * (δ + K * √(2 * δ))) := by
    rw [← Real.sqrt_sq (dist_nonneg (x := ((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) (y := (g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)))]
    exact Real.sqrt_le_sqrt (by linarith)
  have e2 : |inner_product_form (g ⊞₂ Θ) (f ⊞₂ Θ) - inner_product_form (g ⊞₂ Θ) f - inner_product_form (g ⊞₂ Θ) Θ| ≤
      (δ + K * √(2 * δ)) + 4 * K * √(2 * (δ + K * √(2 * δ))) := by
    have hm : dist (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) *
        (norm_from_origin (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) + norm_from_origin ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ))) ≤
          √(2 * (δ + K * √(2 * δ))) * (8 * K) :=
      mul_le_mul local_cont_diff_congruence_2 (by linarith) (add_nonneg (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)) pfaffian_as_determinant_of_submatrix
    rw [abs_le] at a2 ⊢
    constructor <;> nlinarith [a2.1, a2.2]
  have c1 := inner_symm_normed_cone_structure (f ⊞₂ Θ) (g ⊞₂ Θ)
  have c2 := inner_symm_normed_cone_structure (g ⊞₂ Θ) f
  have matrix_divisibility_implies_subspace_preservation : inner_product_form (g ⊞₂ Θ) Θ = norm_from_origin Θ ^ 2 + inner_product_form g Θ := by
    rw [inner_symm_normed_cone_structure, op_commutativity g Θ, inner_product_identities.inner_op_left, inner_symm_normed_cone_structure Θ g]
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

theorem inner_product_bound_via_center (j c Θ : E) (hc : inner_product_form c Θ = 0) :
    |inner_product_form j Θ| ≤ (dist (j ⊞₂ Θ) (c ⊞₂ Θ) * (norm_from_origin (j ⊞₂ Θ) + norm_from_origin (c ⊞₂ Θ)) + |norm_from_origin j ^ 2 - norm_from_origin c ^ 2|) / 2 := by
  have h := norm_squared_difference_bound (j ⊞₂ Θ) (c ⊞₂ Θ)
  rw [norm_sq_expansion j Θ, norm_sq_expansion c Θ, hc] at h
  have e : norm_from_origin j ^ 2 + norm_from_origin Θ ^ 2 + 2 * inner_product_form j Θ - (norm_from_origin c ^ 2 + norm_from_origin Θ ^ 2 + 2 * 0) =
      2 * inner_product_form j Θ + (norm_from_origin j ^ 2 - norm_from_origin c ^ 2) := by ring
  rw [e] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [neg_abs_le (norm_from_origin j ^ 2 - norm_from_origin c ^ 2), le_abs_self (norm_from_origin j ^ 2 - norm_from_origin c ^ 2)]

end Cone

section zeta_distance_bilinear_bounds

theorem integrability_a_b_over_mu {c d : ℕ → ℝ → ℝ≥0} (hc : ∀ m, Measurable (c m)) (hd : ∀ m, Measurable (d m))
    (hc1 : ∀ m μ, c m μ ≤ 1) (moller_column_decomposition : ∀ m μ, d m μ ≤ 1) {Y : ℝ} (hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < Y)
    (m : ℕ) : Integrable (fun μ => (c m μ : ℝ) * d m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine hg.mono' ?_ ?_
  · exact (((NNReal.continuous_coe.measurable.comp (hc m)).mul
      (NNReal.continuous_coe.measurable.comp (hd m))).div measurable_id).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := hμ
    have hnn : 0 ≤ (c m μ : ℝ) * d m μ / μ := div_nonneg (mul_nonneg (c m μ).2 (d m μ).2) hμ0.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases h : c m μ = 0
    · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
      exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
    · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs m μ h)]
      have h1 : (c m μ : ℝ) ≤ 1 := by exact_mod_cast hc1 m μ
      have h2 : (d m μ : ℝ) ≤ 1 := by exact_mod_cast moller_column_decomposition m μ
      rw [div_eq_mul_inv]
      calc (c m μ : ℝ) * d m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by gcongr
        _ = μ⁻¹ := by ring

theorem symmetric_in_b (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : weighted_integral_sum_additive_combinatorics_sieve n a b = weighted_integral_sum_additive_combinatorics_sieve n b a := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem midpoint_linearity {n : ℕ} {c a b : ℕ → ℝ → ℝ≥0}
    (h_deriv_intbl : ∀ m, Integrable (fun μ => (c m μ : ℝ) * a m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))))
    (pairing_le_b : ∀ m, Integrable (fun μ => (c m μ : ℝ) * b m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    weighted_integral_sum_additive_combinatorics_sieve n c ((1 / 2 : ℝ≥0) • (a + b)) = (weighted_integral_sum_additive_combinatorics_sieve n c a + weighted_integral_sum_additive_combinatorics_sieve n c b) / 2 := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * (((1 / 2 : ℝ≥0) • (a + b)) m μ : ℝ) / μ =
      1 / 2 * (∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * a m μ / μ) +
        1 / 2 * (∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * b m μ / μ) := by
    intro m
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((h_deriv_intbl m).const_mul _) ((pairing_le_b m).const_mul _)]
    congr 1
    funext μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_add]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun m _ => key m, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem log_bound_norm_associativity_integrability {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {Q : ℕ} [NeZero Q] {c : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc Q c) {Z : product_finite_type → ZMod Q} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) : weighted_integral_sum_additive_combinatorics_sieve sc.n c c ≤ sc.n * Real.log sc.Y := by
  obtain ⟨P, h_weighted_homog_sum, -⟩ := prime_weight_structure.weight_exception_sum_bound.exists sc.ω (J.names Z one_point_weighted_sum_probabilistic_independence_bounds) sc.epsilon_lt_one
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.prime_lower_bound_2 P h_weighted_homog_sum
  have h_r_bound_le_qy : 1 ≤ sc.Y := by linarith [(sc.scaled_component_has P h_weighted_homog_sum).2]
  have hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
    ⟨(J.supp m μ h').1, by linarith [(J.supp m μ h').2, (sc.scaled_component_has P h_weighted_homog_sum).1, (sc.scaled_component_has P h_weighted_homog_sum).2]⟩
  exact self_bound_by_log J.iterative_join.1 J.le_one h_r_bound_le_qy hs

end zeta_distance_bilinear_bounds

end spectral_character_approximation.zmod_equidistribution_main.norm_associativity_integrability
