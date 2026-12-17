module
public import Proofs.conditional_independence_swap
public import Proofs.field_independence_counting_2
public import Proofs.witt_vector_basis_kernel
public import Proofs.field_independence_counting
public import Proofs.cone_convex_distance_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem field_sum_inequality_bound (hH : uniform_nonempty_property L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : place_type_measure_minkowski_constructions L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.is_admissible_packing N), (∀ α, K.good_norm_condition (N α)) →
    ∀ AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q w.D (N α), uniform_random_variable (fun o α => AuxiliaryDataStructure α o) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      ∑ α, (t α : ℝ) * (single_weight_integral_sum 1 (auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) - sc.T ^ (-4 : ℤ)) ≤
        inner_product_form (w.field_map p (K.U.combine_x N hN AuxiliaryDataStructure)) (matrix_patch (w.A.res p.1.P) (fun α => compose_projection_inclusion p (AuxiliaryDataStructure α)) t) := by
  obtain ⟨c₁, h₁⟩ := field_independence_counting.main_lower_bound_existence_field_independence_counting hH
  refine ⟨c₁, fun c hc cF w sc g r_val σ p κ _ _ K N _ hN depth_bound_hypothesis AuxiliaryDataStructure hU t _ => ?_⟩
  have key := h₁ c hc cF w sc g r_val σ p κ K N hN depth_bound_hypothesis AuxiliaryDataStructure hU
  calc ∑ α, (t α : ℝ) * (single_weight_integral_sum 1 (auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) - sc.T ^ (-4 : ℤ))
      ≤ ∑ α, (t α : ℝ) * inner_product_form (w.field_map p (K.U.combine_x N hN AuxiliaryDataStructure)) (kernel_quotient_path_construction (w.A.res p.1.P) (compose_projection_inclusion p (AuxiliaryDataStructure α))) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (key α) (t α).coe_nonneg
    _ = ∑ α, inner_product_form (t α • kernel_quotient_path_construction (w.A.res p.1.P) (compose_projection_inclusion p (AuxiliaryDataStructure α))) (w.field_map p (K.U.combine_x N hN AuxiliaryDataStructure)) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [inner_smul_left_nnreal, inner_symm_normed_cone_structure]
    _ ≤ inner_product_form (span_of_finset_pairwise Finset.univ fun α => t α • kernel_quotient_path_construction (w.A.res p.1.P) (compose_projection_inclusion p (AuxiliaryDataStructure α)))
          (w.field_map p (K.U.combine_x N hN AuxiliaryDataStructure)) :=
        additive_combinatorics_sieve.Cone.cone_integral_bounds.norm_finset_sum_lower_bound _ _ _
    _ = inner_product_form (w.field_map p (K.U.combine_x N hN AuxiliaryDataStructure)) (matrix_patch (w.A.res p.1.P) (fun α => compose_projection_inclusion p (AuxiliaryDataStructure α)) t) := by
        rw [inner_symm_normed_cone_structure]; rfl

theorem field_single_index_bound (hH : uniform_nonempty_property L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : place_type_measure_minkowski_constructions L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.is_admissible_packing N), (∀ α, K.good_norm_condition (N α)) →
    ∀ (AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q w.D (N α)) (n_ne_zero_2 : ℕ) [NeZero n_ne_zero_2] (X : product_finite_type → vec_mod_q w.D (N α₀))
      (Y : product_finite_type → vec_mod_q w.D n_ne_zero_2), K.good_norm_condition n_ne_zero_2 → n_ne_zero_2 * K.Γ ≤ N α₀ →
      uniform_random_variable (fun o => ((fun α : {α // α ≠ α₀} => AuxiliaryDataStructure α o), X o, Y o)) →
    ∀ u : 𝓞 L, p.1.ι u ≠ 0 → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
      AuxiliaryDataStructure α₀ = w.elementary_row_map 1 X (fun o => u * w.twisted_module_map 1 Y o) →
      inner_product_form (w.field_map p (K.U.combine_x N hN AuxiliaryDataStructure)) (kernel_quotient_path_construction (w.A.res p.1.P) X) ≤ 6 * (4 * sc.T ^ (-9 : ℤ)) * √sc.T := by
  obtain ⟨c₁, hR⟩ := coordinate_update_distance_bound hH
  obtain ⟨c₃, one_point_weighted_sum_probabilistic_independence_bounds⟩ := field_independence_counting.main_counting_bound_field_independence_counting hH
  refine ⟨max c₁ c₃, fun c hc cF w sc g r_val σ p κ _ _ K α₀ N _ hN depth_bound_hypothesis AuxiliaryDataStructure n_ne_zero_2 _ X Y ih_result _ hU u hu _ h_approx_cond_14 => ?_⟩
  obtain ⟨h_intro_54, h_ae_linear⟩ := field_independence_counting.independence_and_surjectivity_criterion K α₀ N depth_bound_hypothesis AuxiliaryDataStructure n_ne_zero_2 X Y ih_result hU u hu h_approx_cond_14
  have hXY : uniform_random_variable (fun o => (X o, Y o)) := uniform_random_variable.snd hU
  have h_x_le_u : uniform_random_variable X := uniform_random_variable.fst_2 hXY
  have h_remainder_5 : uniform_random_variable (fun o => fun α : {α // α ≠ α₀} => AuxiliaryDataStructure α o) := uniform_random_variable.fst_2 hU
  have h_coeff_map_eq : Indep (fun o => fun α : {α // α ≠ α₀} => AuxiliaryDataStructure α o) X :=
    (uniform_random_variable.indep_2 hU).mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  obtain ⟨L₀, h_aux_12, -, h_goal_2, hdist⟩ :=
    hR c (le_of_max_le_left hc) cF w sc g r_val σ p κ K α₀ N hN depth_bound_hypothesis AuxiliaryDataStructure h_intro_54 X h_x_le_u.1 h_ae_linear
  have h0 := one_point_weighted_sum_probabilistic_independence_bounds c (le_of_max_le_right hc) cF w sc g r_val σ p κ K α₀ N hN depth_bound_hypothesis AuxiliaryDataStructure X h_x_le_u h_remainder_5 h_coeff_map_eq L₀ h_aux_12 h_goal_2
  set y := w.field_map p (K.U.combine_x N hN AuxiliaryDataStructure)
  set y' := w.field_map p (K.U.combine_x N hN (Function.update AuxiliaryDataStructure α₀ L₀))
  set F := kernel_quotient_path_construction (w.A.res p.1.P) X
  have h_red : norm_from_origin F ≤ √sc.T := by
    have h1 : norm_from_origin F ^ 2 = Real.log (Fintype.card (vec_mod_q w.D (N α₀))) := by
      rw [norm_sq_W_eq_H h_x_le_u.1, h_x_le_u.H]
    have h2 : Real.log (Fintype.card (vec_mod_q w.D (N α₀))) ≤ sc.T := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      have hs := (depth_bound_hypothesis α₀).2.2.2
      have : r_val ≤ sc.T := by
        rw [K.T_eq]; exact le_self_pow₀ (by linarith [K.h_lower_bound_25]) (by norm_num)
      linarith
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 F), h1]
    exact Real.sqrt_le_sqrt h2
  have hsub : inner_product_form F y - inner_product_form F y' ≤ norm_from_origin F * dist y y' := inner_lipschitz_in_second_arg F y y'
  have hd : dist y y' ≤ 6 * (4 * sc.T ^ (-9 : ℤ)) := by rw [dist_comm]; exact hdist
  rw [inner_symm_normed_cone_structure F y, inner_symm_normed_cone_structure F y'] at hsub
  calc inner_product_form y F ≤ inner_product_form y' F + norm_from_origin F * dist y y' := by linarith
    _ ≤ 0 + √sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) :=
        add_le_add h0 (mul_le_mul h_red hd dist_nonneg         (Real.sqrt_nonneg _))
    _ = 6 * (4 * sc.T ^ (-9 : ℤ)) * √sc.T := by ring

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
