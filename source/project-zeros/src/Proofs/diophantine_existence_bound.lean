module

public import Proofs.box_surjectivity_constructions
public import Proofs.energy_estimate_sieve
public import Proofs.admissible_parameters
public import Proofs.sieve_exponential_sum_identities
public import Proofs.energy_bound_decay
public import Proofs.step_function_evaluation
public import Proofs.cone_approximation_bounds_2
public import Proofs.approx_bound_branch_decomp
public import Proofs.cone_evaluation_bounds_2
public import Proofs.cone_relation_decomposition
public import Proofs.shifted_convolution_lifts
public import Proofs.cone_line_nondegeneracy
public import Proofs.norm_transfer_embedding

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.diophantine_existence_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions spectral_character_approximation.cone_approximation_bounds_2

theorem main_existence_diophantine_bound : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {Θ : ℝ}
    {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ}
    {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ},
    hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t → filter_condition_structure c Θ sc h η (Fintype.card σ) → (m : ℝ) ≤ Θ →
    sc.T ^ c ≤ (t : ℝ) → weight_nonvanishing_condition_admissible_function_sieve a ν Hn wi →
    ∀ π, main_density_condition w sc ν a wi t (approx_bound_fn h η (step_indicator_matrix A f) (e.up π)) (approx_bound_fn h η (step_indicator_matrix A f) (e.lo π))
      (approx_bound_fn h η (construct_energy_bound e h η lam A f) (e.up π)) (approx_bound_fn h η (construct_energy_bound e h η lam A f) (e.lo π))
      (Θ * Real.sqrt η / 2) := by
  refine ⟨1, ?_⟩
  intro w sc h η m k₀ k₁ Θ σ Pl h_pl_type _ _ _ _ e f A q a k ν Hn J ϖ lam t wi hH h_infimum_bound_2 h_m_le_theta h_tendsto_2 h_bound_65 π
  classical
  have h_cc_nonzero : 0 < η := hH.h_eta_pos_4
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast hH.good_regime_t_positive
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := lt_of_lt_of_le height_of_finite_family_nonneg hH.neighborhood_ordering_transitivity
  have h_defect_lower_bound : 1 ≤ Θ := by
    have implies_chain_step : (3 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hH.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
    have h_ratio_bound_6 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hl : 1 ≤ Real.log sc.T := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith
    linarith [h_infimum_bound_2.base_log_T_leq_log_hT]
  have eta_le_one : η ≤ 1 := by
    have h1 := h_infimum_bound_2.eta_bound_7
    have h2 : Θ ^ (-((1 : ℕ) : ℝ)) ≤ 1 := by
      rw [Nat.cast_one, Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ h_defect_lower_bound
    linarith
  have k_at_least_three : 3 ≤ k := hH.cur_k_pow_60_le_T
  have hA2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.bound_A_jR_ge_R
  have hsa : decreasing_truncated_sequence_prop sc.n (approx_bound_fn h η (step_indicator_matrix A f) (e.up π)) :=
    property_upward_closed (grid_function_type.S_is (hH.ok _) h η) hH.m_leq_D_n
  have group_action_jet_smoothness : decreasing_truncated_sequence_prop sc.n (approx_bound_fn h η (step_indicator_matrix A f) (e.lo π)) :=
    property_upward_closed (grid_function_type.S_is (hH.ok _) h η) hH.m_leq_D_n
  have hX : decreasing_truncated_sequence_prop sc.n (approx_bound_fn h η (construct_energy_bound e h η lam A f) (e.up π)) :=
    property_upward_closed (grid_function_type.S_is (constructed_energy_bound_satisfies_parameter_constraints hH _) h η) hH.m_leq_D_n
  have hY : decreasing_truncated_sequence_prop sc.n (approx_bound_fn h η (construct_energy_bound e h η lam A f) (e.lo π)) :=
    property_upward_closed (grid_function_type.S_is (constructed_energy_bound_satisfies_parameter_constraints hH _) h η) hH.m_leq_D_n
  have hint : ∀ j μ, approx_bound_fn h η (step_indicator_matrix A f) (e.lo π) j μ ≤ approx_bound_fn h η (step_indicator_matrix A f) (e.up π) j μ ∧
      approx_bound_fn h η (step_indicator_matrix A f) (e.up π) (j + 1) μ ≤ approx_bound_fn h η (step_indicator_matrix A f) (e.lo π) j μ := by
    intro j μ
    rcases le_or_gt μ 0 with hμ | hμ
    · simp [zero_case_nonpositive_mu _ hμ]
    · rw [of_eval_2 _ _ hμ, of_eval_2 _ _ hμ, of_eval_2 _ _ hμ]
      obtain ⟨p1, p2⟩ := hH.span_abbrev π (⌈Real.log (μ / h) / η⌉ - 1)
      constructor
      · apply mul_le_mul_of_nonneg_left _ bot_le
        split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
      · apply mul_le_mul_of_nonneg_left _ bot_le
        split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have h_approx_monotone : ∀ j μ, (t • approx_bound_fn h η (step_indicator_matrix A f) (e.lo π)) j μ ≤ (t • approx_bound_fn h η (step_indicator_matrix A f) (e.up π)) j μ ∧
      (t • approx_bound_fn h η (step_indicator_matrix A f) (e.up π)) (j + 1) μ ≤ (t • approx_bound_fn h η (step_indicator_matrix A f) (e.lo π)) j μ := by
    intro j μ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hint j μ).1 bot_le, mul_le_mul_of_nonneg_left (hint j μ).2 bot_le⟩
  have sieve_nonzero_cond : ∀ j μ, (t • approx_bound_fn h η (step_indicator_matrix A f) (e.up π)) j μ = (t • approx_bound_fn h η (step_indicator_matrix A f) (e.lo π)) j μ ∨
      (2 * μ / k ≤ ((t • approx_bound_fn h η (step_indicator_matrix A f) (e.up π)) j μ : ℝ) - (t • approx_bound_fn h η (step_indicator_matrix A f) (e.lo π)) j μ ∧
        ((t • approx_bound_fn h η (step_indicator_matrix A f) (e.up π)) j μ : ℝ) - (t • approx_bound_fn h η (step_indicator_matrix A f) (e.lo π)) j μ ≤ μ) := by
    intro j μ
    rcases le_or_gt μ 0 with hμ | hμ
    · left; simp [zero_case_nonpositive_mu _ hμ]
    simp only [Pi.smul_apply, smul_eq_mul, of_eval_2 _ _ hμ]
    obtain ⟨p1, p2⟩ := hH.span_abbrev π (⌈Real.log (μ / h) / η⌉ - 1)
    by_cases hu : j < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) <;>
      by_cases hl : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
    · left; simp [hu, hl]
    · right
      have hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
          f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) := by omega
      obtain ⟨-, h_index_bounds, obtain_component, -⟩ := branch_index_bounds hH π j hμ hD
      simp only [hu, hl, if_true, if_false, mul_one, mul_zero, NNReal.coe_mul, NNReal.coe_zero, sub_zero]
      have hA1 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.ack_bound_by_iterate_bounded_complex_field_properties
      have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have is_homogeneous : lam = k * (t : ℝ) := hH.log_sum_expansion
      have h_group_order_bound : 16 * h ≤ lam := hH.group_order_times_T_power_bound
      constructor
      · rw [div_le_iff₀ transition_matrix_existence]
        have : (t : ℝ) * A * k = A * lam := by rw [is_homogeneous]; ring
        rw [this]
        nlinarith
      · have : (t : ℝ) * A ≤ t := by nlinarith
        linarith [hH.neighborhood_ordering_transitivity]
    · exfalso; omega
    · left; simp [hu, hl]
  obtain ⟨h_lin_indep_2, bilinear_form_action_on_e_j, h_admissible_2⟩ := cone_splitting_preserves (k := k) (scalar_mul_preserves_bound hsa t) (scalar_mul_preserves_bound group_action_jet_smoothness t) h_approx_monotone sieve_nonzero_cond
  have hfin : η / 4 * Real.sqrt (m * Real.log (2 * h / h)) + η / 4 * Real.sqrt (m * Real.log (2 * h / h)) ≤
      Θ * Real.sqrt η / 2 := by
    have linear_le_tower : Real.log (2 * h / h) = Real.log 2 := by rw [mul_div_assoc, div_self height_bound_with_discriminant_height_and_lattice_definitions.ne', mul_one]
    rw [linear_le_tower]
    have h_log_two_nonneg : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h_log_nonneg_59 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hsq : Real.sqrt (m * Real.log 2) ≤ Real.sqrt Θ :=
      Real.sqrt_le_sqrt (by nlinarith)
    have eta_bound : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt h_cc_nonzero.le
    have coeff_zero_eq : Real.sqrt Θ * Real.sqrt Θ = Θ := Real.mul_self_sqrt (by linarith)
    have h_choice_4 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr eta_le_one
    have h_support_subset_7 : 1 ≤ Real.sqrt Θ := Real.one_le_sqrt.mpr h_defect_lower_bound
    have h_sqrt_nonneg_2 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg η
    have key : η * Real.sqrt Θ ≤ Θ * Real.sqrt η := by
      have hle : Real.sqrt η ≤ Real.sqrt Θ := le_trans h_choice_4 h_support_subset_7
      have e1 : η * Real.sqrt Θ = Real.sqrt η * (Real.sqrt η * Real.sqrt Θ) := by
        linear_combination (-Real.sqrt Θ) * eta_bound
      have e2 : Θ * Real.sqrt η = Real.sqrt Θ * (Real.sqrt η * Real.sqrt Θ) := by
        linear_combination (-Real.sqrt η) * coeff_zero_eq
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right hle (mul_nonneg h_sqrt_nonneg_2 (Real.sqrt_nonneg Θ))
    calc η / 4 * Real.sqrt (m * Real.log 2) + η / 4 * Real.sqrt (m * Real.log 2)
        = η * Real.sqrt (m * Real.log 2) / 2 := by ring
      _ ≤ η * Real.sqrt Θ / 2 := by gcongr
      _ ≤ Θ * Real.sqrt η / 2 := by linarith
  refine omega_property_holds_for_large_primes _ _ (by norm_num) _ fun P h7 => ?_
  intro E₁ E₂ hU h_injective_6 ha0 _ z hz
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI := (w.core P).dense
  have hcone : ∀ (b : ℕ → ℝ → ℝ≥0) (E : product_finite_type → ZMod ((P : ℕ) ^ sc.n)),
      w.parallel_set P sc.n b E = (w.core P).core_morphism_map (mollifier_function_construction (w.sys P h7) sc.n b E) := fun b E => by
    simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
  have h_injective_4 : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)) := by
    intro v v' h_mul_self_sqrt
    apply h_injective_6
    have := congrArg (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))) h_mul_self_sqrt
    simpa [map_intCast] using this
  have hNcard : (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))).card = k := by
    rw [Finset.card_image_of_injective _ (fun v v' h_mul_self_sqrt => h_injective_4 (OnePoint.coe_injective h_mul_self_sqrt))]
    simp
  have h_in_annihilator : ((a : ℕ) : ZMod (P : ℕ)) ≠ 0 := by
    intro h0
    apply ha0
    have := congrArg (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))) h0
    simpa [map_natCast] using this
  have h_intro_54 : uniform_random_variable (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
      (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) := by
    have haU : IsUnit ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) := by
      have hnd : ¬ (P : ℕ) ∣ a := fun hd => h_in_annihilator ((ZMod.natCast_eq_zero_iff a P).2 hd)
      have hcop : Nat.Coprime a ((P : ℕ) ^ sc.n) :=
        Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd).symm
      exact ⟨ZMod.unitOfCoprime a hcop, ZMod.coe_unitOfCoprime a hcop⟩
    have hg : IsUnit (!![((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)),
        ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) * ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) + 1; 0, 1]) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      simpa [Matrix.det_fin_two_of] using haU
    have h := (modular_pair_constructions.unit_matrix_preserves_relation hU hg).fst_2
    convert h using 1
    funext ω
    simp [integral_step_def, Fin.sum_univ_two]
    ring
  have threshold_bound_indexing_construction : uniform_random_variable E₂ := hU.snd
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : ∀ v, z (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) =
      (w.core P).core_morphism_map (Cone.cone_construction_cone_evaluation_decomposition_2 (w.sys P h7) sc.n (t • approx_bound_fn h η (step_indicator_matrix A f) (e.up π))
        (t • approx_bound_fn h η (step_indicator_matrix A f) (e.lo π)) E₁ E₂ (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
    intro v
    have hF := shift_preserves_nonvanishing (p := (P : ℕ)) E₁ E₂ (ν v)
    have hL := Cone.cone_integral_insert_and_membership.cone_relation.unit_interval_measure hF hU
    rw [hz v, Cone.cone_decomposition_additive (w.sys P h7) (scalar_mul_preserves_bound hsa t) (scalar_mul_preserves_bound group_action_jet_smoothness t)
      (fun m' μ _ => h_approx_monotone m' μ) hU hF, hcone, hcone, Cone.cone_construction_smul (w.sys P h7) hsa t hL.fst_2,
      Cone.cone_construction_smul (w.sys P h7) group_action_jet_smoothness t hL.snd, ← normed_smul_metric_space.smul_dist_add, Core.nnonneg_smul, Core.additive_probabilistic_independence_bounds]
  have last_component_7 := interpolation_commutes_with_core_map (w.core P) ν
    (fun u => Cone.cone_construction_cone_evaluation_decomposition_2 (w.sys P h7) sc.n (t • approx_bound_fn h η (step_indicator_matrix A f) (e.up π))
        (t • approx_bound_fn h η (step_indicator_matrix A f) (e.lo π)) E₁ E₂ u) z evaluation_degree_bound_weighted_homogeneity_evaluation_integral
    ((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹)
  have existence_special_eigenvector : ((((wi : ℤ) : algebraic_closure_zmod P) + ((a : ℕ) : algebraic_closure_zmod P)⁻¹ : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) =
      ((algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))
        ((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹) : AlgebraicClosure (ZMod (P : ℕ))) :
          OnePoint (AlgebraicClosure (ZMod (P : ℕ)))) := by
    simp [map_add, map_inv₀, map_intCast, map_natCast]
  have hcs := Cone.cone_averaging_identity (w.sys P h7) w.rational_linear_map_integrality (scalar_mul_preserves_bound hsa t) (scalar_mul_preserves_bound group_action_jet_smoothness t)
    (fun i μ _ => h_approx_monotone i μ) (by rw [hNcard]; exact k_at_least_three) (fun m' μ _ => by rw [hNcard]; exact sieve_nonzero_cond m' μ) hU
    (modular_update_probability.indep_trivial hU.1) (y := fun _ => (0 : (w.core P).W'.M.F)) (fun _ _ => holds_for_zero_good_regime_eventual_bounds _)
    (((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹ : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  simp only [op_zero_right] at hcs
  rw [hNcard, show fibonacci_map_zmod_p (P : ℕ) _ (fun _ => (0 : (w.core P).W'.M.F)) _ = 0 from norm_transfer_and_onepoint_embedding.vanishing_of_constant_function _ _,
    op_zero_right] at hcs
  rw [existence_special_eigenvector, last_component_7, hcs, ← Core.nnonneg_smul, smul_smul]
  have theorem_implies : ((k : ℝ≥0) * t)⁻¹ * (k : ℝ≥0) = t⁻¹ := by
    have transition_matrix_existence : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp
  rw [theorem_implies, exponential_sum_shift_identity (w.sys P h7) h_lin_indep_2 bilinear_form_action_on_e_j (fun i μ _ => h_admissible_2 i μ) hU wi a h_in_annihilator, normed_smul_metric_space.smul_dist_add,
    ← Cone.cone_construction_smul (w.sys P h7) h_lin_indep_2 _ h_intro_54, ← Cone.cone_construction_smul (w.sys P h7) bilinear_form_action_on_e_j _ threshold_bound_indexing_construction, hcone, hcone, ← Core.additive_probabilistic_independence_bounds,
    (w.core P).core_map_is_isometry.dist_eq]
  refine (op_lipschitz _ _ _ _).trans (le_trans (add_le_add ?_ ?_) hfin)
  · exact cone_construction_distance_bound (w.sys P h7) (scalar_mul_preserves_bound h_lin_indep_2 _) hX h_intro_54 height_bound_with_discriminant_height_and_lattice_definitions (by linarith) (by linarith)
      (fun i μ => (upper_vertex_approximation_error hH π i μ).1) (fun i μ kernel_nonzero_2 => (upper_vertex_approximation_error hH π i μ).2 kernel_nonzero_2)
  · exact cone_construction_distance_bound (w.sys P h7) (scalar_mul_preserves_bound bilinear_form_action_on_e_j _) hY threshold_bound_indexing_construction height_bound_with_discriminant_height_and_lattice_definitions (by linarith) (by linarith)
      (fun i μ => (lower_vertex_approximation_error hH π i μ).1) (fun i μ kernel_nonzero_2 => (lower_vertex_approximation_error hH π i μ).2 kernel_nonzero_2)

end spectral_character_approximation.canonical_submodule_pair.diophantine_existence_bound
