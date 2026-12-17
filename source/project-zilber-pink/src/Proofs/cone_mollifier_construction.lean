module
public import Proofs.p_adic_cone_construction
public import Proofs.filtration_complement_element
public import Proofs.cone_measurable_integral

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : saturation_set → ZMod (p ^ n)}

theorem cone_construction_is_cone (ha : decreasing_truncated_sequence_prop n a) : eqv_and_measurable_structure (mollifier_function_construction S n a) := by
  refine ⟨fun g E hE => ?_, fun E hE => ((S.cone_nonempty_and_members_in_E hE).2 _ (cone_total_sum_member S ha)).1⟩
  rw [cone_sum_decomposition_cone_evaluation_decomposition, cone_sum_decomposition_cone_evaluation_decomposition, smul_finite_sum]
  exact finite_sum_congruence_scaled_grid_lattice_3 fun m hm => (S.G_satisfies_property (cone_difference_is_integrable ha m) (Finset.mem_range.1 hm)).eqv g E hE

theorem cone_construction_forms_cone (ha : decreasing_truncated_sequence_prop n a) : Cone (S.def_dense_subspace_set n E) (mollifier_function_construction S n a E) := by
  exact cone_total_sum_member S ha

theorem P_additive_on_kernel (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) (hE : proper_analytic_action_data E) :
    mollifier_function_construction S n (a + b) E = mollifier_function_construction S n a E ⊞₂ mollifier_function_construction S n b E := by
  have hK := (S.cone_nonempty_and_members_in_E hE).1
  rw [cone_sum_decomposition_cone_evaluation_decomposition, cone_sum_decomposition_cone_evaluation_decomposition, cone_sum_decomposition_cone_evaluation_decomposition, ← hK.finset_sum_distributes_over_binary_op (fun m hm => cone_G_element S ha (Finset.mem_range.1 hm))
    (fun m hm => cone_G_element S hb (Finset.mem_range.1 hm))]
  refine finite_sum_congruence_scaled_grid_lattice_3 fun m hm => ?_
  rw [additive_cone_evaluation_decomposition ha hb m]
  exact S.g_additive_in_gamma (cone_difference_is_integrable ha m) (cone_difference_is_integrable hb m) (Finset.mem_range.1 hm) hE

theorem cone_construction_smul (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) (hE : proper_analytic_action_data E) : mollifier_function_construction S n (t • a) E = t • mollifier_function_construction S n a E := by
  rw [cone_sum_decomposition_cone_evaluation_decomposition, cone_sum_decomposition_cone_evaluation_decomposition, scalar_mul_diameter]
  refine finite_sum_congruence_scaled_grid_lattice_3 fun m hm => ?_
  rw [smul_cone_evaluation_decomposition t m]
  exact S.g_homogeneous_in_gamma (cone_difference_is_integrable ha m) t (Finset.mem_range.1 hm) hE

theorem cone_at_zero_is_zero (hE : proper_analytic_action_data E) : mollifier_function_construction S n 0 E = 0 := by
  rw [cone_sum_decomposition_cone_evaluation_decomposition]
  refine finset_sum_eq_zero_of_all_zero fun m hm => ?_
  have : product_distribution_via_fin (0 : ℕ → ℝ → ℝ≥0) p m = 0 := by funext μ; simp [product_distribution_via_fin, additive_combinatorics_sieve.predicate_monotone_in_radius_v2]
  rw [this]
  exact cone_G_zero S _ (Finset.mem_range.1 hm) hE

theorem cone_inner_product_formula (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) (hE : proper_analytic_action_data E) :
    fin_sum_inclusion (mollifier_function_construction S n a E) (mollifier_function_construction S n b E) = inner_product_of_Z_up p n a b := by
  have hK := (S.cone_nonempty_and_members_in_E hE).1
  have eL : fin_sum_inclusion (mollifier_function_construction S n a E) (mollifier_function_construction S n b E) = ∑ m' ∈ Finset.range n, ∑ m ∈ Finset.range n,
      (((min (m' + 1) (m + 1) : ℕ) : ℝ) * inner_product_module_map_teichmuller p (product_distribution_via_fin b p m') (product_distribution_via_fin a p m)) := by
    rw [show mollifier_function_construction S n b E = span_of_finset_pairwise (Finset.range n) (fun m => S.G (product_distribution_via_fin b p m) n (m + 1) E) from rfl,
      hK.pairing_finset_sum (cone_total_sum_member S ha) (fun m hm => cone_G_element S hb (Finset.mem_range.1 hm))]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    rw [hermitian_trace_form_symmetric, cone_sum_decomposition_cone_evaluation_decomposition, hK.pairing_finset_sum (cone_G_element S hb (Finset.mem_range.1 hm'))
      (fun m hm => cone_G_element S ha (Finset.mem_range.1 hm))]
    refine Finset.sum_congr rfl fun m hm => ?_
    exact S.gram _ _ n _ _ E (cone_difference_is_integrable hb m') (cone_difference_is_integrable ha m) (Finset.mem_range.1 hm') (Finset.mem_range.1 hm) hE
  rw [eL]
  simp only [inner_product_module_map_teichmuller, inner_product_of_Z_up]
  rw [← integral_finset_sum _ (fun i _ => rep_mul_integrable (cone_vanishing_at_index ha i).1 (cone_vanishing_at_index hb i).1)]
  have equiv_prod_congr_e6 : ∀ m' m, (((min (m' + 1) (m + 1) : ℕ) : ℝ) * ∫ μ, ((product_distribution_via_fin b p m' μ : ℝ) * product_distribution_via_fin a p m μ) ∂inverse_measure_on_Ico p) =
      ∫ μ, (((min (m' + 1) (m + 1) : ℕ) : ℝ) * ((product_distribution_via_fin b p m' μ : ℝ) * product_distribution_via_fin a p m μ)) ∂inverse_measure_on_Ico p := fun m' m =>
    (integral_const_mul _ _).symm
  simp only [equiv_prod_congr_e6]
  rw [Finset.sum_congr rfl fun m' _ => (integral_finset_sum _ fun m _ =>
    (rep_mul_integrable (cone_difference_is_integrable hb m').1 (cone_difference_is_integrable ha m).1).const_mul _).symm]
  rw [← integral_finset_sum _ fun m' _ => integrable_finset_sum _ fun m _ =>
    (rep_mul_integrable (cone_difference_is_integrable hb m').1 (cone_difference_is_integrable ha m).1).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [as_difference ha, as_difference hb]
  have h := double_sum_product_identity (fun i => (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (b i) μ : ℝ)) (fun i => (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i) μ : ℝ)) n
  simp only [at_n_vanishes ha, at_n_vanishes hb, NNReal.coe_zero, sub_zero] at h
  rw [← Finset.sum_congr rfl fun i _ => mul_comm _ _, ← h]
  refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Nat.succ_min_succ]
  push_cast
  ring

theorem cone_distance_squared_formula (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) (hE : proper_analytic_action_data E) :
    dist (mollifier_function_construction S n a E) (mollifier_function_construction S n b E) ^ 2 = defect_log p n a b := by
  rw [dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, cone_inner_product_formula S ha ha hE, cone_inner_product_formula S hb hb hE, cone_inner_product_formula S ha hb hE]
  simp only [inner_product_of_Z_up, defect_log]
  rw [Finset.sum_congr rfl fun i _ => distance_identity_module_map_teichmuller (cone_vanishing_at_index ha i).1 (cone_vanishing_at_index hb i).1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem cone_inner_product_with_W (ha : decreasing_truncated_sequence_prop n a) (hE : proper_analytic_action_data E) : fin_sum_inclusion (gamma_condition W E) (mollifier_function_construction S n a E) = lift_sum_formula p n a := by
  have hK := (S.cone_nonempty_and_members_in_E hE).1
  have hF : gamma_condition W E ∈ cone_set_cone_evaluation_decomposition S n E := Cone.gen (Or.inr (Or.inr rfl))
  rw [cone_sum_decomposition_cone_evaluation_decomposition, hK.pairing_finset_sum hF (fun m hm => cone_G_element S ha (Finset.mem_range.1 hm))]
  rw [Finset.sum_congr rfl fun m hm => S.inner_product_top_with_g_formula (cone_difference_is_integrable ha m) (Finset.mem_range.1 hm) hE]
  simp only [integral_single, lift_sum_formula]
  rw [← integral_finset_sum _ (fun i _ => cone_function_integrable (cone_vanishing_at_index ha i).1)]
  rw [Finset.sum_congr rfl fun m _ => (integral_const_mul (((m + 1 : ℕ) : ℝ)) _).symm]
  rw [← integral_finset_sum _ fun m _ => (cone_function_integrable (cone_difference_is_integrable ha m).1).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [as_difference ha]
  have h := telescoping_sum_identity_cone_evaluation_decomposition (fun i => (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i) μ : ℝ)) n
  simp only [at_n_vanishes ha, NNReal.coe_zero, sub_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  ring

theorem cone_inner_product_with_W_indep {Δ : Type} {Z : saturation_set → Δ} (ha : decreasing_truncated_sequence_prop n a) (hE : proper_analytic_action_data E) (one_point_weighted_sum_probabilistic_independence_bounds : Indep E Z) :
    fin_sum_inclusion (gamma_condition W (pair_height_add E Z)) (mollifier_function_construction S n a E) = lift_sum_formula p n a := by
  have hx := (S.cone_nonempty_and_members_in_E hE).2 _ (cone_total_sum_member S ha)
  have hF : Cone (S.def_dense_subspace_set n E) (gamma_condition W E) := Cone.gen (Or.inr (Or.inr rfl))
  have hxF := (S.cone_nonempty_and_members_in_E hE).2 _ (Cone.box (cone_total_sum_member S ha) hF)
  have h := (pythagorean_indep_families one_point_weighted_sum_probabilistic_independence_bounds hx.1 (loc_implies_of_construction hE.1) hxF.1 hx.2 (W_Z_satisfies_predicate hE.1) ((fixed_set_of_cocycle_nonempty_closed Z).1.zero)
    (W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds.2.1)).2.1
  rw [op_zero_right, zero_cone_shift_subtraction_properties, add_zero, ← (indep_pair_map_add_and_orthogonal one_point_weighted_sum_probabilistic_independence_bounds).1] at h
  rw [hermitian_trace_form_symmetric, h, hermitian_trace_form_symmetric, cone_inner_product_with_W S ha hE]

theorem cone_unit_scalar_invariance (ha : decreasing_truncated_sequence_prop n a) (β : (ZMod (p ^ n))ˣ) (hE : proper_analytic_action_data E) :
    mollifier_function_construction S n a (fun ω => β * E ω) = mollifier_function_construction S n a E := by
  rw [cone_sum_decomposition_cone_evaluation_decomposition, cone_sum_decomposition_cone_evaluation_decomposition]
  exact finite_sum_congruence_scaled_grid_lattice_3 fun m hm => S.g_invariant_under_unit_scaling (j := m + 1) (cone_difference_is_integrable ha m) (Finset.mem_range.1 hm) β hE

theorem cone_negation_invariance (ha : decreasing_truncated_sequence_prop n a) (hE : proper_analytic_action_data E) : mollifier_function_construction S n a (fun ω => -E ω) = mollifier_function_construction S n a E := by
  have h := cone_unit_scalar_invariance S ha (-1) hE
  simpa using h

theorem cone_level_compatibility {j : ℕ} (ha : decreasing_truncated_sequence_prop j a) (hj : j ≤ n) (hE : proper_analytic_action_data E) :
    stabilizer_of_coloring (truncated_composition_in_kernel p j ∘ E) (mollifier_function_construction S n a E) ∧ mollifier_function_construction S n a E = mollifier_function_construction S j a (truncated_composition_in_kernel p j ∘ E) := by
  have h_k_exists_3 : proper_analytic_action_data (truncated_composition_in_kernel p j ∘ E) := lift_reduction_interpolation.zmod_reduction_preserves_property hj hE
  have e : mollifier_function_construction S n a E = mollifier_function_construction S j a (truncated_composition_in_kernel p j ∘ E) := by
    rw [cone_sum_decomposition_cone_evaluation_decomposition, convex_finset_sum_and_digit_independence.finsum_range_truncate (S.cone_nonempty_and_members_in_E hE).1 hj
      (fun m hm => Cone.gen (Or.inl ⟨_, _, cone_difference_is_integrable ha m, lt_of_lt_of_le hm hj, rfl⟩))]
    · refine finite_sum_congruence_scaled_grid_lattice_3 fun m hm => ?_
      rw [← S.G_up_compatibility (Finset.mem_range.1 hm) hj]
    · intro m hm hmn
      have : product_distribution_via_fin a p m = 0 := by
        funext μ
        simp [product_distribution_via_fin, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, ha.2.2.2 m hm, ha.2.2.2 (m + 1) (by omega)]
      rw [this]
      exact cone_G_zero S _ hmn hE
  refine ⟨?_, e⟩
  rw [e]
  exact ((S.cone_nonempty_and_members_in_E h_k_exists_3).2 _ (cone_total_sum_member S ha)).2

theorem cone_measurable_function_identity {γ : ℝ → ℝ≥0} {j : ℕ} (h_card_sum_2 : Measurable γ) (h_gamma_le_b : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) (hj : j ≤ n)
    (hE : proper_analytic_action_data E) :
    mollifier_function_construction S n (truncate_at_j j γ) E = S.G (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p γ) n j E := by
  have hst := bounded_measurable_gives_cone_condition (n := n) h_card_sum_2 h_gamma_le_b hj
  obtain ⟨B, hB⟩ := h_gamma_le_b
  have hpf : polynomial_function_family p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p γ) := bounded_lift_in_cone h_card_sum_2 ⟨B, hB⟩
  rcases j with _ | k
  · rw [S.G_at_zero_vanishes hpf hE, cone_sum_decomposition_cone_evaluation_decomposition]
    refine finset_sum_eq_zero_of_all_zero fun m hm => ?_
    have : product_distribution_via_fin (truncate_at_j 0 γ) p m = 0 := by funext μ; simp [product_distribution_via_fin, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, truncate_at_j]
    rw [this]
    exact cone_G_zero S _ (Finset.mem_range.1 hm) hE
  · rw [cone_sum_decomposition_cone_evaluation_decomposition, (S.cone_nonempty_and_members_in_E hE).1.finprod_single (Finset.mem_range.2 hj) (cone_G_element S hst hj)]
    · rw [cone_coefficient_orthogonality, if_pos rfl]
    · intro m hm main_conjunction_third_group_holds
      rw [cone_coefficient_orthogonality, if_neg main_conjunction_third_group_holds]
      exact cone_G_zero S _ (Finset.mem_range.1 hm) hE

theorem cone_zero_at_one_identity (ha : decreasing_truncated_sequence_prop n a) (h1 : a 1 = 0) (hn : 1 ≤ n) (hE : proper_analytic_action_data E) :
    mollifier_function_construction S n a E = D.convolution_decomposition_under_partition (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a 0)) (distribution_concentration_property p 0 ∘ E) := by
  have h_k_exists_3 : proper_analytic_action_data (truncated_composition_in_kernel p 1 ∘ E) := lift_reduction_interpolation.zmod_reduction_preserves_property hn hE
  have hpf := cone_vanishing_at_index (p := p) ha 0
  have hd : ∀ m, product_distribution_via_fin a p m = if m = 0 then additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a 0) else 0 := by
    intro m
    funext μ
    rcases m with _ | m
    · simp [product_distribution_via_fin, h1]
    · have h0 : ∀ i, 1 ≤ i → a i = 0 := by
        intro i hi
        induction i with
        | zero => omega
        | succ i ih =>
          rcases Nat.eq_zero_or_pos i with rfl | hi'
          · exact h1
          · funext x; exact le_antisymm ((ha.2.2.1 i x).trans (by rw [ih hi'])) bot_le
      simp [product_distribution_via_fin, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, h0 (m + 1) (by omega), h0 (m + 2) (by omega)]
  rw [cone_sum_decomposition_cone_evaluation_decomposition, (S.cone_nonempty_and_members_in_E hE).1.finprod_single (Finset.mem_range.2 hn) (cone_G_element S ha hn)]
  · rw [hd, if_pos rfl]
    have box_extension_bound := S.Z_satisfies_relation (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a 0)) 1 (truncated_composition_in_kernel p 1 ∘ E) hpf h_k_exists_3
    have hX : weighted_sum_construction_probabilistic_independence_bounds W 1 (truncated_composition_in_kernel p 1 ∘ E) = 0 := by
      simp only [weighted_sum_construction_probabilistic_independence_bounds, Finset.range_one, finprod_singleton]
      haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      rw [show truncated_composition_in_kernel p 0 ∘ (truncated_composition_in_kernel p 1 ∘ E) = fun _ => (0 : ZMod (p ^ 0)) from funext fun _ => Subsingleton.elim _ _]
      exact W_const_eq_zero _
    rw [hX, busemann_parallel_zero_iff_eq] at box_extension_bound
    change S.Z (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a 0)) 1 (truncated_composition_in_kernel p 1 ∘ E) = _
    rw [box_extension_bound]
    simp only [digit_weighted_sum, Finset.range_one, finprod_singleton]
    congr 1
    funext ω
    simp only [Function.comp, distribution_concentration_property, truncated_composition_in_kernel, pow_zero, Nat.div_one, ZMod.val_natCast]
    rw [pow_one, ZMod.natCast_mod]
  · intro m hm hm0
    rw [hd, if_neg hm0]
    exact cone_G_zero S _ (Finset.mem_range.1 hm) hE

theorem cone_constant_one_identity (hW : prime_interval_and_condition_prop) {j : ℕ} (hj : j ≤ n) (hE : proper_analytic_action_data E) :
    mollifier_function_construction S n (truncate_at_j j 1) E = gamma_condition W (truncated_composition_in_kernel p j ∘ E) := by
  rw [cone_measurable_function_identity S (γ := 1) measurable_const ⟨1, fun _ => le_rfl⟩ hj hE]
  have h_k_exists_3 : proper_analytic_action_data (truncated_composition_in_kernel p j ∘ E) := lift_reduction_interpolation.zmod_reduction_preserves_property hj hE
  rw [show additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p 1 = indicator_one_on_support p from rfl, ← S.G_up_compatibility le_rfl hj]
  change S.G (indicator_one_on_support p) j j (truncated_composition_in_kernel p j ∘ E) = gamma_condition W (truncated_composition_in_kernel p j ∘ E)
  have hpf := property_of_base_function (p := p)
  have pm_intertwining : inner_product_module_map_teichmuller p (indicator_one_on_support p) (indicator_one_on_support p) = integral_single p (indicator_one_on_support p) := by
    simp only [inner_product_module_map_teichmuller, integral_single]
    congr 1
    funext μ
    simp only [indicator_one_on_support, Set.indicator]
    split_ifs <;> simp
  have nonvanishing_log_representation : integral_single p (indicator_one_on_support p) = Real.log p := by
    have h1 : ∀ᵐ μ ∂inverse_measure_on_Ico p, μ ∉ (Set.Ico (1 : ℝ) p)ᶜ := measure_eq_zero_iff_ae_notMem.1 orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.p_adic_measure_complement_zero
    have h2 := orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.p_adic_measure_countable_null (p := p) (Set.countable_singleton (1 : ℝ))
    have hI : ∀ᵐ μ ∂inverse_measure_on_Ico p, (indicator_one_on_support p μ : ℝ) = 1 := by
      filter_upwards [h1, h2] with μ hμ hμ'
      simp only [Set.mem_compl_iff, not_not] at hμ
      have h_mu_plus_i_ne_zero : μ ∈ support_interval p := by
        rw [hW.1 p]
        exact ⟨lt_of_le_of_ne hμ.1 (fun h => hμ' (Set.mem_singleton_iff.2 h.symm)), hμ.2⟩
      simp [indicator_one_on_support, Set.indicator_of_mem h_mu_plus_i_ne_zero]
    simp only [integral_single]
    rw [integral_congr_ae hI, integral_const, smul_eq_mul, mul_one, ← D.dense_system_measure_is_canonical (by have := S.prime_bound_3; omega)]
    exact D.measure_properties_quadratic_form_energy_orthogonality_3.2.2
  have hd : dist (S.G (indicator_one_on_support p) j j (truncated_composition_in_kernel p j ∘ E)) (gamma_condition W (truncated_composition_in_kernel p j ∘ E)) ^ 2 = 0 := by
    rw [dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm,
      show fin_sum_inclusion (S.G (indicator_one_on_support p) j j (truncated_composition_in_kernel p j ∘ E)) (S.G (indicator_one_on_support p) j j (truncated_composition_in_kernel p j ∘ E)) = _ from
        S.gram _ _ j j j _ hpf hpf le_rfl le_rfl h_k_exists_3,
      hermitian_trace_form_symmetric (S.G (indicator_one_on_support p) j j (truncated_composition_in_kernel p j ∘ E)) (gamma_condition W (truncated_composition_in_kernel p j ∘ E)), S.inner_product_top_with_g_formula hpf le_rfl h_k_exists_3,
      norm_sq_W_eq_H h_k_exists_3.1, h_k_exists_3.H, ZMod.card, Nat.cast_pow, Real.log_pow, pm_intertwining, nonvanishing_log_representation, min_self]
    ring
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hd)

theorem cone_inner_product_nonneg (ha : decreasing_truncated_sequence_prop n a) (hE : proper_analytic_action_data E) {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u) : 0 ≤ fin_sum_inclusion (mollifier_function_construction S n a E) u := by
  rw [hermitian_trace_form_symmetric]
  refine le_trans ?_ (pairing_finset_sum u _ _)
  refine Finset.sum_nonneg fun m hm => ?_
  rw [hermitian_trace_form_symmetric]
  have hj := Finset.mem_range.1 hm
  exact nonneg_pairing_probabilistic_independence_bounds_3 (S.G_satisfies_property (cone_difference_is_integrable ha m) hj) (S.G_monotone_in_A (cone_difference_is_integrable ha m) (cone_difference_is_integrable ha m) le_rfl le_rfl hj) hE hu

end additive_combinatorics_sieve.Cone
