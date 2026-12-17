module
public import Proofs.cone_measure_moment
public import Proofs.digit_expansion_filter
public import Proofs.coordinate_projection_lattice
public import Proofs.isometry_modular_constructions
public import Proofs.inner_product_sum_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_shift_subtraction_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : product_finite_type → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : product_finite_type → σ → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem subtraction_preserves_property (ha : decreasing_truncated_sequence_prop n a) (θ : ℝ≥0) : decreasing_truncated_sequence_prop n fun i μ => a i μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hmono m μ) θ, fun m hm' => ?_⟩
  funext μ
  simp [house_zero_eq_zero_house_function_and_theta_polynomials m hm']

omit [Fact p.Prime] in
theorem sub_commutes (γ : ℝ → ℝ≥0) (θ : ℝ≥0) :
    additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ => γ μ - θ) = fun μ => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p γ μ - θ := by
  funext μ
  by_cases h : μ ∈ open_interval_one_to_p p <;> simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator, h]

theorem sieve_construction_is_valid (ha : decreasing_truncated_sequence_prop n a) (i : ℕ) : measurable_bdd_above_on_Ico p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem indep_add_mem {Γ : Type} {Z : product_finite_type → Γ} {x y : W.M.F} (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z y) : stabilizer_of_coloring Z (x ⊞₂ y) :=
  fun g hg => by rw [smul_add_distributive, hx g hg, hy g hg]

omit [W.IsDense] in
theorem zero_cone_shift_subtraction_properties (x : W.M.F) : inner_product_form (0 : W.M.F) x = 0 := by
  simp [inner_product_form, norm_from_origin, dist_comm]


theorem indep_left {j : ℕ} : measurable_wrt (modular_pair_constructions.modular_function_lifted_from_index p j 0) (modular_pair_constructions.case_q_with_r_or_x p j 0 1) := fun _ _ h => congrArg Prod.fst h

theorem indep_right {j : ℕ} : measurable_wrt (modular_pair_constructions.modular_function_lifted_from_index p j 1) (modular_pair_constructions.case_q_with_r_or_x p j 0 1) := fun _ _ h => congrArg Prod.snd h

theorem cone_sum_comparison {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop (j + 1) a) (hc : decreasing_truncated_sequence_prop (j + 1) c) :
    probabilistic_independence_bounds.corner_distance_structure (modular_pair_constructions.binary_split_indicator W j)
      (mollifier_function_construction S (j + 1) a (modular_pair_constructions.modular_function_lifted_from_index p j 0) ⊞₂ mollifier_function_construction S (j + 1) c (modular_pair_constructions.modular_function_lifted_from_index p j 1))
      (digit_weighted_sum D (j + 1) (fun i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) (modular_pair_constructions.modular_function_lifted_from_index p j 0) ⊞₂
        digit_weighted_sum D (j + 1) (fun i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i)) (modular_pair_constructions.modular_function_lifted_from_index p j 1)) := by
  have g_at_base := modular_pair_constructions.coset_membership_single_index (p := p) (j := j) 0
  have g1 := modular_pair_constructions.coset_membership_single_index (p := p) (j := j) 1
  have ad_level_zero_maps_to_level_k : modular_pair_constructions.span_relation_cone_pairing_decomposition (modular_pair_constructions.pair_index_finset p j 0 1) (modular_pair_constructions.case_q_with_r_or_x p j 0 1) := modular_pair_constructions.distinct_cosets_dependence_pair (by norm_num)
  have hd : Disjoint ({modular_pair_constructions.pair_index_with_even_embedding p j 0} : Finset pair_index_type_entropy_decomposition_determinant) {modular_pair_constructions.pair_index_with_even_embedding p j 1} := by
    rw [Finset.disjoint_singleton]
    exact fun h => absurd (modular_pair_constructions.encoding_injective_modular_pair_constructions.1 h) (by norm_num)
  have inverse_entries_bound : Indep (modular_pair_constructions.modular_function_lifted_from_index p j 0) (modular_pair_constructions.modular_function_lifted_from_index p j 1) := g_at_base.indep_2 g1 hd
  have gamma2_upper_bound_by_two_pow_I2 : Indep (modular_pair_constructions.modular_function_lifted_from_index p j 1) (modular_pair_constructions.modular_function_lifted_from_index p j 0) := g1.indep_2 g_at_base hd.symm
  have u0 := g_at_base.unit_interval_measure
  have u1 := g1.unit_interval_measure
  obtain ⟨Ξ, h_dense_subspace, R⟩ := modular_pair_constructions.dense_subfield_exists W j 2
  have ny := weight_family_is_admissible (D := D) (j := j + 1) (sieve_construction_is_valid ha)
  have abs_le_metric := weight_family_is_admissible (D := D) (j := j + 1) (sieve_construction_is_valid hc)
  have fx : stabilizer_of_coloring (modular_pair_constructions.modular_function_lifted_from_index p j 0) (mollifier_function_construction S (j + 1) a (modular_pair_constructions.modular_function_lifted_from_index p j 0)) := (cone_construction_is_cone S ha).eqv.span_implies u0
  have fx' : stabilizer_of_coloring (modular_pair_constructions.modular_function_lifted_from_index p j 1) (mollifier_function_construction S (j + 1) c (modular_pair_constructions.modular_function_lifted_from_index p j 1)) := (cone_construction_is_cone S hc).eqv.span_implies u1
  have successor_x := ny.eqv.span_implies u0
  have h_exists_5 := abs_le_metric.eqv.span_implies u1
  have schwarz_form_and_metric_smoothness := modular_pair_constructions.dense_set_properties (W := W) u0
  have matrix_modular_reduction_p_adic := modular_pair_constructions.dense_set_properties (W := W) u1
  have equiv_fixed_point_identity : stabilizer_of_coloring (modular_pair_constructions.modular_function_lifted_from_index p j 1) (0 : W.M.F) := fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
  have n0 : probabilistic_independence_bounds.corner_distance_structure Ξ (mollifier_function_construction S (j + 1) a (modular_pair_constructions.modular_function_lifted_from_index p j 0))
      (digit_weighted_sum D (j + 1) (fun i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) (modular_pair_constructions.modular_function_lifted_from_index p j 0)) := by
    have h := cone_measure_triple_relation S ha u0
    unfold probabilistic_independence_bounds.corner_distance_structure at h ⊢
    rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _ (ad_level_zero_maps_to_level_k.indep_implies_determined (fx.mono indep_left))
      (ad_level_zero_maps_to_level_k.indep_implies_determined (successor_x.mono indep_left)), op_commutativity, probabilistic_independence_bounds.inner_product_indep_collapse gamma2_upper_bound_by_two_pow_I2 matrix_modular_reduction_p_adic.1 matrix_modular_reduction_p_adic.2 schwarz_form_and_metric_smoothness.2 fx successor_x]
    exact h
  have n1 : probabilistic_independence_bounds.corner_distance_structure Ξ (mollifier_function_construction S (j + 1) c (modular_pair_constructions.modular_function_lifted_from_index p j 1))
      (digit_weighted_sum D (j + 1) (fun i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i)) (modular_pair_constructions.modular_function_lifted_from_index p j 1)) := by
    have h := cone_measure_triple_relation S hc u1
    unfold probabilistic_independence_bounds.corner_distance_structure at h ⊢
    rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _ (ad_level_zero_maps_to_level_k.indep_implies_determined (fx'.mono indep_right))
      (ad_level_zero_maps_to_level_k.indep_implies_determined (h_exists_5.mono indep_right)), probabilistic_independence_bounds.inner_product_indep_collapse inverse_entries_bound schwarz_form_and_metric_smoothness.1 schwarz_form_and_metric_smoothness.2 matrix_modular_reduction_p_adic.2 fx' h_exists_5]
    exact h
  have drop_first_var_aeval := R.tensor_decomposition_constrained D _ (sieve_construction_is_valid ha) _ u0 fun i _ ω ω' h => by simpa using congrFun h 0
  have ceiling_quotient_formula := R.tensor_decomposition_constrained D _ (sieve_construction_is_valid hc) _ u1 fun i _ ω ω' h => by simpa using congrFun h 1
  have h_inner_product_5 : inner_product_form (digit_weighted_sum D (j + 1) (fun i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) (modular_pair_constructions.modular_function_lifted_from_index p j 0))
      (digit_weighted_sum D (j + 1) (fun i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i)) (modular_pair_constructions.modular_function_lifted_from_index p j 1)) = 0 := by
    have h := modular_pair_constructions.indep_add_left_cancels inverse_entries_bound (ny.apply_satisfies _ u0) successor_x equiv_fixed_point_identity h_exists_5
    rwa [op_zero_right, zero_cone_shift_subtraction_properties] at h
  have h_orthogonality_5 : inner_product_form (mollifier_function_construction S (j + 1) a (modular_pair_constructions.modular_function_lifted_from_index p j 0)) (mollifier_function_construction S (j + 1) c (modular_pair_constructions.modular_function_lifted_from_index p j 1)) = 0 := by
    have h := modular_pair_constructions.indep_add_left_cancels inverse_entries_bound ((cone_construction_is_cone S ha).apply_satisfies _ u0) fx equiv_fixed_point_identity fx'
    rwa [op_zero_right, zero_cone_shift_subtraction_properties] at h
  have hn := (busemann_parallel_dist_comparison R.top_relation drop_first_var_aeval ceiling_quotient_formula n0 n1).2 (by rw [h_orthogonality_5, h_inner_product_5])
  unfold probabilistic_independence_bounds.corner_distance_structure at hn ⊢
  rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _
    (ad_level_zero_maps_to_level_k.indep_implies_determined (indep_add_mem (fx.mono indep_left) (fx'.mono indep_right)))
    (ad_level_zero_maps_to_level_k.indep_implies_determined (indep_add_mem (successor_x.mono indep_left) (h_exists_5.mono indep_right)))] at hn
  exact hn

theorem pairwise_decomposition (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₀ E₁ : product_finite_type → ZMod (p ^ n)) :
    cone_module_from_family S n ![a, c] (fun ω => ![E₀ ω, E₁ ω]) = mollifier_function_construction S n a E₀ ⊞₂ mollifier_function_construction S n c E₁ := by
  unfold cone_module_from_family
  rw [modular_pair_constructions.finset_sum_split_two]
  rfl

theorem pair_preserves_support_condition {E₀ E₁ : product_finite_type → ZMod (p ^ n)} (h : uniform_random_variable (shifted_pair E₀ E₁)) : uniform_random_variable fun ω => ![E₀ ω, E₁ ω] := by
  have h' := (probabilistic_independence_bounds.equidistributed_pair_iff (E₁ := E₀) (E₂ := E₁)).2 h
  convert h' using 2 with ω
  funext α
  fin_cases α <;> rfl

include S in
theorem shift_subtraction_identity (ha : decreasing_truncated_sequence_prop n a) (θ : ℝ≥0) :
    cross_sum_p_adic p n a (fun i μ => a i μ - θ) - θ * top_val p n (fun i μ => a i μ - θ) =
      cross_sum_p_adic p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.prime_bound_2
  obtain ⟨hfin, hm, -⟩ := D.measure_properties_quadratic_form_energy_orthogonality_3
  unfold cross_sum_p_adic top_val
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := sieve_construction_is_valid (p := p) ha i
  have hs : measurable_bdd_above_on_Ico p fun μ => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ - θ := hi.comp_2 measurable_const
  simp only [sub_commutes, inner_product_module_map_teichmuller, integral_single]
  rw [← D.dense_system_measure_is_canonical hp, ← integral_const_mul, ← integral_sub]
  · congr 1
    funext μ
    rcases le_total (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ) θ with h | h
    · simp [tsub_eq_zero_of_le h]
    · rw [NNReal.coe_sub h]
      ring
  · simpa using (hi.mul hs).smooth_function_integrable (m := D.m) hm
  · simpa using (hs.smooth_function_integrable (m := D.m) hm).const_mul (θ : ℝ)

theorem convolution_shift_compatibility_cone_shift_subtraction_properties {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop (j + 1) a) (hc : decreasing_truncated_sequence_prop (j + 1) c) (θ : ℝ≥0) :
    probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W θ (mollifier_function_construction S (j + 1) a (modular_pair_constructions.modular_function_lifted_from_index p j 0) ⊞₂ mollifier_function_construction S (j + 1) c (modular_pair_constructions.modular_function_lifted_from_index p j 1)) =
      mollifier_function_construction S (j + 1) (fun i μ => a i μ - θ) (modular_pair_constructions.modular_function_lifted_from_index p j 0) ⊞₂
        mollifier_function_construction S (j + 1) (fun i μ => c i μ - θ) (modular_pair_constructions.modular_function_lifted_from_index p j 1) := by
  have g_at_base := modular_pair_constructions.coset_membership_single_index (p := p) (j := j) 0
  have g1 := modular_pair_constructions.coset_membership_single_index (p := p) (j := j) 1
  have ad_level_zero_maps_to_level_k : modular_pair_constructions.span_relation_cone_pairing_decomposition (modular_pair_constructions.pair_index_finset p j 0 1) (modular_pair_constructions.case_q_with_r_or_x p j 0 1) := modular_pair_constructions.distinct_cosets_dependence_pair (by norm_num)
  have pair_neq_f1 : Disjoint ({modular_pair_constructions.pair_index_with_even_embedding p j 0} : Finset pair_index_type_entropy_decomposition_determinant) {modular_pair_constructions.pair_index_with_even_embedding p j 1} := by
    rw [Finset.disjoint_singleton]
    exact fun h => absurd (modular_pair_constructions.encoding_injective_modular_pair_constructions.1 h) (by norm_num)
  have inverse_entries_bound : Indep (modular_pair_constructions.modular_function_lifted_from_index p j 0) (modular_pair_constructions.modular_function_lifted_from_index p j 1) := g_at_base.indep_2 g1 pair_neq_f1
  have u0 := g_at_base.unit_interval_measure
  have u1 := g1.unit_interval_measure
  have hp : 3 ≤ p := le_trans (by norm_num) S.prime_bound_2
  have ha' := subtraction_preserves_property ha θ
  have hc' := subtraction_preserves_property hc θ
  have hA : ∀ α, decreasing_truncated_sequence_prop (j + 1) (![a, c] α) := Fin.forall_fin_two.2 ⟨ha, hc⟩
  have hA' : ∀ α, decreasing_truncated_sequence_prop (j + 1) (![fun i μ => a i μ - θ, fun i μ => c i μ - θ] α) := Fin.forall_fin_two.2 ⟨ha', hc'⟩
  have hF := pair_preserves_support_condition (n := j + 1) ad_level_zero_maps_to_level_k.unit_interval_measure
  have hu : stabilizer_of_coloring (modular_pair_constructions.case_q_with_r_or_x p j 0 1)
      (mollifier_function_construction S (j + 1) a (modular_pair_constructions.modular_function_lifted_from_index p j 0) ⊞₂ mollifier_function_construction S (j + 1) c (modular_pair_constructions.modular_function_lifted_from_index p j 1)) :=
    indep_add_mem (((cone_construction_is_cone S ha).eqv.span_implies u0).mono indep_left) (((cone_construction_is_cone S hc).eqv.span_implies u1).mono indep_right)
  have boolean_component_weight : stabilizer_of_coloring (modular_pair_constructions.case_q_with_r_or_x p j 0 1) (mollifier_function_construction S (j + 1) (fun i μ => a i μ - θ) (modular_pair_constructions.modular_function_lifted_from_index p j 0) ⊞₂
      mollifier_function_construction S (j + 1) (fun i μ => c i μ - θ) (modular_pair_constructions.modular_function_lifted_from_index p j 1)) :=
    indep_add_mem (((cone_construction_is_cone S ha').eqv.span_implies u0).mono indep_left) (((cone_construction_is_cone S hc').eqv.span_implies u1).mono indep_right)
  set u := mollifier_function_construction S (j + 1) a (modular_pair_constructions.modular_function_lifted_from_index p j 0) ⊞₂ mollifier_function_construction S (j + 1) c (modular_pair_constructions.modular_function_lifted_from_index p j 1) with h_u_exists_2
  set v := mollifier_function_construction S (j + 1) (fun i μ => a i μ - θ) (modular_pair_constructions.modular_function_lifted_from_index p j 0) ⊞₂
      mollifier_function_construction S (j + 1) (fun i μ => c i μ - θ) (modular_pair_constructions.modular_function_lifted_from_index p j 1) with h_composed_bound
  have h_reindex : ∀ i : ℕ, ∃ B : partition_block, B.Is (modular_pair_constructions.case_q_with_r_or_x p j 0 1) ∧ modular_pair_constructions.shifted_filter_element j θ u i = u ⊞₂ θ • B.tag_negate W := by
    intro i
    have gl_int_to_matrix_R : modular_pair_constructions.span_relation_cone_pairing_decomposition (modular_pair_constructions.pair_index_finset p j (2 * i + 2) (2 * i + 3)) (modular_pair_constructions.case_q_with_r_or_x p j (2 * i + 2) (2 * i + 3)) :=
      modular_pair_constructions.distinct_cosets_dependence_pair (by omega)
    have hd : Disjoint (modular_pair_constructions.pair_index_finset p j 0 1) (modular_pair_constructions.pair_index_finset p j (2 * i + 2) (2 * i + 3)) :=
      modular_pair_constructions.cosets_disjoint ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨B, hB, hneg⟩ := (modular_pair_constructions.existence_of_basis_elements_for_disjoint_indices (W := W) ad_level_zero_maps_to_level_k gl_int_to_matrix_R hd).1
    exact ⟨B, hB, by rw [hneg]; rfl⟩
  have hK := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (modular_pair_constructions.case_q_with_r_or_x p j 0 1)
  have h_x_eq_inv_mul_y : ∀ i, probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W θ u = preserves_truncation (modular_pair_constructions.case_q_with_r_or_x p j 0 1) (modular_pair_constructions.shifted_filter_element j θ u i) := by
    intro i
    obtain ⟨B, hB, hs⟩ := h_reindex i
    rw [hs]
    exact eq_G_minus hB hu θ
  have h_orth_bound : ∀ i, norm_from_origin (probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W θ u) ^ 2 ≤ inner_product_form (modular_pair_constructions.shifted_filter_element j θ u (0 + i)) (probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W θ u) := by
    intro i
    have h : inner_product_form (modular_pair_constructions.shifted_filter_element j θ u (0 + i)) (preserves_truncation (modular_pair_constructions.case_q_with_r_or_x p j 0 1) (modular_pair_constructions.shifted_filter_element j θ u (0 + i))) =
        norm_from_origin (preserves_truncation (modular_pair_constructions.case_q_with_r_or_x p j 0 1) (modular_pair_constructions.shifted_filter_element j θ u (0 + i))) ^ 2 :=
      (projection_properties_probabilistic_independence_bounds_3 hK.1 hK.2 (modular_pair_constructions.shifted_filter_element j θ u (0 + i))).2.1
    rw [h_x_eq_inv_mul_y (0 + i)]
    exact h.ge
  set ξ := digit_weighted_sum D (j + 1) ((fun i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) - fun _ _ => θ) (modular_pair_constructions.modular_function_lifted_from_index p j 0) ⊞₂
      digit_weighted_sum D (j + 1) ((fun i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i)) - fun _ _ => θ) (modular_pair_constructions.modular_function_lifted_from_index p j 1) with hξ
  obtain ⟨C, hC⟩ := modular_pair_constructions.zmod_shift_division D hp (sieve_construction_is_valid (p := p) ha) (sieve_construction_is_valid (p := p) hc) θ hu
    (cone_sum_comparison S ha hc) hξ
  have bound_monotone_exponent : ∀ N : ℕ, norm_from_origin (probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W θ u) ^ 2 ≤ norm_from_origin ξ ^ 2 + C / (N + 1) := by
    intro N
    obtain ⟨r, -, hr, -⟩ := hC 0 N
    have h1 := modular_pair_constructions.distance_lower_bound_for_partial_sum (u := fun i => modular_pair_constructions.shifted_filter_element j θ u (0 + i)) h_orth_bound N
    have h2 := (le_abs_self _).trans
      (inner_le_norm_mul_norm_normed_cone_structure_3 (stab_preserved_under (fun i => modular_pair_constructions.shifted_filter_element j θ u (0 + i)) N) (probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W θ u))
    have quadratic_form_real_part_nonnegativity : 0 ≤ norm_from_origin (probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W θ u) := dist_nonneg
    have corollary_Q : 0 ≤ norm_from_origin (stab_preserved_under (fun i => modular_pair_constructions.shifted_filter_element j θ u (0 + i)) N) := dist_nonneg
    have hb : norm_from_origin (probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W θ u) ≤ norm_from_origin (stab_preserved_under (fun i => modular_pair_constructions.shifted_filter_element j θ u (0 + i)) N) := by
      nlinarith
    nlinarith [sq_nonneg r, mul_self_le_mul_self quadratic_form_real_part_nonnegativity hb]
  have hle : norm_from_origin (probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W θ u) ^ 2 ≤ norm_from_origin ξ ^ 2 := by
    have ht : Tendsto (fun N : ℕ => norm_from_origin ξ ^ 2 + C * (1 / ((N : ℝ) + 1))) atTop (𝓝 (norm_from_origin ξ ^ 2 + C * 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
    rw [mul_zero, add_zero] at ht
    exact ge_of_tendsto' ht fun N => by rw [mul_one_div]; exact bound_monotone_exponent N
  have h_card_gamma : ∀ i, measurable_bdd_above_on_Ico p (((fun i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun i => (sieve_construction_is_valid ha i).comp_2 measurable_const
  have h_continuous_2 : ∀ i, measurable_bdd_above_on_Ico p (((fun i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i)) - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun i => (sieve_construction_is_valid hc i).comp_2 measurable_const
  have h_mul_self_sqrt : norm_from_origin v ^ 2 = cross_sum_p_adic p (j + 1) (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) +
      cross_sum_p_adic p (j + 1) (fun i μ => c i μ - θ) (fun i μ => c i μ - θ) := by
    rw [← norm_sq_eq_sq_norm, h_composed_bound, ← pairwise_decomposition S (j + 1) _ _ (modular_pair_constructions.modular_function_lifted_from_index p j 0) (modular_pair_constructions.modular_function_lifted_from_index p j 1), transform_inner_product_formula S hA' hA' hF,
      Fin.sum_univ_two]
    rfl
  have h_compose_elim : norm_from_origin ξ ^ 2 = norm_from_origin v ^ 2 := by
    rw [h_mul_self_sqrt, ← norm_sq_eq_sq_norm, hξ, (modular_pair_constructions.product_distribution_additive_split D h_card_gamma h_continuous_2 h_card_gamma h_continuous_2 ad_level_zero_maps_to_level_k.unit_interval_measure).2,
      (weight_family_linearity (D := D) h_card_gamma h_card_gamma 0 u0).2.2, (weight_family_linearity (D := D) h_continuous_2 h_continuous_2 0 u1).2.2, D.dense_system_measure_is_canonical hp]
    simp only [cross_sum_p_adic, inner_product_module_map_teichmuller, sub_commutes, Pi.sub_apply]
  obtain ⟨B, hB, hs⟩ := h_reindex 0
  have htop : B.top W = kernel_quotient_path_construction W (modular_pair_constructions.case_q_with_r_or_x p j 0 1) := by
    unfold partition_block.top kernel_quotient_path_construction
    rw [show B.block_to_move = Setoid.ker (modular_pair_constructions.case_q_with_r_or_x p j 0 1) from Eq.symm hB]
  have hsum : B.top W ⊞₂ B.tag_negate W = 0 := by
    rw [op_commutativity]
    exact modular_pair_constructions.add_top_eq_zero B
  have hip : inner_product_form (modular_pair_constructions.shifted_filter_element j θ u 0) v = inner_product_form u v - θ * inner_product_form (B.top W) v := by
    rw [hs]
    exact coordinate_projection_support.bilinear_form_shift_identity_coordinate_projection_support hsum (modular_pair_constructions.top_apply_eq (modular_pair_constructions.is_implies_measurable hB hu))
      (modular_pair_constructions.top_apply_eq (modular_pair_constructions.is_implies_measurable hB boolean_component_weight)) θ
  have huv : inner_product_form u v = cross_sum_p_adic p (j + 1) a (fun i μ => a i μ - θ) + cross_sum_p_adic p (j + 1) c (fun i μ => c i μ - θ) := by
    rw [h_u_exists_2, h_composed_bound, ← pairwise_decomposition S (j + 1) a c (modular_pair_constructions.modular_function_lifted_from_index p j 0) (modular_pair_constructions.modular_function_lifted_from_index p j 1),
      ← pairwise_decomposition S (j + 1) _ _ (modular_pair_constructions.modular_function_lifted_from_index p j 0) (modular_pair_constructions.modular_function_lifted_from_index p j 1), transform_inner_product_formula S hA hA' hF, Fin.sum_univ_two]
    rfl
  have h_f : inner_product_form (B.top W) v = top_val p (j + 1) (fun i μ => a i μ - θ) + top_val p (j + 1) (fun i μ => c i μ - θ) := by
    obtain ⟨ℒ, hfl, hmem, -, h_trace_zero⟩ :=
      S.existence_orthogonal_cone_family (n := j + 1) (E := ![modular_pair_constructions.modular_function_lifted_from_index p j 0, modular_pair_constructions.modular_function_lifted_from_index p j 1]) (probabilistic_independence_bounds.equidistributed_pair_iff.2 ad_level_zero_maps_to_level_k.unit_interval_measure)
    have hF0 : kernel_quotient_path_construction W (modular_pair_constructions.modular_function_lifted_from_index p j 0) ∈ ℒ := hmem 0 _ (Cone.gen (Or.inr (Or.inr rfl)))
    have spectrum_map_composition_2 : kernel_quotient_path_construction W (modular_pair_constructions.modular_function_lifted_from_index p j 1) ∈ ℒ := hmem 1 _ (Cone.gen (Or.inr (Or.inr rfl)))
    have hP0 := hmem 0 _ (cone_construction_forms_cone S ha' (E := modular_pair_constructions.modular_function_lifted_from_index p j 0))
    have hP1 := hmem 1 _ (cone_construction_forms_cone S hc' (E := modular_pair_constructions.modular_function_lifted_from_index p j 1))
    have w_coord_val : inner_product_form (kernel_quotient_path_construction W (modular_pair_constructions.modular_function_lifted_from_index p j 0)) (mollifier_function_construction S (j + 1) (fun i μ => c i μ - θ) (modular_pair_constructions.modular_function_lifted_from_index p j 1)) = 0 :=
      h_trace_zero 0 1 _ _ (by decide) (Cone.gen (Or.inr (Or.inr rfl))) (cone_construction_forms_cone S hc')
    have gamma_one_le_two_pow_I_one : inner_product_form (kernel_quotient_path_construction W (modular_pair_constructions.modular_function_lifted_from_index p j 1)) (mollifier_function_construction S (j + 1) (fun i μ => a i μ - θ) (modular_pair_constructions.modular_function_lifted_from_index p j 0)) = 0 :=
      h_trace_zero 1 0 _ _ (by decide) (Cone.gen (Or.inr (Or.inr rfl))) (cone_construction_forms_cone S ha')
    have e1 := hfl.add _ hF0 _ spectrum_map_composition_2 _ (hfl.box _ hP0 _ hP1)
    have e2 := hfl.add _ hP0 _ hP1 _ hF0
    have eval_rename_sum_inr_eq_aeval_map := hfl.add _ hP0 _ hP1 _ spectrum_map_composition_2
    rw [htop, show modular_pair_constructions.case_q_with_r_or_x p j 0 1 = shifted_pair (modular_pair_constructions.modular_function_lifted_from_index p j 0) (modular_pair_constructions.modular_function_lifted_from_index p j 1) from rfl, (indep_pair_map_add_and_orthogonal inverse_entries_bound).1, h_composed_bound,
      inner_symm_normed_cone_structure (kernel_quotient_path_construction W (modular_pair_constructions.modular_function_lifted_from_index p j 0) ⊞₂ kernel_quotient_path_construction W (modular_pair_constructions.modular_function_lifted_from_index p j 1)), e1, inner_symm_normed_cone_structure _ (kernel_quotient_path_construction W (modular_pair_constructions.modular_function_lifted_from_index p j 0)), e2,
      inner_symm_normed_cone_structure _ (kernel_quotient_path_construction W (modular_pair_constructions.modular_function_lifted_from_index p j 1)), eval_rename_sum_inr_eq_aeval_map, cone_inner_product_with_W S ha' u0, cone_inner_product_with_W S hc' u1, w_coord_val, gamma_one_le_two_pow_I_one]
    ring
  have ideal_restriction_norm_bound : inner_product_form (modular_pair_constructions.shifted_filter_element j θ u 0) v = norm_from_origin v ^ 2 := by
    rw [hip, huv, h_f, h_mul_self_sqrt]
    have ga := shift_subtraction_identity S ha θ
    have gc := shift_subtraction_identity S hc θ
    linarith
  have hd : dist v (preserves_truncation (modular_pair_constructions.case_q_with_r_or_x p j 0 1) (modular_pair_constructions.shifted_filter_element j θ u 0)) ^ 2 ≤
      norm_from_origin (preserves_truncation (modular_pair_constructions.case_q_with_r_or_x p j 0 1) (modular_pair_constructions.shifted_filter_element j θ u 0)) ^ 2 - (2 * inner_product_form (modular_pair_constructions.shifted_filter_element j θ u 0) v - norm_from_origin v ^ 2) :=
    (projection_properties_probabilistic_independence_bounds_3 hK.1 hK.2 (modular_pair_constructions.shifted_filter_element j θ u 0)).2.2.2.2 v boolean_component_weight
  rw [← h_x_eq_inv_mul_y 0, ideal_restriction_norm_bound] at hd
  have h2 : dist v (probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W θ u) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  exact (dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)).symm

end additive_combinatorics_sieve.Cone.cone_shift_subtraction_properties
