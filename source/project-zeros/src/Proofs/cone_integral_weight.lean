module
public import Proofs.cone_bound_integrals
public import Proofs.cone_evaluation_embedding

public import Proofs.cone_bound_integrals
public import Proofs.cone_evaluation_embedding
public import Proofs.weight_preserving_vanishing
public import Proofs.cone_eval_mod_p
public import Proofs.cone_separation_identity
public import Proofs.finite_product_relation
public import Proofs.pairing_nonnegativity
public import Proofs.weighted_sum_relations
public import Proofs.orthogonal_lift_decomposition
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.galois_descent_morphism
public import Proofs.perturbed_embedding_order
public import Proofs.product_mmf_pairing
public import Proofs.finset_sum_pair_ops
public import Proofs.antipodal_normed_cone
public import Proofs.cone_set_integrability
public import Proofs.p_adic_grid_measure
public import Proofs.zmod_gauss_sum_decomposition_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_integral_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.cone_evaluation_bounds.cone_pairing_nonnegativity

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}


theorem additive_combination_existence_cone_integral_properties {a : mono_data r} (ha : all_satisfy_predicate 1 a) (ι : ℕ ↪ ℕ) (w : option_int_type) :
    (partition_block.identity_basis (character_set_range (p ^ (0 + 1)) ι (r + 1))).is_pull_family (cone_family_by_option_int S 1 a (embedding_zmod_evaluation ι r) w) := by
  have hfix := cone_eval_is_nonneg S ha (cone_separation_and_measure.construction_cone_separation_and_measure_2 (p := p) (ι := ι) (r := r)) w
  have not_indep_x : DependsOn (embedding_zmod_evaluation (p := p) ι r) ((character_set_range (p ^ (0 + 1)) ι (r + 1) : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
    intro x y h
    funext l
    exact dep_on_indexed_element (m := 0) (l := (l : ℕ)) (I := character_set_range (p ^ (0 + 1)) ι (r + 1))
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)) h
  exact modular_pair_constructions.membership_iff_modular_pair_constructions.2 (hfix.indep_implies_determined not_indep_x)

theorem block_2 {a b : mono_data r} (ha : all_satisfy_predicate 1 a) (hb : all_satisfy_predicate 1 b) (ι : ℕ ↪ ℕ) (w : option_int_type) {y : W.M.F}
    (hy : (partition_block.identity_basis (character_set_range (p ^ (0 + 1)) ι (r + 1))).twisted_all_steps_in_complement W y) :
    cone_family_by_option_int S 1 (a + b) (embedding_zmod_evaluation ι r) w ⊞₂ y = cone_family_by_option_int S 1 a (embedding_zmod_evaluation ι r) w ⊞₂ (cone_family_by_option_int S 1 b (embedding_zmod_evaluation ι r) w ⊞₂ y) := by
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (embedding_zmod_evaluation (p := p) ι r) := cone_separation_and_measure.construction_cone_separation_and_measure_2 (p := p) (ι := ι) (r := r)
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ (c : ℝ≥0) (t : mono_data r), all_satisfy_predicate 1 t → all_satisfy_predicate 1 (c • t) := by
    intro c t ht i
    obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ht i
    refine ⟨fun m => (h1 m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hB m μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h3 m μ) zero_le
    · simp only [Pi.smul_apply, h4 m hm, _root_.smul_zero]
  let K : Set W.M.F := {z | ∃ c : mono_data r, all_satisfy_predicate 1 c ∧ z = cone_family_by_option_int S 1 c (embedding_zmod_evaluation ι r) w}
  have hK : convex_cone_with_addition K := by
    refine ⟨⟨0 • a, aeval_homogeneous_scaling_span_integrality_transcendence 0 a ha, ?_⟩, ?_, ?_⟩
    · rw [linear_in_first_arg S ha 0 one_point_weighted_sum_probabilistic_independence_bounds w, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
    · rintro c z ⟨t, ht, rfl⟩
      exact ⟨c • t, aeval_homogeneous_scaling_span_integrality_transcendence c t ht, (linear_in_first_arg S ht c one_point_weighted_sum_probabilistic_independence_bounds w).symm⟩
    · rintro z ⟨t, ht, rfl⟩ z' ⟨t', ht', rfl⟩
      have h_norm_sq_nonneg : all_satisfy_predicate 1 (t + t') := by
        intro i
        obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ht i
        obtain ⟨h_coeff_eq_5, ⟨B', hB'⟩, h_g3_fixed, h_a4_ne_zero⟩ := ht' i
        refine ⟨fun m => (h1 m).add (h_coeff_eq_5 m), ⟨B + B', fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
        · simp only [Pi.add_apply]
          exact add_le_add (hB m μ) (hB' m μ)
        · simp only [Pi.add_apply]
          exact add_le_add (h3 m μ) (h_g3_fixed m μ)
        · simp only [Pi.add_apply, h4 m hm, h_a4_ne_zero m hm, add_zero]
      exact ⟨t + t', h_norm_sq_nonneg, (cone_eval_additive S ht ht' one_point_weighted_sum_probabilistic_independence_bounds w).symm⟩
  have hN : ∀ x ∈ K, is_nonpositive_on_special_set x ∧ (partition_block.identity_basis (character_set_range (p ^ (0 + 1)) ι (r + 1))).is_pull_family x := by
    rintro x ⟨t, ht, rfl⟩
    exact ⟨cone_eval_is_integral S ht one_point_weighted_sum_probabilistic_independence_bounds w, additive_combination_existence_cone_integral_properties S ht ι w⟩
  have h0 : (partition_block.identity_basis (character_set_range (p ^ (0 + 1)) ι (r + 1))).twisted_all_steps_in_complement W (0 : W.M.F) := (partition_block.set_properties _).1.zero
  have h := (pythagorean_set_decomposition hK hN ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h0 hy).2.2
  rw [op_zero_right, midpoint_zero_left] at h
  rw [cone_eval_additive S ha hb one_point_weighted_sum_probabilistic_independence_bounds w, h]

theorem cone_integral_additivity (f f' g g' : ℝ → ℝ≥0) :
    linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (f + f')) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (g + g')) =
      linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 f) (additive_combinatorics_sieve.Cone.truncate_at_j 1 g) + linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 f') (additive_combinatorics_sieve.Cone.truncate_at_j 1 g') := by
  funext i j μ
  simp only [linear_weight_family, additive_combinatorics_sieve.Cone.truncate_at_j, Pi.add_apply]
  split_ifs <;> simp [smul_add, Pi.add_apply] <;> ring

theorem convex_combination_integrable {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : all_satisfy_predicate 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 f) (additive_combinatorics_sieve.Cone.truncate_at_j 1 g)) := by
  obtain ⟨cross_coefficient_bilinear_form, hBf⟩ := hfb
  obtain ⟨derivation_wronskian_galois_invariance, hBg⟩ := hgb
  intro i
  refine ⟨fun m => ?_, ⟨(r : ℝ≥0) * cross_coefficient_bilinear_form + derivation_wronskian_galois_invariance, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [linear_weight_family, additive_combinatorics_sieve.Cone.truncate_at_j]
    split_ifs
    · exact (hf.const_smul _).add hg
    · exact ((measurable_const).const_smul _).add measurable_const
  · simp only [linear_weight_family, additive_combinatorics_sieve.Cone.truncate_at_j]
    split_ifs
    · rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      refine add_le_add (mul_le_mul (by exact_mod_cast Nat.sub_le r i) (hBf μ) zero_le zero_le) (hBg μ)
    · simp
  · have hm' : ¬ m + 1 < 1 := by omega
    simp [linear_weight_family, additive_combinatorics_sieve.Cone.truncate_at_j, hm']
  · have hm' : ¬ m < 1 := by omega
    simp [linear_weight_family, additive_combinatorics_sieve.Cone.truncate_at_j, hm']

omit [Fact p.Prime] in
theorem omega_c_implies_r_property (ω c : ℕ → ℝ → ℝ≥0) : modulus_growth_condition_sieve_constructions p (linear_weight_family r ω c) := by
  intro i j μ _
  simp only [linear_weight_family, Pi.add_apply, Pi.smul_apply]
  refine add_le_add (nsmul_le_nsmul_left zero_le ?_) le_rfl
  simp only [Fin.val_succ, Fin.val_castSucc]
  omega

omit [Fact p.Prime] in
theorem finite_sum_measurable_bounded {κ : Type} (U : κ → Set ℝ) (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ open_interval_one_to_p p) (a : κ → ℝ≥0)
    (T : Finset κ) : Measurable (∑ k ∈ T, a k • combined_subspace (U k)) ∧ ∃ B : ℝ≥0, ∀ μ, (∑ k ∈ T, a k • combined_subspace (U k)) μ ≤ B := by
  have hg : ∀ k, Measurable (combined_subspace (U k)) := fun k =>
    measurable_real_toNNReal.indicator (hU k).1.measurableSet
  have hb : ∀ k μ, combined_subspace (U k) μ ≤ (p : ℝ≥0) := by
    intro k μ
    by_cases hμ : μ ∈ U k
    · simp only [combined_subspace, Set.indicator_of_mem hμ]
      have h := ((hU k).2 hμ).2
      exact Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast h.le)
    · simp [combined_subspace, Set.indicator_of_notMem hμ]
  have hm := Finset.measurable_sum T (fun k _ => (hg k).const_smul (a k))
  have e : (∑ k ∈ T, a k • combined_subspace (U k)) = fun μ => ∑ k ∈ T, (a k • combined_subspace (U k)) μ := by
    funext μ
    exact Finset.sum_apply μ T _
  refine ⟨e ▸ hm, ⟨∑ k ∈ T, a k * p, fun μ => ?_⟩⟩
  rw [Finset.sum_apply]
  exact Finset.sum_le_sum fun k _ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hb k μ) zero_le

theorem disjoint_sum_vanishes_outside {κ : Type} (U : κ → Set ℝ) (hdisj : Pairwise (Function.onFun Disjoint U)) (a : κ → ℝ≥0)
    {T : Finset κ} {k : κ} (hk : k ∉ T) : ∀ μ ∈ U k, (∑ j ∈ T, a j • combined_subspace (U j)) μ = 0 := by
  intro μ hμ
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjk : j ≠ k := fun h => hk (h ▸ hj)
  have log_height_bound_2 : μ ∉ U j := fun h' => Set.disjoint_left.1 (hdisj hjk) h' hμ
  simp [combined_subspace, Set.indicator_of_notMem log_height_bound_2]

def cone_indicator_def (r : ℕ) (U : Set ℝ) : mono_data r := fun _ => additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)

omit [W.IsDense] in
theorem cone_indicator_property (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) :
    all_satisfy_predicate 1 (cone_indicator_def r U) := fun _ =>
  additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_measure_is_fejer_kernel_sequence (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl

theorem cone_embedding_identity {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ open_interval_one_to_p p)
    (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (ι : ℕ ↪ ℕ) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S 1 (cone_indicator_def r U) (embedding_zmod_evaluation ι r) = S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) := by
  rw [entropy_decomposition_determinant.module_map_teichmuller.low_filtration_decomposition.low_eq_constant_vector, S.constructed_object_factors_through_evaluation h_theta_param_2.pf (fun _ => le_rfl)]
  simp only [additive_combinatorics_sieve.Cone.cone_module_from_family, zeta_measure_structure.g_function_construction]
  refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
  have hc : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (combined_subspace U) = combined_subspace U := by simpa using additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_scaling_idempotent (p := p) hUI 1
  have hf : (fun ω => embedding_zmod_evaluation ι r ω α) = teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r (1 : transfer_structure_congruence p 0) (α : ℕ)) := by
    funext ω
    simp only [embedding_zmod_evaluation, scaled_grid_lattice.identity_coeff_at_index]
  rw [hf]
  simp [additive_combinatorics_sieve.mollifier_function_construction, additive_combinatorics_sieve.Cone.truncate_at_j, hc, cone_indicator_def]

omit [W.IsDense] [Fact p.Prime] in
theorem decomposition_cone_integral_properties (U : Set ℝ) (δ σ : ℝ≥0) :
    cone_indicator_family r U δ σ = δ • decreasing_scalar_cone_sequence r 1 (combined_subspace U) + (σ - δ * (r : ℝ≥0) / 2) • cone_indicator_def r U := by
  funext i j μ
  by_cases hj : j < 1
  · simp only [cone_indicator_family, decreasing_scalar_cone_sequence, cone_indicator_def, additive_combinatorics_sieve.Cone.truncate_at_j, hj, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    ring
  · simp [cone_indicator_family, decreasing_scalar_cone_sequence, cone_indicator_def, additive_combinatorics_sieve.Cone.truncate_at_j, hj]

theorem split_formula (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p)
    (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (ι : ℕ ↪ ℕ) (δ σ : ℝ≥0) (w : option_int_type) :
    cone_family_by_option_int S 1 (cone_indicator_family r U δ σ) (embedding_zmod_evaluation ι r) w =
      δ • cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) w ⊞₂ (σ - δ * (r : ℝ≥0) / 2) • S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) := by
  have hU := cone_separation_and_measure.open_subset_x (r := r) hW hUo hUI
  have hK := cone_indicator_property (r := r) hW hUo hUI
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (embedding_zmod_evaluation (p := p) ι r) := cone_separation_and_measure.construction_cone_separation_and_measure_2
  have h_ssup_mem : all_satisfy_predicate 1 (δ • decreasing_scalar_cone_sequence r 1 (combined_subspace U)) := fun i => additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions _ (hU i)
  have h_alg_map_in_e : all_satisfy_predicate 1 ((σ - δ * (r : ℝ≥0) / 2) • cone_indicator_def r U) := fun i => additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions _ (hK i)
  rw [decomposition_cone_integral_properties, cone_eval_additive S h_ssup_mem h_alg_map_in_e one_point_weighted_sum_probabilistic_independence_bounds, linear_in_first_arg S hU _ one_point_weighted_sum_probabilistic_independence_bounds, linear_in_first_arg S hK _ one_point_weighted_sum_probabilistic_independence_bounds,
    cone_eval_constant_poly S hK (fun _ => rfl) one_point_weighted_sum_probabilistic_independence_bounds, cone_embedding_identity S hUI h_theta_param_2]

theorem satisfies_property_cone_integral_properties (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (δ σ : ℝ≥0) :
    all_satisfy_predicate 1 (cone_indicator_family r U δ σ) := by
  rw [decomposition_cone_integral_properties]
  intro i
  have hU := cone_separation_and_measure.open_subset_x (r := r) hW hUo hUI i
  have hK := cone_indicator_property (r := r) hW hUo hUI i
  simp only [Pi.add_apply, Pi.smul_apply]
  exact additive_combinatorics_sieve.difference_operator_inequalities.growth_condition_addition (additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions _ hU) (additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions _ hK)

omit [Fact p.Prime] in
theorem indicator_le_nnnorm_p {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) (μ : ℝ) : (combined_subspace U μ : ℝ) ≤ p := by
  unfold combined_subspace
  by_cases h : μ ∈ U
  · rw [Set.indicator_of_mem h]
    have h2 := (hUI h).2
    simp only [Real.coe_toNNReal']
    exact max_le h2.le (Nat.cast_nonneg p)
  · rw [Set.indicator_of_notMem h]
    simp

omit [Fact p.Prime] in
theorem indicator_vanishes_outside_cone_integral_properties {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) {μ : ℝ} (h : μ ∉ open_interval_one_to_p p) : combined_subspace U μ = 0 := by
  unfold combined_subspace
  exact Set.indicator_of_notMem (fun hm => h (hUI hm)) _

omit [Fact p.Prime] in
theorem indicator_squared_integrable {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) :
    Integrable (fun μ => (combined_subspace U μ : ℝ) ^ 2) (inverse_measure_on_Ico p) := by
  have : IsFiniteMeasure (inverse_measure_on_Ico p) := module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.cone_measure_is_finite
  have hm : Measurable (fun μ => (combined_subspace U μ : ℝ) ^ 2) := by
    unfold combined_subspace
    exact ((measurable_real_toNNReal.indicator hUo.measurableSet).coe_nnreal_real).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((p : ℝ) ^ 2) (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (indicator_le_nnnorm_p hUI μ) 2

theorem coefficient_arithmetic_identity {δ σ : ℝ≥0} (h : δ * (r : ℝ≥0) / 2 ≤ σ) (i : Fin (r + 1)) :
    ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2) : ℝ≥0) : ℝ) = (δ : ℝ) * cone_evaluation_bounds.density_x r i + σ := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub h, NNReal.coe_natCast, Nat.cast_sub hi]
  simp only [cone_evaluation_bounds.density_x, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
  ring

theorem self_pairing_expansion {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) {δ σ : ℝ≥0} (h : δ * (r : ℝ≥0) / 2 ≤ σ) :
    cone_pairing_sum p 1 (cone_indicator_family r U δ σ) (cone_indicator_family r U δ σ) =
      ∑ i : Fin (r + 1), ((δ : ℝ) * cone_evaluation_bounds.density_x r i + σ) ^ 2 * ∫ μ in open_interval_one_to_p p, (combined_subspace U μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p := by
  unfold cone_pairing_sum
  refine Finset.sum_congr rfl fun i _ => ?_
  have h_k_g_snd : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_indicator_family r U δ σ i 0) =
      (δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • combined_subspace U := by
    funext μ
    unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps cone_indicator_family additive_combinatorics_sieve.Cone.truncate_at_j
    simp only [zero_lt_one, ite_true]
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · rw [Set.indicator_of_mem hμ]
    · rw [Set.indicator_of_notMem hμ]
      simp [indicator_vanishes_outside_cone_integral_properties hUI hμ]
  simp only [additive_combinatorics_sieve.Cone.cross_sum_p_adic, Finset.sum_range_one]
  rw [h_k_g_snd]
  unfold inner_product_module_map_teichmuller
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun μ hμ => by simp [indicator_vanishes_outside_cone_integral_properties hUI hμ]),
    ← coefficient_arithmetic_identity h i, ← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem weighted_sum_inequality_cone_integral_properties (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → ℝ≥0) :
    limiting_density N a * (r : ℝ≥0) / 2 ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := by
  have h1 := density_upper_bound_probabilistic_independence_bounds N a
  calc limiting_density N a * (r : ℝ≥0) / 2 ≤ (∑ v ∈ N, a v) * (r : ℝ≥0) / 2 := by gcongr
    _ = ∑ v ∈ N, (r : ℝ≥0) * a v / 2 := by rw [Finset.sum_mul, Finset.sum_div]; simp only [mul_comm]
    _ ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := Finset.sum_le_sum fun v _ => le_add_self


theorem zero_function_cone_integral_properties (N : Finset (OnePoint (ZMod p))) : limiting_density N (fun _ => (0 : ℝ≥0)) = 0 :=
  le_antisymm ((density_upper_bound_probabilistic_independence_bounds N _).trans (by simp)) zero_le

theorem cone_sum_expansion_identity {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → κ → ℝ≥0)
    {μ : ℝ} (hμ : μ ∈ open_interval_one_to_p p) :
    ∑ i : Fin (r + 1), ((additive_combinatorics_sieve.Cone.cone_scaled_sum N (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, a v k • combined_subspace (U k))) 0 μ : ℝ) *
        cone_evaluation_bounds.density_x r i + ∑ v ∈ N, (((additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, b v k • combined_subspace (U k))) 0 μ : ℝ) +
          r * ((additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, a v k • combined_subspace (U k))) 0 μ : ℝ) / 2)) ^ 2 =
      ∑ k, ∑ i : Fin (r + 1), ((limiting_density N (fun v => a v k) : ℝ) * cone_evaluation_bounds.density_x r i +
        ((∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2) : ℝ≥0) : ℝ)) ^ 2 * (combined_subspace (U k) μ : ℝ) ^ 2 := by
  classical
  have hm : μ.toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact lt_trans zero_lt_one hμ.1
  simp only [additive_combinatorics_sieve.Cone.cone_scaled_sum, additive_combinatorics_sieve.Cone.truncate_at_j, zero_lt_one, ite_true, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases h : ∃ k, μ ∈ U k
  · obtain ⟨drop_first_var_aeval, transition_matrix_existence⟩ := h
    have hg : ∀ k, combined_subspace (U k) μ = if k = drop_first_var_aeval then μ.toNNReal else 0 := by
      intro k
      split_ifs with hk
      · subst hk
        unfold combined_subspace
        rw [Set.indicator_of_mem transition_matrix_existence]
      · unfold combined_subspace
        exact Set.indicator_of_notMem (fun hk' => Set.disjoint_left.mp (hdisj hk) hk' transition_matrix_existence) _
    simp only [hg, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hf : (fun v => a v drop_first_var_aeval * μ.toNNReal / μ.toNNReal) = fun v => a v drop_first_var_aeval := by
      funext v
      exact mul_div_cancel_right₀ _ hm
    rw [hf, Finset.sum_eq_single drop_first_var_aeval (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ drop_first_var_aeval) h)]
    simp only [ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    have hs : ∑ v ∈ N, ((b v drop_first_var_aeval : ℝ) * μ.toNNReal + r * ((a v drop_first_var_aeval : ℝ) * μ.toNNReal) / 2) =
        (μ.toNNReal : ℝ) * ∑ v ∈ N, ((b v drop_first_var_aeval : ℝ) + r * (a v drop_first_var_aeval : ℝ) / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [hs]
    ring
  · simp only [not_exists] at h
    have hg : ∀ k, combined_subspace (U k) μ = 0 := fun k => by
      unfold combined_subspace
      exact Set.indicator_of_notMem (h k) _
    simp only [hg, mul_zero, Finset.sum_const_zero, zero_div, zero_function_cone_integral_properties, NNReal.coe_zero, add_zero,
      zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]

theorem cone_bound_on_disjoint_opens {κ : Type} [Fintype κ] (U : κ → Set ℝ) (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ open_interval_one_to_p p)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → κ → ℝ≥0) :
    ∑ k, cone_pairing_sum p 1 (cone_indicator_family r (U k) (limiting_density N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2)))
        (cone_indicator_family r (U k) (limiting_density N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2))) ≤
      bound p r N (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, a v k • combined_subspace (U k)))
        (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, b v k • combined_subspace (U k))) 0 := by
  classical
  have complex_structure_sq : MeasurableSet (open_interval_one_to_p p) := additive_combinatorics_sieve.Cone.cone_set_is_measurable
  have hint : ∀ k (c : ℝ), Integrable (fun μ => c * (combined_subspace (U k) μ : ℝ) ^ 2) ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)) :=
    fun k c => ((indicator_squared_integrable (hU k).1 (hU k).2).integrableOn).const_mul c
  apply le_of_eq
  unfold bound
  rw [setIntegral_congr_fun complex_structure_sq (fun μ hμ => cone_sum_expansion_identity U hdisj N a b hμ),
    integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun i _ => hint k _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [self_pairing_expansion (hU k).2 (weighted_sum_inequality_cone_integral_properties N _ _), integral_finsetSum _ (fun i _ => hint k _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]

end spectral_character_approximation.cone_integral_properties
