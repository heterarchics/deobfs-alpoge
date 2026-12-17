module

public import Proofs.filtration_measure_construction
public import Proofs.lattice_pairing_reduction
public import Proofs.bilinear_form_independence_2
public import Proofs.galois_approximation_lipschitz
public import Proofs.isometry_predicate_property
public import Proofs.quotient_seminorm_projection
public import Proofs.bilinear_form_lipschitz_bounds
public import Proofs.character_orthogonality
public import Proofs.kernel_equivariance_local
public import Proofs.convex_cone_partial_sums
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.outer_measure_properties
public import Proofs.independent_family_props
public import Proofs.entropy_dependence_restriction
public import Proofs.lattice_eval_orthogonal

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_and_height_bounds.energy_increment_sigma_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace sieve_error_offset_bounds

theorem sum_preserves_independent_property (E : main_structure_spectral_character_approximation L) {Γ σ : Type} (Z : product_finite_type → Γ) (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring Z (u i) ∧ is_nonpositive_on_special_set (u i)) :
    entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring Z (span_of_finset_pairwise s u) ∧ is_nonpositive_on_special_set (span_of_finset_pairwise s u) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [entropy_decomposition_determinant.probabilistic_independence_bounds.smul_finite_sum]
    exact congrArg (span_of_finset_pairwise s) (funext fun i => (hu i).1 g hg)
  · unfold span_of_finset_pairwise
    generalize s.toList = l
    induction l with
    | nil => exact (additive_combinatorics_sieve.Field.field_galois_approximation.bilinear_form_properties.zero_is_independent_and_has_property E.w.tomasking_structure Z).2
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact (additive_combinatorics_sieve.Field.Ext.norm_add_nonneg_smul E.w.tomasking_structure.toExt).2.1 _ _ (hu i).2 ih

theorem recursive_construction_properties (E : main_structure_spectral_character_approximation L) (σ : ℕ → ℝ) (r : ℕ) {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q)
    (hres : ∀ j, Loc (E.lift_to_power (j + 1) X) ∧ measurable_wrt (E.lift_to_power (j + 1) X) X) :
    (E.weighted_sum_motive σ r X).step_mean = 0 ∧ entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring X (E.weighted_sum_motive σ r X) ∧ is_nonpositive_on_special_set (E.weighted_sum_motive σ r X) := by
  have hpp : ∀ j, additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto E.w.tomasking_structure ((σ j - σ (j + 1)).toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) X)) :=
    fun j => (additive_combinatorics_sieve.Field.field_galois_approximation.to_is_integral (hres j).1).smul _
  refine ⟨?_, sum_preserves_independent_property E X _ _ fun j => ⟨?_, (hpp j).apply_satisfies⟩⟩
  · unfold main_structure_spectral_character_approximation.weighted_sum_motive
    rw [additive_combinatorics_sieve.Field.field_galois_approximation.sum_zero_mean]
    exact Finset.sum_eq_zero fun j _ => (hpp j).F_map_mean_zero
  · intro g hg
    rw [smul_comm g, ((entropy_decomposition_determinant.probabilistic_independence_bounds.W_Z_satisfies_predicate (hres j).1).mono (hres j).2) g hg]

theorem locality_and_approximation_of_iterated_map (E : main_structure_spectral_character_approximation L) {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (hX : Loc X) (k : ℕ) :
    Loc (E.lift_to_power k X) ∧ measurable_wrt (E.lift_to_power k X) X := by
  refine ⟨hX.comp fun x => basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ k) (lift_vec_to_O (E.w.basis_poly_term 1) x), fun ω ω' h => ?_⟩
  show basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ k) (lift_vec_to_O (E.w.basis_poly_term 1) (X ω)) = basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ k) (lift_vec_to_O (E.w.basis_poly_term 1) (X ω'))
  rw [h]

theorem sigma_height_lower_bound (E : main_structure_spectral_character_approximation L) (F : E.filtration_data_diophantine_approximation_main_10)
    (hres : ∀ j, Loc (E.lift_to_power (j + 1) F.X.select_vector) ∧ measurable_wrt (E.lift_to_power (j + 1) F.X.select_vector) F.X.select_vector)
    (u' : E.w.W.M.F) (hu' : field_galois_approximation.field_surj_onto E.w.tomasking_structure u') (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (kernel_quotient_path_construction E.w.W F.X.V) u')
    (transition_bound : ∀ y : E.w.W.M.F, is_nonpositive_on_special_set y → stabilizer_of_coloring F.X.select_vector y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W F.X.V) u' y) :
    -(F.σ 0 * H F.X.V) ≤ E.S.b u' (E.S.base_point F.sigma_plus_vertex) := by
  have hU := F.X.unit_interval_measure
  have h_subset_orbit : uniform_random_variable F.X.select_vector := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst hU
  have hV : uniform_random_variable F.X.V := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.pair_independent_snd hU)
  have h_ae_linear : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep F.X.select_vector F.X.V :=
    (entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.indep_2 hU).mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have loc_of_v : Loc F.X.V := hV.1
  have h_sigma_exists : 0 ≤ F.σ 0 := by
    have := F.sigma_antitone (Nat.zero_le F.r)
    rw [F.flow_inv_invariant F.r le_rfl] at this
    exact this
  set t : ℝ≥0 := (F.σ 0).toNNReal with ht
  set y := kernel_quotient_path_construction E.w.W F.X.V with hy
  set x := E.weighted_sum_motive F.σ F.r F.X.select_vector with hx
  obtain ⟨hxm, h_stabilizer_35, h_alpha_coord_eq⟩ := recursive_construction_properties E F.σ F.r F.X.select_vector hres
  have h_field_surj_4 : additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto E.w.tomasking_structure y := additive_combinatorics_sieve.Field.field_galois_approximation.to_is_integral loc_of_v
  have h_height_bound_3 : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring F.X.V y := entropy_decomposition_determinant.probabilistic_independence_bounds.W_Z_satisfies_predicate loc_of_v
  have h_orthogonality_2 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate y u' x := transition_bound x h_alpha_coord_eq h_stabilizer_35
  have map_ne_zero_proof : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate y u' y := step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_point_n h_le_two_s_minus_t
  have h_orthogonal_10 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate y u' u' := step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.between_self h_le_two_s_minus_t
  have sum_eq_zero_2 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (t • y) (t • u') := h_le_two_s_minus_t.smul t
  have hkx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (t • y) (t • u') x := step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_smul_pair h_le_two_s_minus_t h_orthogonality_2 t
  have hku : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (t • y) (t • u') u' := step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_smul_pair h_le_two_s_minus_t h_orthogonal_10 t
  have ball_bounded_prop := spectral_character_approximation.dense_embedding_data.bilinear_shift_identity E.S (h_field_surj_4.smul t) (hu'.smul t) sum_eq_zero_2 hkx hku hxm hu'.F_map_mean_zero
  have h_sigma_vertex_bound : F.sigma_plus_vertex = x ⊞₂ t • y := rfl
  rw [h_sigma_vertex_bound, ball_bounded_prop]
  have hbase : inner_product_form u' x ≤ E.S.b u' (E.S.base_point x) := by
    have := (E.S.pair_equiv_fin_mul.inner_product_and_distance_inequality u' x).1
    rwa [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hu'.F_map_mean_zero, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hxm] at this
  have hyx : inner_product_form y x = 0 := by
    have h2 := additive_combinatorics_sieve.Field.field_galois_approximation.bilinear_form_properties.bilinear_form_additivity_bilinear_form_properties E.w.tomasking_structure h_ae_linear (a := x) (a' := 0) (b := 0) (b' := y)
      ⟨h_stabilizer_35, h_alpha_coord_eq⟩ (additive_combinatorics_sieve.Field.field_galois_approximation.bilinear_form_properties.zero_is_independent_and_has_property E.w.tomasking_structure F.X.select_vector)
      (additive_combinatorics_sieve.Field.field_galois_approximation.bilinear_form_properties.zero_is_independent_and_has_property E.w.tomasking_structure F.X.V) ⟨h_height_bound_3, h_field_surj_4.apply_satisfies⟩
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
    simpa using h2
  have h_tendsto_sum : inner_product_form u' x = 0 := by
    have h1 := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization h_le_two_s_minus_t x).1 h_orthogonality_2
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure x y, hyx] at h1
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
    linarith
  have h_eval_pair : inner_product_form y y = H F.X.V := by
    rw [normed_smul_metric_space.norm_sq_eq_sq_norm, hy, entropy_decomposition_determinant.probabilistic_independence_bounds.norm_sq_W_eq_H loc_of_v]
  have huy : inner_product_form u' (t • y) = -(F.σ 0 * H F.X.V) := by
    have h1 := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization h_le_two_s_minus_t y).1 map_ne_zero_proof
    rw [normed_smul_metric_space.inner_smul_right_normed_cone_structure, normed_smul_metric_space.inner_symm_normed_cone_structure u' y, ht, Real.coe_toNNReal _ h_sigma_exists]
    rw [h_eval_pair] at h1
    have : inner_product_form y u' = -H F.X.V := by linarith
    rw [this]
    ring
  linarith

end sieve_error_offset_bounds

theorem sigma_height_lower_bound_uniform (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
    ∀ u' : E.w.W.M.F, field_galois_approximation.field_surj_onto E.w.tomasking_structure u' → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (kernel_quotient_path_construction E.w.W F.X.V) u' →
      (∀ y : E.w.W.M.F, stabilizer_of_coloring F.X.V y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W F.X.V) u' y) →
      (∀ y : E.w.W.M.F, is_nonpositive_on_special_set y → stabilizer_of_coloring F.X.select_vector y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W F.X.V) u' y) →
      -(F.σ 0 * H F.X.V) - E.g.β * (E.Z ^ k)⁻¹ / 2 ≤ E.S.b u' (E.S.base_point F.sigma_plus_vertex) := by
  intro k
  refine ⟨0, 0, fun E _ F _ u' hu' h_le_two_s_minus_t _ transition_bound => ?_⟩
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.lower_bound_z
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.beta_pos_x.le (inv_nonneg.2 (pow_pos h_z_nonneg k).le)
  have := sieve_error_offset_bounds.sigma_height_lower_bound E F (fun j =>
    sieve_error_offset_bounds.locality_and_approximation_of_iterated_map E F.X.select_vector (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst F.X.unit_interval_measure).1 (j + 1)) u' hu' h_le_two_s_minus_t transition_bound
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_and_height_bounds.energy_increment_sigma_height_bounds

end
