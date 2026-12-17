module
public import Proofs.p_adic_cone_construction
import Proofs.cone_quadratic_inequality
import Proofs.cone_decomposition_slices
import Proofs.probabilistic_independence_bounds_5
import Proofs.vojta_zmod_two_decomposition
import Proofs.kernel_equivariance_local
import Proofs.coordinate_projection_lattice
import Proofs.independent_family_props
import Proofs.uniform_random_variable_equiv
import Proofs.group_action_independence
import Proofs.lipschitz_projection
import Proofs.lattice_eval_orthogonal
import Proofs.normed_cone_structure
import Proofs.renaming_agreement_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (automorphic_data_structure_automorphic_equivariance_bounds : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem min_preserves_predicate {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (θ : ℝ≥0) : decreasing_truncated_sequence_prop n fun i μ => min (a i μ) θ := by
  refine ⟨fun m => (ha.1 m).min measurable_const, ⟨θ, fun m μ => min_le_right _ _⟩,
    fun m μ => min_le_min_right θ (ha.2.2.1 m μ), fun m hm => ?_⟩
  funext μ
  simp [ha.2.2.2 m hm]

theorem subtraction_preserves_admissibility {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (θ : ℝ≥0) : decreasing_truncated_sequence_prop n fun i μ => a i μ - θ := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => (ha.1 m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (ha.2.2.1 m μ) θ, fun m hm => ?_⟩
  funext μ
  simp [ha.2.2.2 m hm]

theorem box_op_nonexpansive_second_arg {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x x' y : X) :
    dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using shift_preserves_distance_orthogonal_shift_algebra x y x' y

theorem disjoint_support_membership {J J' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint J J') {z : W.M.F} (hz : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J' z) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (gamma_condition W (coordinate_projection_probabilistic_independence_bounds J)) (indexed_module_construction W J) z := by
  have htop : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (gamma_condition W (coordinate_projection_probabilistic_independence_bounds J)) := stabilizer_of_coloring.indep_implies_determined (W_Z_satisfies_predicate (independent_family_measure.reindex_is_local J)) (independent_family_measure.depends_on_projection J)
  have hneg : is_nonpositive_on_special_set (indexed_module_construction W J) := implies_probabilistic_independence_bounds_5 (top_level_finset_satisfies_property J)
  refine ((pairing_holds J).bilinear_form_tau_equivalence z).2 ?_
  rw [hermitian_trace_form_symmetric z, hermitian_trace_form_symmetric z, inner_disjoint_support_zero hd (loc_implies_of_construction (independent_family_measure.reindex_is_local J)) htop hz, inner_disjoint_support_zero hd hneg (coordinate_projection_support.indexed_family_in_target_set J) hz]
  simp

theorem box_decomposition_cancellation {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') {x y : W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x)
    (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' y) (θ T : ℝ≥0) :
    (((x ⊞₂ T • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) ⊞₂ (y ⊞₂ θ • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I'))) ⊞₂ T • indexed_module_construction W I) ⊞₂ θ • indexed_module_construction W I' = x ⊞₂ y := by
  have h_in_ideal_prod : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I')) := stabilizer_of_coloring.indep_implies_determined (W_Z_satisfies_predicate (independent_family_measure.reindex_is_local I')) (independent_family_measure.depends_on_projection I')
  have hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' (y ⊞₂ θ • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I')) :=
    (indexed_fixed_set_nonempty_closed I').1.box _ hy _ ((indexed_fixed_set_nonempty_closed I').1.smul θ _ h_in_ideal_prod)
  have ho := (pairing_holds (W := W) I).smul T
  have ho' := (pairing_holds (W := W) I').smul θ
  have scalar_coefficient_map : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (T • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) (T • indexed_module_construction W I) x := (pairing_holds I).mirror_smul_pair (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.transitive_via hx) T
  have metric_det_is_unit : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (T • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) (T • indexed_module_construction W I) (y ⊞₂ θ • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I')) :=
    (pairing_holds I).mirror_smul_pair (disjoint_support_membership hd hu) T
  have orthogonal_all_levels_2 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (θ • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I')) (θ • indexed_module_construction W I') x :=
    (pairing_holds I').mirror_smul_pair (disjoint_support_membership hd.symm hx) θ
  have ky' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (θ • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I')) (θ • indexed_module_construction W I') y := (pairing_holds I').mirror_smul_pair (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.transitive_via hy) θ
  have h1 : (x ⊞₂ T • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) ⊞₂ (y ⊞₂ θ • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I')) =
      (x ⊞₂ (y ⊞₂ θ • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I'))) ⊞₂ T • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) := by
    rw [op_commutativity (x ⊞₂ _) _, ← ho.smooth_add_assoc metric_det_is_unit scalar_coefficient_map, op_commutativity _ x]
  rw [h1, ho.between_add_n_identity (ho.between_add_closed scalar_coefficient_map metric_det_is_unit), ← ho'.smooth_add_assoc orthogonal_all_levels_2 ky', ho'.between_add_n_identity (ho'.between_add_closed orthogonal_all_levels_2 ky')]


theorem cone_splitting_identity {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval p, A α 0 μ ≤ T) {Θ tiling_type : Type} [Fintype Θ] [Fintype tiling_type]
    {F F' : saturation_set → σ → ZMod (p ^ n)} {Q : saturation_set → Θ} {Q' : saturation_set → tiling_type} (hU : proper_analytic_action_data (pair_height_add (pair_height_add F Q) (pair_height_add F' Q'))) :
    (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n A (fun o => F o + F' o) ⊞₂ θ • gamma_condition W (pair_height_add F' Q')) ⊞₂ T • gamma_condition W (pair_height_add F Q) =
      (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • gamma_condition W (pair_height_add F Q)) ⊞₂
        (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • gamma_condition W (pair_height_add F' Q')) := by
  have affine_theta_formula : proper_analytic_action_data (pair_height_add F Q) := hU.prod_fst_x
  have h_proper_action_4 : proper_analytic_action_data (pair_height_add F' Q') := hU.snd
  have hF : proper_analytic_action_data F := affine_theta_formula.prod_fst_x
  have hF' : proper_analytic_action_data F' := h_proper_action_4.prod_fst_x
  have hQ : proper_analytic_action_data Q := affine_theta_formula.snd
  have hQ' : proper_analytic_action_data Q' := h_proper_action_4.snd
  have hP : proper_analytic_action_data (pair_height_add (pair_height_add F F') (pair_height_add Q Q')) := by
    have := independent_family_measure.equiv_preserves_valid_config hU (Equiv.prodProdProdComm _ _ _ _)
    exact this
  have h_witness_57 : proper_analytic_action_data (pair_height_add F F') := hP.prod_fst_x
  have h_is_integral_3 : Indep Q (pair_height_add (pair_height_add F F') Q') := by
    have := independent_family_measure.equiv_preserves_valid_config hU
      { toFun := fun x => (x.1.2, ((x.1.1, x.2.1), x.2.2))
        invFun := fun y => ((y.2.1.1, y.1), (y.2.1.2, y.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact proper_analytic_action_data.indep_2 this
  have h_ceil_lt : Indep Q' (pair_height_add F F') := by
    have := independent_family_measure.equiv_preserves_valid_config hU
      { toFun := fun x => (x.2.2, ((x.1.1, x.2.1), x.1.2))
        invFun := fun y => ((y.2.1.1, y.2.2), (y.2.1.2, y.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h3 : Indep Q' (pair_height_add (pair_height_add F F') Q) := proper_analytic_action_data.indep_2 this
    exact h3.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have measurable_shifted : measurable_wrt F (pair_height_add F F') := fun _ _ h => congrArg Prod.fst h
  have h_measurable_shifted_5 : measurable_wrt F' (pair_height_add F F') := fun _ _ h => congrArg Prod.snd h
  have h_measurable_fst : measurable_wrt (pair_height_add F F') (pair_height_add (pair_height_add F F') Q') := fun _ _ h => congrArg Prod.fst h
  have h_measurable_12 : measurable_wrt Q' (pair_height_add (pair_height_add F F') Q') := fun _ _ h => congrArg Prod.snd h
  have hsum : measurable_wrt (fun o => F o + F' o) (pair_height_add F F') := fun ω ω' h => by
    simp only [pair_height_add, Prod.mk.injEq] at h
    simp only [h.1, h.2]
  rw [(indep_pair_map_add_and_orthogonal (proper_analytic_action_data.indep_2 affine_theta_formula)).1, (indep_pair_map_add_and_orthogonal (proper_analytic_action_data.indep_2 h_proper_action_4)).1, box_equivariant, box_equivariant]
  have h_decreasing_seq_5 : ∀ α, decreasing_truncated_sequence_prop n (fun i μ => min (A α i μ) θ) := fun α => min_preserves_predicate (hA α) θ
  have a_in_ball : ∀ α, decreasing_truncated_sequence_prop n (fun i μ => A α i μ - θ) := fun α => subtraction_preserves_admissibility (hA α) θ
  have h_bundle_exists := Cone.cone_decomposition_family automorphic_data_structure_automorphic_equivariance_bounds hA hT h_witness_57 (θ := θ)
  set m := Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n A (fun o => F o + F' o) with hm
  set c := Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n (fun α i μ => A α i μ - θ) F' with hl
  have theta_specialization : stabilizer_of_coloring (pair_height_add F F') m := (Cone.transform_output_property automorphic_data_structure_automorphic_equivariance_bounds hA (weighted_triple_approximation.pairwise_indep_sum h_witness_57)).mono hsum
  have A_factorial_bound : stabilizer_of_coloring (pair_height_add F F') c := (Cone.transform_output_property automorphic_data_structure_automorphic_equivariance_bounds h_decreasing_seq_5 hF).mono measurable_shifted
  have fl : stabilizer_of_coloring (pair_height_add F F') l := (Cone.transform_output_property automorphic_data_structure_automorphic_equivariance_bounds a_in_ball hF').mono h_measurable_shifted_5
  have h_stabilizer_fixed_point_2 : stabilizer_of_coloring (pair_height_add F F') (T • gamma_condition W F) := (sieve_projection_bounds.measurable_smul_closed (W_Z_satisfies_predicate hF.1) T).mono measurable_shifted
  have h_stabilizer_closed_2 : stabilizer_of_coloring (pair_height_add F F') (θ • gamma_condition W F') := (sieve_projection_bounds.measurable_smul_closed (W_Z_satisfies_predicate hF'.1) θ).mono h_measurable_shifted_5
  have le_add_dup : is_nonpositive_on_special_set (T • gamma_condition W Q) := (loc_implies_of_construction hQ.1).smul T
  have nb : is_nonpositive_on_special_set (θ • gamma_condition W Q') := (loc_implies_of_construction hQ'.1).smul θ
  have fa : stabilizer_of_coloring Q (T • gamma_condition W Q) := sieve_projection_bounds.measurable_smul_closed (W_Z_satisfies_predicate hQ.1) T
  have fb : stabilizer_of_coloring Q' (θ • gamma_condition W Q') := sieve_projection_bounds.measurable_smul_closed (W_Z_satisfies_predicate hQ'.1) θ
  have up : ∀ {x : W.M.F}, stabilizer_of_coloring (pair_height_add F F') x → stabilizer_of_coloring (pair_height_add (pair_height_add F F') Q') x := fun h => h.mono h_measurable_fst
  have stabilizer_mono_2 : stabilizer_of_coloring (pair_height_add (pair_height_add F F') Q') (θ • gamma_condition W Q') := fb.mono h_measurable_12
  have L1 : m ⊞₂ (θ • gamma_condition W F' ⊞₂ θ • gamma_condition W Q') = θ • gamma_condition W Q' ⊞₂ (m ⊞₂ θ • gamma_condition W F') := by
    rw [op_commutativity (θ • gamma_condition W F') (θ • gamma_condition W Q')]
    exact (sieve_projection_bounds.independent_free_convolution_associativity h_ceil_lt nb fb theta_specialization h_stabilizer_closed_2).symm
  have L2 : (θ • gamma_condition W Q' ⊞₂ (m ⊞₂ θ • gamma_condition W F')) ⊞₂ (T • gamma_condition W F ⊞₂ T • gamma_condition W Q) =
      T • gamma_condition W Q ⊞₂ ((θ • gamma_condition W Q' ⊞₂ (m ⊞₂ θ • gamma_condition W F')) ⊞₂ T • gamma_condition W F) := by
    rw [op_commutativity (T • gamma_condition W F) (T • gamma_condition W Q)]
    exact (sieve_projection_bounds.independent_free_convolution_associativity h_is_integral_3 le_add_dup fa
      (sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds stabilizer_mono_2 (up (sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds theta_specialization h_stabilizer_closed_2))) (up h_stabilizer_fixed_point_2)).symm
  have pade_approximation_main : (θ • gamma_condition W Q' ⊞₂ (m ⊞₂ θ • gamma_condition W F')) ⊞₂ T • gamma_condition W F =
      θ • gamma_condition W Q' ⊞₂ ((m ⊞₂ θ • gamma_condition W F') ⊞₂ T • gamma_condition W F) :=
    ((dist_add_indep_eq h_ceil_lt nb fb (sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds theta_specialization h_stabilizer_closed_2) h_stabilizer_fixed_point_2).2).symm
  have bad_reduction_condition : c ⊞₂ (T • gamma_condition W F ⊞₂ T • gamma_condition W Q) = T • gamma_condition W Q ⊞₂ (c ⊞₂ T • gamma_condition W F) := by
    rw [op_commutativity (T • gamma_condition W F) (T • gamma_condition W Q)]
    exact (sieve_projection_bounds.independent_free_convolution_associativity h_is_integral_3 le_add_dup fa (up A_factorial_bound) (up h_stabilizer_fixed_point_2)).symm
  have galois_root_adjoin : l ⊞₂ (θ • gamma_condition W F' ⊞₂ θ • gamma_condition W Q') = θ • gamma_condition W Q' ⊞₂ (l ⊞₂ θ • gamma_condition W F') := by
    rw [op_commutativity (θ • gamma_condition W F') (θ • gamma_condition W Q')]
    exact (sieve_projection_bounds.independent_free_convolution_associativity h_ceil_lt nb fb fl h_stabilizer_closed_2).symm
  have valuation_bounded_by_prime_power : (T • gamma_condition W Q ⊞₂ (c ⊞₂ T • gamma_condition W F)) ⊞₂ (θ • gamma_condition W Q' ⊞₂ (l ⊞₂ θ • gamma_condition W F')) =
      T • gamma_condition W Q ⊞₂ ((c ⊞₂ T • gamma_condition W F) ⊞₂ (θ • gamma_condition W Q' ⊞₂ (l ⊞₂ θ • gamma_condition W F'))) :=
    ((dist_add_indep_eq h_is_integral_3 le_add_dup fa (up (sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds A_factorial_bound h_stabilizer_fixed_point_2))
      (sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds stabilizer_mono_2 (up (sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds fl h_stabilizer_closed_2)))).2).symm
  have asymptotic_height_bound : (c ⊞₂ T • gamma_condition W F) ⊞₂ (θ • gamma_condition W Q' ⊞₂ (l ⊞₂ θ • gamma_condition W F')) =
      θ • gamma_condition W Q' ⊞₂ ((c ⊞₂ T • gamma_condition W F) ⊞₂ (l ⊞₂ θ • gamma_condition W F')) :=
    (sieve_projection_bounds.independent_free_convolution_associativity h_ceil_lt nb fb (sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds A_factorial_bound h_stabilizer_fixed_point_2) (sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds fl h_stabilizer_closed_2)).symm
  rw [L1, L2, pade_approximation_main, bad_reduction_condition, galois_root_adjoin, valuation_bounded_by_prime_power, asymptotic_height_bound, h_bundle_exists]


theorem cone_approximation_error_bound_additive_combinatorics_sieve {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval p, A α 0 μ ≤ T) {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') {Γ Γ' : Type}
    {Z : saturation_set → Γ} {X' : saturation_set → Γ'} (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z (coordinate_projection_probabilistic_independence_bounds I)) (hZ' : measurable_wrt (coordinate_projection_probabilistic_independence_bounds I) Z) (hX : measurable_wrt X' (coordinate_projection_probabilistic_independence_bounds I'))
    (hX' : measurable_wrt (coordinate_projection_probabilistic_independence_bounds I') X') {Θ tiling_type : Type} [Fintype Θ] [Fintype tiling_type] {F F' : saturation_set → σ → ZMod (p ^ n)}
    {Q : saturation_set → Θ} {Q' : saturation_set → tiling_type} (hU : proper_analytic_action_data (pair_height_add (pair_height_add F Q) (pair_height_add F' Q'))) {η₁ η₂ : ℝ}
    (h₁ : dist (gamma_condition W Z) (gamma_condition W (pair_height_add F Q)) ≤ η₁) (h₁' : dist (gamma_condition W X') (gamma_condition W (pair_height_add F' Q')) ≤ η₁)
    (h₂ : dist (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n (fun α i μ => min (A α i μ) θ) F)
      (preserves_truncation Z (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n (fun α i μ => min (A α i μ) θ) F)) ≤ η₂)
    (h₂' : dist (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n (fun α i μ => A α i μ - θ) F')
      (preserves_truncation X' (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n (fun α i μ => A α i μ - θ) F')) ≤ η₂) :
    dist ((((Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n A (fun o => F o + F' o) ⊞₂ θ • gamma_condition W X') ⊞₂ T • gamma_condition W Z) ⊞₂ T • indexed_module_construction W I) ⊞₂
        θ • indexed_module_construction W I')
      (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n (fun α i μ => min (A α i μ) θ) F ⊞₂ Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n (fun α i μ => A α i μ - θ) F') ≤
      (2 * θ + 2 * T) * η₁ + 4 * η₂ := by
  have h_bundle_exists := cone_splitting_identity automorphic_data_structure_automorphic_equivariance_bounds hA hT hU (θ := θ)
  set m := Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n A (fun o => F o + F' o) with hm
  set c := Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n (fun α i μ => A α i μ - θ) F' with hl
  have z_eq_eval_sum : gamma_condition W Z = gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) := W_eq_of_mutual_equiv one_point_weighted_sum_probabilistic_independence_bounds hZ'
  have h_last_mul_zero : gamma_condition W X' = gamma_condition W (coordinate_projection_probabilistic_independence_bounds I') := W_eq_of_mutual_equiv hX hX'
  have hpc : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (preserves_truncation Z c) :=
    stabilizer_of_coloring.indep_implies_determined (weighted_triple_approximation.holds_for_shifted Z c) (kernel_distance_bounds.independent_preserves_dependence one_point_weighted_sum_probabilistic_independence_bounds (independent_family_measure.depends_on_projection I))
  have intertwining_structured_decomposition_partition_3 : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' (preserves_truncation X' l) :=
    stabilizer_of_coloring.indep_implies_determined (weighted_triple_approximation.holds_for_shifted X' l) (kernel_distance_bounds.independent_preserves_dependence hX (independent_family_measure.depends_on_projection I'))
  have left_cancellation_x := box_decomposition_cancellation hd hpc intertwining_structured_decomposition_partition_3 θ T
  rw [← z_eq_eval_sum, ← h_last_mul_zero] at left_cancellation_x
  have hθ : (0 : ℝ) ≤ θ := θ.2
  have valuation_subring_integral : (0 : ℝ) ≤ T := T.2
  have d1 : dist ((((m ⊞₂ θ • gamma_condition W X') ⊞₂ T • gamma_condition W Z) ⊞₂ T • indexed_module_construction W I) ⊞₂ θ • indexed_module_construction W I')
      ((((m ⊞₂ θ • gamma_condition W (pair_height_add F' Q')) ⊞₂ T • gamma_condition W (pair_height_add F Q)) ⊞₂ T • indexed_module_construction W I) ⊞₂ θ • indexed_module_construction W I') ≤
      θ * η₁ + T * η₁ := by
    refine (box_op_nonexpansive_second_arg _ _ _).trans ((box_op_nonexpansive_second_arg _ _ _).trans ((shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_))
    refine add_le_add ((shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_) ?_
    · rw [dist_self, zero_add, normed_smul_metric_space.dist_smul_nnreal]
      exact mul_le_mul_of_nonneg_left h₁' hθ
    · rw [normed_smul_metric_space.dist_smul_nnreal]
      exact mul_le_mul_of_nonneg_left h₁ valuation_subring_integral
  have d2 : dist ((((c ⊞₂ T • gamma_condition W (pair_height_add F Q)) ⊞₂ (l ⊞₂ θ • gamma_condition W (pair_height_add F' Q'))) ⊞₂ T • indexed_module_construction W I) ⊞₂ θ • indexed_module_construction W I')
      ((((c ⊞₂ T • gamma_condition W Z) ⊞₂ (l ⊞₂ θ • gamma_condition W X')) ⊞₂ T • indexed_module_construction W I) ⊞₂ θ • indexed_module_construction W I') ≤
      T * η₁ + θ * η₁ := by
    refine (box_op_nonexpansive_second_arg _ _ _).trans ((box_op_nonexpansive_second_arg _ _ _).trans ((shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_))
    refine add_le_add ((shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_) ((shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_)
    · rw [dist_self, zero_add, normed_smul_metric_space.dist_smul_nnreal, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁ valuation_subring_integral
    · rw [dist_self, zero_add, normed_smul_metric_space.dist_smul_nnreal, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁' hθ
  have d3 : dist ((((c ⊞₂ T • gamma_condition W Z) ⊞₂ (l ⊞₂ θ • gamma_condition W X')) ⊞₂ T • indexed_module_construction W I) ⊞₂ θ • indexed_module_construction W I')
      ((((preserves_truncation Z c ⊞₂ T • gamma_condition W Z) ⊞₂ (preserves_truncation X' l ⊞₂ θ • gamma_condition W X')) ⊞₂ T • indexed_module_construction W I) ⊞₂ θ • indexed_module_construction W I') ≤
      η₂ + η₂ := by
    refine (box_op_nonexpansive_second_arg _ _ _).trans ((box_op_nonexpansive_second_arg _ _ _).trans ((shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_))
    exact add_le_add ((box_op_nonexpansive_second_arg _ _ _).trans h₂) ((box_op_nonexpansive_second_arg _ _ _).trans h₂')
  have D4_vec_mul_injective : dist (preserves_truncation Z c ⊞₂ preserves_truncation X' l) (c ⊞₂ l) ≤ η₂ + η₂ := by
    refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [dist_comm]; exact h₂
    · rw [dist_comm]; exact h₂'
  rw [h_bundle_exists] at d1
  rw [left_cancellation_x] at d3
  have key := (dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add d1 d2) ((dist_triangle _ _ _).trans (add_le_add d3 D4_vec_mul_injective)))
  refine key.trans (le_of_eq ?_)
  push_cast
  ring

end additive_combinatorics_sieve
