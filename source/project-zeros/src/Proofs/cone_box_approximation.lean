module
public import Proofs.p_adic_cone_construction
import Proofs.cone_pairwise_bounds
import Proofs.cone_decomposition_validity
import Proofs.probabilistic_independence_bounds_4
import Proofs.vojta_zmod_two_decomposition
import Proofs.kernel_equivariance_local
import Proofs.coordinate_projection_lattice
import Proofs.independent_family_props
import Proofs.uniform_random_var_equiv
import Proofs.group_action_independence
import Proofs.conditional_expectation
import Proofs.lattice_eval_orthogonal
import Proofs.normed_cone_structure
import Proofs.renaming_agreement_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (good_points_density : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem min_preserves {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (θ : ℝ≥0) : decreasing_truncated_sequence_prop n fun i μ => min (a i μ) θ := by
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
  simpa using op_lipschitz x y x' y

theorem disjoint_support_membership {J J' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint J J') {z : W.M.F} (hz : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J' z) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J)) (indexed_module_construction W J) z := by
  have htop : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J)) := stabilizer_of_coloring.indep_implies_determined (W_Z_satisfies_predicate (independent_family_measure.reindex_is_local J)) (independent_family_measure.depends_on_projection J)
  have hneg : is_nonpositive_on_special_set (indexed_module_construction W J) := implies_probabilistic_independence_bounds_5 (top_level_finset_satisfies_property J)
  refine ((pairing_holds J).step_partition_characterization z).2 ?_
  rw [inner_symm_normed_cone_structure z, inner_symm_normed_cone_structure z, inner_disjoint_support_zero hd (loc_implies_of_construction (independent_family_measure.reindex_is_local J)) htop hz, inner_disjoint_support_zero hd hneg (coordinate_projection_support.indexed_family_in_target_set J) hz]
  simp

theorem box_decomposition_cancellation {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') {x y : W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x)
    (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' y) (θ T : ℝ≥0) :
    (((x ⊞₂ T • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) ⊞₂ (y ⊞₂ θ • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I'))) ⊞₂ T • indexed_module_construction W I) ⊞₂ θ • indexed_module_construction W I' = x ⊞₂ y := by
  have h_in_ideal_prod : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I')) := stabilizer_of_coloring.indep_implies_determined (W_Z_satisfies_predicate (independent_family_measure.reindex_is_local I')) (independent_family_measure.depends_on_projection I')
  have hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' (y ⊞₂ θ • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I')) :=
    (indexed_fixed_set_nonempty_closed I').1.box _ hy _ ((indexed_fixed_set_nonempty_closed I').1.smul θ _ h_in_ideal_prod)
  have ho := (pairing_holds (W := W) I).smul T
  have ho' := (pairing_holds (W := W) I').smul θ
  have scalar_coefficient_map : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (T • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) (T • indexed_module_construction W I) x := (pairing_holds I).mirror_smul_pair (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.transitive_via hx) T
  have metric_det_is_unit : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (T • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) (T • indexed_module_construction W I) (y ⊞₂ θ • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I')) :=
    (pairing_holds I).mirror_smul_pair (disjoint_support_membership hd hu) T
  have orthogonal_all_levels_3 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (θ • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I')) (θ • indexed_module_construction W I') x :=
    (pairing_holds I').mirror_smul_pair (disjoint_support_membership hd.symm hx) θ
  have ky' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (θ • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I')) (θ • indexed_module_construction W I') y := (pairing_holds I').mirror_smul_pair (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.transitive_via hy) θ
  have h1 : (x ⊞₂ T • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) ⊞₂ (y ⊞₂ θ • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I')) =
      (x ⊞₂ (y ⊞₂ θ • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I'))) ⊞₂ T • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) := by
    rw [op_commutativity (x ⊞₂ _) _, ← ho.indep_add_assoc metric_det_is_unit scalar_coefficient_map, op_commutativity _ x]
  rw [h1, ho.between_add_n_identity (ho.between_add_closed scalar_coefficient_map metric_det_is_unit), ← ho'.indep_add_assoc orthogonal_all_levels_3 ky', ho'.between_add_n_identity (ho'.between_add_closed orthogonal_all_levels_3 ky')]


theorem cone_splitting_identity {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, A α 0 μ ≤ T) {Θ tiling_type : Type} [Fintype Θ] [Fintype tiling_type]
    {F F' : product_finite_type → σ → ZMod (p ^ n)} {Q : product_finite_type → Θ} {Q' : product_finite_type → tiling_type} (hU : uniform_random_variable (shifted_pair (shifted_pair F Q) (shifted_pair F' Q'))) :
    (Cone.cone_module_from_family good_points_density n A (fun o => F o + F' o) ⊞₂ θ • kernel_quotient_path_construction W (shifted_pair F' Q')) ⊞₂ T • kernel_quotient_path_construction W (shifted_pair F Q) =
      (Cone.cone_module_from_family good_points_density n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • kernel_quotient_path_construction W (shifted_pair F Q)) ⊞₂
        (Cone.cone_module_from_family good_points_density n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • kernel_quotient_path_construction W (shifted_pair F' Q')) := by
  have affine_theta_formula : uniform_random_variable (shifted_pair F Q) := hU.fst_2
  have h_proper_action_12 : uniform_random_variable (shifted_pair F' Q') := hU.snd
  have hF : uniform_random_variable F := affine_theta_formula.fst_2
  have hF' : uniform_random_variable F' := h_proper_action_12.fst_2
  have hQ : uniform_random_variable Q := affine_theta_formula.snd
  have hQ' : uniform_random_variable Q' := h_proper_action_12.snd
  have hP : uniform_random_variable (shifted_pair (shifted_pair F F') (shifted_pair Q Q')) := by
    have := independent_family_measure.indep_equiv_map hU (Equiv.prodProdProdComm _ _ _ _)
    exact this
  have h_witness_44 : uniform_random_variable (shifted_pair F F') := hP.fst_2
  have h_is_integral : Indep Q (shifted_pair (shifted_pair F F') Q') := by
    have := independent_family_measure.indep_equiv_map hU
      { toFun := fun x => (x.1.2, ((x.1.1, x.2.1), x.2.2))
        invFun := fun y => ((y.2.1.1, y.1), (y.2.1.2, y.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact uniform_random_variable.indep_2 this
  have h_ceil_lt_4 : Indep Q' (shifted_pair F F') := by
    have := independent_family_measure.indep_equiv_map hU
      { toFun := fun x => (x.2.2, ((x.1.1, x.2.1), x.1.2))
        invFun := fun y => ((y.2.1.1, y.2.2), (y.2.1.2, y.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h3 : Indep Q' (shifted_pair (shifted_pair F F') Q) := uniform_random_variable.indep_2 this
    exact h3.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have measurable_shifted : measurable_wrt F (shifted_pair F F') := fun _ _ h => congrArg Prod.fst h
  have h_measurable_shifted_7 : measurable_wrt F' (shifted_pair F F') := fun _ _ h => congrArg Prod.snd h
  have h_measurable_fst : measurable_wrt (shifted_pair F F') (shifted_pair (shifted_pair F F') Q') := fun _ _ h => congrArg Prod.fst h
  have h_measurable_18 : measurable_wrt Q' (shifted_pair (shifted_pair F F') Q') := fun _ _ h => congrArg Prod.snd h
  have hsum : measurable_wrt (fun o => F o + F' o) (shifted_pair F F') := fun ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h
    simp only [h.1, h.2]
  rw [(indep_pair_map_add_and_orthogonal (uniform_random_variable.indep_2 affine_theta_formula)).1, (indep_pair_map_add_and_orthogonal (uniform_random_variable.indep_2 h_proper_action_12)).1, smul_dist_add, smul_dist_add]
  have h_decreasing_seq_5 : ∀ α, decreasing_truncated_sequence_prop n (fun i μ => min (A α i μ) θ) := fun α => min_preserves (hA α) θ
  have a_in_ball : ∀ α, decreasing_truncated_sequence_prop n (fun i μ => A α i μ - θ) := fun α => subtraction_preserves_admissibility (hA α) θ
  have h_bundle_exists := Cone.cone_decomposition_family good_points_density hA hT h_witness_44 (θ := θ)
  set m := Cone.cone_module_from_family good_points_density n A (fun o => F o + F' o) with hm
  set c := Cone.cone_module_from_family good_points_density n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.cone_module_from_family good_points_density n (fun α i μ => A α i μ - θ) F' with hl
  have teichmuller_rep_eval : stabilizer_of_coloring (shifted_pair F F') m := (Cone.transform_output_property good_points_density hA (weighted_triple_approximation.pairwise_indep_sum h_witness_44)).mono hsum
  have lattice_relation_polynomial_family : stabilizer_of_coloring (shifted_pair F F') c := (Cone.transform_output_property good_points_density h_decreasing_seq_5 hF).mono measurable_shifted
  have fl : stabilizer_of_coloring (shifted_pair F F') l := (Cone.transform_output_property good_points_density a_in_ball hF').mono h_measurable_shifted_7
  have h_stabilizer_fixed_point_3 : stabilizer_of_coloring (shifted_pair F F') (T • kernel_quotient_path_construction W F) := (sieve_projection_bounds.scalar_mul_preserves_vanishing (W_Z_satisfies_predicate hF.1) T).mono measurable_shifted
  have h_stabilizer_closed_2 : stabilizer_of_coloring (shifted_pair F F') (θ • kernel_quotient_path_construction W F') := (sieve_projection_bounds.scalar_mul_preserves_vanishing (W_Z_satisfies_predicate hF'.1) θ).mono h_measurable_shifted_7
  have le_add_dup : is_nonpositive_on_special_set (T • kernel_quotient_path_construction W Q) := (loc_implies_of_construction hQ.1).smul T
  have nb : is_nonpositive_on_special_set (θ • kernel_quotient_path_construction W Q') := (loc_implies_of_construction hQ'.1).smul θ
  have fa : stabilizer_of_coloring Q (T • kernel_quotient_path_construction W Q) := sieve_projection_bounds.scalar_mul_preserves_vanishing (W_Z_satisfies_predicate hQ.1) T
  have fb : stabilizer_of_coloring Q' (θ • kernel_quotient_path_construction W Q') := sieve_projection_bounds.scalar_mul_preserves_vanishing (W_Z_satisfies_predicate hQ'.1) θ
  have up : ∀ {x : W.M.F}, stabilizer_of_coloring (shifted_pair F F') x → stabilizer_of_coloring (shifted_pair (shifted_pair F F') Q') x := fun h => h.mono h_measurable_fst
  have stabilizer_mono_2 : stabilizer_of_coloring (shifted_pair (shifted_pair F F') Q') (θ • kernel_quotient_path_construction W Q') := fb.mono h_measurable_18
  have L1 : m ⊞₂ (θ • kernel_quotient_path_construction W F' ⊞₂ θ • kernel_quotient_path_construction W Q') = θ • kernel_quotient_path_construction W Q' ⊞₂ (m ⊞₂ θ • kernel_quotient_path_construction W F') := by
    rw [op_commutativity (θ • kernel_quotient_path_construction W F') (θ • kernel_quotient_path_construction W Q')]
    exact (sieve_projection_bounds.indep_mixture_commutativity h_ceil_lt_4 nb fb teichmuller_rep_eval h_stabilizer_closed_2).symm
  have L2 : (θ • kernel_quotient_path_construction W Q' ⊞₂ (m ⊞₂ θ • kernel_quotient_path_construction W F')) ⊞₂ (T • kernel_quotient_path_construction W F ⊞₂ T • kernel_quotient_path_construction W Q) =
      T • kernel_quotient_path_construction W Q ⊞₂ ((θ • kernel_quotient_path_construction W Q' ⊞₂ (m ⊞₂ θ • kernel_quotient_path_construction W F')) ⊞₂ T • kernel_quotient_path_construction W F) := by
    rw [op_commutativity (T • kernel_quotient_path_construction W F) (T • kernel_quotient_path_construction W Q)]
    exact (sieve_projection_bounds.indep_mixture_commutativity h_is_integral le_add_dup fa
      (sieve_projection_bounds.indep_add_mem stabilizer_mono_2 (up (sieve_projection_bounds.indep_add_mem teichmuller_rep_eval h_stabilizer_closed_2))) (up h_stabilizer_fixed_point_3)).symm
  have pade_approximation_main : (θ • kernel_quotient_path_construction W Q' ⊞₂ (m ⊞₂ θ • kernel_quotient_path_construction W F')) ⊞₂ T • kernel_quotient_path_construction W F =
      θ • kernel_quotient_path_construction W Q' ⊞₂ ((m ⊞₂ θ • kernel_quotient_path_construction W F') ⊞₂ T • kernel_quotient_path_construction W F) :=
    ((dist_add_indep_eq h_ceil_lt_4 nb fb (sieve_projection_bounds.indep_add_mem teichmuller_rep_eval h_stabilizer_closed_2) h_stabilizer_fixed_point_3).2).symm
  have geometric_fiber_pullbacks : c ⊞₂ (T • kernel_quotient_path_construction W F ⊞₂ T • kernel_quotient_path_construction W Q) = T • kernel_quotient_path_construction W Q ⊞₂ (c ⊞₂ T • kernel_quotient_path_construction W F) := by
    rw [op_commutativity (T • kernel_quotient_path_construction W F) (T • kernel_quotient_path_construction W Q)]
    exact (sieve_projection_bounds.indep_mixture_commutativity h_is_integral le_add_dup fa (up lattice_relation_polynomial_family) (up h_stabilizer_fixed_point_3)).symm
  have galois_root_adjoin : l ⊞₂ (θ • kernel_quotient_path_construction W F' ⊞₂ θ • kernel_quotient_path_construction W Q') = θ • kernel_quotient_path_construction W Q' ⊞₂ (l ⊞₂ θ • kernel_quotient_path_construction W F') := by
    rw [op_commutativity (θ • kernel_quotient_path_construction W F') (θ • kernel_quotient_path_construction W Q')]
    exact (sieve_projection_bounds.indep_mixture_commutativity h_ceil_lt_4 nb fb fl h_stabilizer_closed_2).symm
  have integral_element_valuation_characterization : (T • kernel_quotient_path_construction W Q ⊞₂ (c ⊞₂ T • kernel_quotient_path_construction W F)) ⊞₂ (θ • kernel_quotient_path_construction W Q' ⊞₂ (l ⊞₂ θ • kernel_quotient_path_construction W F')) =
      T • kernel_quotient_path_construction W Q ⊞₂ ((c ⊞₂ T • kernel_quotient_path_construction W F) ⊞₂ (θ • kernel_quotient_path_construction W Q' ⊞₂ (l ⊞₂ θ • kernel_quotient_path_construction W F'))) :=
    ((dist_add_indep_eq h_is_integral le_add_dup fa (up (sieve_projection_bounds.indep_add_mem lattice_relation_polynomial_family h_stabilizer_fixed_point_3))
      (sieve_projection_bounds.indep_add_mem stabilizer_mono_2 (up (sieve_projection_bounds.indep_add_mem fl h_stabilizer_closed_2)))).2).symm
  have homogeneous_system_transfer : (c ⊞₂ T • kernel_quotient_path_construction W F) ⊞₂ (θ • kernel_quotient_path_construction W Q' ⊞₂ (l ⊞₂ θ • kernel_quotient_path_construction W F')) =
      θ • kernel_quotient_path_construction W Q' ⊞₂ ((c ⊞₂ T • kernel_quotient_path_construction W F) ⊞₂ (l ⊞₂ θ • kernel_quotient_path_construction W F')) :=
    (sieve_projection_bounds.indep_mixture_commutativity h_ceil_lt_4 nb fb (sieve_projection_bounds.indep_add_mem lattice_relation_polynomial_family h_stabilizer_fixed_point_3) (sieve_projection_bounds.indep_add_mem fl h_stabilizer_closed_2)).symm
  rw [L1, L2, pade_approximation_main, geometric_fiber_pullbacks, galois_root_adjoin, integral_element_valuation_characterization, homogeneous_system_transfer, h_bundle_exists]


theorem cone_approximation_error_bound_additive_combinatorics_sieve {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, A α 0 μ ≤ T) {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') {Γ Γ' : Type}
    {Z : product_finite_type → Γ} {X' : product_finite_type → Γ'} (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z (coordinate_projection_probabilistic_independence_bounds I)) (hZ' : measurable_wrt (coordinate_projection_probabilistic_independence_bounds I) Z) (hX : measurable_wrt X' (coordinate_projection_probabilistic_independence_bounds I'))
    (hX' : measurable_wrt (coordinate_projection_probabilistic_independence_bounds I') X') {Θ tiling_type : Type} [Fintype Θ] [Fintype tiling_type] {F F' : product_finite_type → σ → ZMod (p ^ n)}
    {Q : product_finite_type → Θ} {Q' : product_finite_type → tiling_type} (hU : uniform_random_variable (shifted_pair (shifted_pair F Q) (shifted_pair F' Q'))) {η₁ η₂ : ℝ}
    (h₁ : dist (kernel_quotient_path_construction W Z) (kernel_quotient_path_construction W (shifted_pair F Q)) ≤ η₁) (h₁' : dist (kernel_quotient_path_construction W X') (kernel_quotient_path_construction W (shifted_pair F' Q')) ≤ η₁)
    (h₂ : dist (Cone.cone_module_from_family good_points_density n (fun α i μ => min (A α i μ) θ) F)
      (preserves_truncation Z (Cone.cone_module_from_family good_points_density n (fun α i μ => min (A α i μ) θ) F)) ≤ η₂)
    (h₂' : dist (Cone.cone_module_from_family good_points_density n (fun α i μ => A α i μ - θ) F')
      (preserves_truncation X' (Cone.cone_module_from_family good_points_density n (fun α i μ => A α i μ - θ) F')) ≤ η₂) :
    dist ((((Cone.cone_module_from_family good_points_density n A (fun o => F o + F' o) ⊞₂ θ • kernel_quotient_path_construction W X') ⊞₂ T • kernel_quotient_path_construction W Z) ⊞₂ T • indexed_module_construction W I) ⊞₂
        θ • indexed_module_construction W I')
      (Cone.cone_module_from_family good_points_density n (fun α i μ => min (A α i μ) θ) F ⊞₂ Cone.cone_module_from_family good_points_density n (fun α i μ => A α i μ - θ) F') ≤
      (2 * θ + 2 * T) * η₁ + 4 * η₂ := by
  have h_bundle_exists := cone_splitting_identity good_points_density hA hT hU (θ := θ)
  set m := Cone.cone_module_from_family good_points_density n A (fun o => F o + F' o) with hm
  set c := Cone.cone_module_from_family good_points_density n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.cone_module_from_family good_points_density n (fun α i μ => A α i μ - θ) F' with hl
  have z_eq_eval_sum : kernel_quotient_path_construction W Z = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) := W_eq_of_mutual_equiv one_point_weighted_sum_probabilistic_independence_bounds hZ'
  have h_last_mul_zero : kernel_quotient_path_construction W X' = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I') := W_eq_of_mutual_equiv hX hX'
  have hpc : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (preserves_truncation Z c) :=
    stabilizer_of_coloring.indep_implies_determined (weighted_triple_approximation.holds_for_shifted Z c) (kernel_distance_bounds.independent_preserves_dependence one_point_weighted_sum_probabilistic_independence_bounds (independent_family_measure.depends_on_projection I))
  have intertwining_structured_decomposition_partition_3 : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' (preserves_truncation X' l) :=
    stabilizer_of_coloring.indep_implies_determined (weighted_triple_approximation.holds_for_shifted X' l) (kernel_distance_bounds.independent_preserves_dependence hX (independent_family_measure.depends_on_projection I'))
  have left_cancellation_x := box_decomposition_cancellation hd hpc intertwining_structured_decomposition_partition_3 θ T
  rw [← z_eq_eval_sum, ← h_last_mul_zero] at left_cancellation_x
  have hθ : (0 : ℝ) ≤ θ := θ.2
  have valuation_subring_integral : (0 : ℝ) ≤ T := T.2
  have d1 : dist ((((m ⊞₂ θ • kernel_quotient_path_construction W X') ⊞₂ T • kernel_quotient_path_construction W Z) ⊞₂ T • indexed_module_construction W I) ⊞₂ θ • indexed_module_construction W I')
      ((((m ⊞₂ θ • kernel_quotient_path_construction W (shifted_pair F' Q')) ⊞₂ T • kernel_quotient_path_construction W (shifted_pair F Q)) ⊞₂ T • indexed_module_construction W I) ⊞₂ θ • indexed_module_construction W I') ≤
      θ * η₁ + T * η₁ := by
    refine (box_op_nonexpansive_second_arg _ _ _).trans ((box_op_nonexpansive_second_arg _ _ _).trans ((op_lipschitz _ _ _ _).trans ?_))
    refine add_le_add ((op_lipschitz _ _ _ _).trans ?_) ?_
    · rw [dist_self, zero_add, normed_smul_metric_space.dist_smul_nnreal]
      exact mul_le_mul_of_nonneg_left h₁' hθ
    · rw [normed_smul_metric_space.dist_smul_nnreal]
      exact mul_le_mul_of_nonneg_left h₁ valuation_subring_integral
  have d2 : dist ((((c ⊞₂ T • kernel_quotient_path_construction W (shifted_pair F Q)) ⊞₂ (l ⊞₂ θ • kernel_quotient_path_construction W (shifted_pair F' Q'))) ⊞₂ T • indexed_module_construction W I) ⊞₂ θ • indexed_module_construction W I')
      ((((c ⊞₂ T • kernel_quotient_path_construction W Z) ⊞₂ (l ⊞₂ θ • kernel_quotient_path_construction W X')) ⊞₂ T • indexed_module_construction W I) ⊞₂ θ • indexed_module_construction W I') ≤
      T * η₁ + θ * η₁ := by
    refine (box_op_nonexpansive_second_arg _ _ _).trans ((box_op_nonexpansive_second_arg _ _ _).trans ((op_lipschitz _ _ _ _).trans ?_))
    refine add_le_add ((op_lipschitz _ _ _ _).trans ?_) ((op_lipschitz _ _ _ _).trans ?_)
    · rw [dist_self, zero_add, normed_smul_metric_space.dist_smul_nnreal, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁ valuation_subring_integral
    · rw [dist_self, zero_add, normed_smul_metric_space.dist_smul_nnreal, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁' hθ
  have d3 : dist ((((c ⊞₂ T • kernel_quotient_path_construction W Z) ⊞₂ (l ⊞₂ θ • kernel_quotient_path_construction W X')) ⊞₂ T • indexed_module_construction W I) ⊞₂ θ • indexed_module_construction W I')
      ((((preserves_truncation Z c ⊞₂ T • kernel_quotient_path_construction W Z) ⊞₂ (preserves_truncation X' l ⊞₂ θ • kernel_quotient_path_construction W X')) ⊞₂ T • indexed_module_construction W I) ⊞₂ θ • indexed_module_construction W I') ≤
      η₂ + η₂ := by
    refine (box_op_nonexpansive_second_arg _ _ _).trans ((box_op_nonexpansive_second_arg _ _ _).trans ((op_lipschitz _ _ _ _).trans ?_))
    exact add_le_add ((box_op_nonexpansive_second_arg _ _ _).trans h₂) ((box_op_nonexpansive_second_arg _ _ _).trans h₂')
  have linear_combination_bounded_by_exponential : dist (preserves_truncation Z c ⊞₂ preserves_truncation X' l) (c ⊞₂ l) ≤ η₂ + η₂ := by
    refine (op_lipschitz _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [dist_comm]; exact h₂
    · rw [dist_comm]; exact h₂'
  rw [h_bundle_exists] at d1
  rw [left_cancellation_x] at d3
  have key := (dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add d1 d2) ((dist_triangle _ _ _).trans (add_le_add d3 linear_combination_bounded_by_exponential)))
  refine key.trans (le_of_eq ?_)
  push_cast
  ring

end additive_combinatorics_sieve
