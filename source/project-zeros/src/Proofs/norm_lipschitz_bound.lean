module
public import Proofs.field_element_sum
public import Proofs.field_isometry_condition
public import Proofs.galois_ideal_height_bound
public import Proofs.convex_cone_partial_sums
public import Proofs.independent_uniform_measure
public import Proofs.entropy_step_convolution
public import Proofs.entropy_energy_bilinear
public import Proofs.group_action_invariance_2
public import Proofs.controlled_error_approximation
public import Proofs.lipschitz_bilinear_nonnegativity
public import Proofs.energy_decomposition
public import Proofs.entropy_energy_bounds
public import Proofs.field_ext_coprime_decomposition
public import Proofs.approximate_point_nearby
public import Proofs.rat_integral_functional
public import Proofs.convex_projection_geometry_2
public import Proofs.normed_cone_structure
public import Proofs.step_function_integration
public import Proofs.entropy_step_convolution_2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

namespace norm_lipschitz_auxiliary
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem function_is_monotone {𝔏 : Type} [valued_complete_lattice 𝔏] {y : step_function_structure_entropy_decomposition_determinant 𝔏} {δ R S : ℝ} (hy : step_function_is_staircase y δ R) (hRS : R ≤ S) :
    step_function_is_staircase y δ S := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem h_nonneg_sieve_error_offset_bounds (p : place_type_measure_minkowski_constructions L) : 0 ≤ h.normalized_log_norm_field_ext_galois_submodule p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem norm_of_projection_le_dist {u v : h.W.M.F} (boolean_component_weight : is_nonpositive_on_special_set v) : norm_from_origin (proj_onto_set u) ≤ dist u v := by
  have hl := (katet_metric_space.proj_is_lipschitz_one ((special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).1.closed_convex_cone_implies_closed_convex_nonempty (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).2)).dist_le_mul u v
  have h0 : proj_onto_set v = 0 := (zero_iff_projection_zero v).mp boolean_component_weight
  unfold norm_from_origin
  rw [← h0]
  simpa [proj_onto_set] using hl

theorem norm_subadditive_norm_group_action_properties (x y : h.W.M.F) : norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  have := op_lipschitz x y (0 : h.W.M.F) 0
  simpa only [norm_from_origin, op_zero_right] using this

open Classical in
theorem harmonic_sum_bound (ν : h.geometric_data) (s : Finset (place_type_measure_minkowski_constructions L)) (u u' : h.W.M.F) {D : ℝ} (hD : dist u u' ≤ D) :
    ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b u (ν.n p) ≤
      ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b u' (ν.n p) + D * ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) filtration_data_field_galois_approximation.o := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 := le_abs_self ((h.pair_equiv_fin_mul p).b u (ν.n p) - (h.pair_equiv_fin_mul p).b u' (ν.n p))
  have h2 := bilipschitz_bilinear_form h p u u' (ν.lub_value p)
  have h3 : dist u u' * dist (ν.n p) filtration_data_field_galois_approximation.o ≤ D * dist (ν.n p) filtration_data_field_galois_approximation.o :=
    mul_le_mul_of_nonneg_right hD dist_nonneg
  have h4 : (h.pair_equiv_fin_mul p).b u (ν.n p) ≤ (h.pair_equiv_fin_mul p).b u' (ν.n p) + D * dist (ν.n p) filtration_data_field_galois_approximation.o := by linarith
  calc h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b u (ν.n p)
      ≤ h.normalized_log_norm_field_ext_galois_submodule p * ((h.pair_equiv_fin_mul p).b u' (ν.n p) + D * dist (ν.n p) filtration_data_field_galois_approximation.o) :=
        mul_le_mul_of_nonneg_left h4 (h_nonneg_sieve_error_offset_bounds h p)
    _ = h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b u' (ν.n p) + D * (h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) filtration_data_field_galois_approximation.o) := by ring

end norm_lipschitz_auxiliary

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

set_option maxHeartbeats 800000 in
open Classical in
theorem main_lower_bound_theorem_entropy_energy_bounds {supported_by_K_only : ℝ} {m0 : ℕ} (hL : entropy_admissibility h supported_by_K_only m0) {Γ Δ : Type} {W₀ : product_finite_type → Γ} {Z : product_finite_type → Δ}
    (hW : Loc W₀) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (sep_implies_finite : Indep W₀ Z) {I₀ J₀ : Finset pair_index_type_entropy_decomposition_determinant}
    (h_weight_bounded_3 : DependsOn W₀ (I₀ : Set pair_index_type_entropy_decomposition_determinant)) (divisibility_prop : DependsOn Z (J₀ : Set pair_index_type_entropy_decomposition_determinant)) (hIJ : Disjoint I₀ J₀) (ν : h.geometric_data) {P₁ P₂ : Finset (place_type_measure_minkowski_constructions L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) (t : place_type_measure_minkowski_constructions L → h.W.M.F)
    (hn : ∀ p ∈ ν.supp, ν.n p = (h.pair_equiv_fin_mul p).base_point (t p))
    (ht : ∀ p ∈ ν.supp, is_nonpositive_on_special_set (t p) ∧ field_surj_onto h (t p) ∧ stabilizer_of_coloring W₀ (t p))
    {F' : h.W.M.F} {a ρ : ℝ≥0} (hP₂ : ∀ p ∈ P₂, t p = a • F') (h_f_prime_ne_zero : F'.step_mean = 0) (h_nonpos_special_6 : is_nonpositive_on_special_set F')
    (h_stabilizer_fixed_point_6 : stabilizer_of_coloring W₀ F') {Λ : ℝ} (hΛ : norm_from_origin F' ≤ Λ)
    {y ŷ S : h.W.M.F} {R B B₁ E U κ : ℝ} (hy : h.IsRat y R B) (hyf : exists_renaming_stabilizer_probabilistic_independence_bounds_3 y) (h_dist_bound_29 : dist y ŷ ≤ E)
    (h_nonpositive_on_set : is_nonpositive_on_special_set ŷ) (step_mean_zero_9 : ŷ.step_mean = 0) (stabilizer_fixed_pt_22 : stabilizer_of_coloring W₀ ŷ) (hU : h.corrected_integral_def ν y ≤ U)
    (h_witness_52 : is_nonpositive_on_special_set S) (hS0 : S.step_mean = 0) (map_c4_c6 : stabilizer_of_coloring Z S)
    (h_pair_9 : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 S₁ ∧ dist S₁ S ≤ κ)
    (hFa : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 f ∧ dist f (ρ • F') ≤ κ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E) (hκ : 0 < κ) (h_kappa_ge_one : κ ≤ 1) (hρ : 0 < ρ) :
    0 ≤ U + B₁ + ∑ p ∈ P₁, h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b (ŷ ⊞₂ S) (ν.n p) +
      ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (a * (inner_product_form (ŷ ⊞₂ S) F' + norm_from_origin (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) +
      100 * supported_by_K_only ^ 3 * R * Real.log (100 * supported_by_K_only * R * (B + B₁ + 3) / κ) ^ 2 +
      10 * supported_by_K_only * (E + κ) * h.weighted_log_distance ν := by
  obtain ⟨S₁, hS₁, h_alg_set, h_s1_le_s⟩ := h_pair_9
  obtain ⟨f, hf, hff, in_tsch_eval⟩ := hFa
  have hc : 100 ≤ supported_by_K_only := hL.hundred
  have hc0 : 0 ≤ supported_by_K_only := by linarith
  obtain ⟨δ, h_det_eq_6⟩ : ∃ δ : ℝ, δ = κ / (10 * (B + B₁ + 3)) := ⟨_, rfl⟩
  have hX : 0 < 10 * (B + B₁ + 3) := by linarith
  have hδ : 0 < δ := h_det_eq_6 ▸ div_pos hκ hX
  have h_delta_multiplicative : δ * (10 * (B + B₁ + 3)) = κ := by rw [h_det_eq_6]; field_simp
  have height_discriminant : 30 * δ ≤ κ := by nlinarith
  have hδ1 : δ ≤ 1 := by linarith
  have h_coefficient_2 : δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have six_div_delta_mem : 6 * δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hcR : R ≤ supported_by_K_only * R := by nlinarith
  obtain ⟨g, g', I, J, hIJ', h_monomial_in, h_u_mem_2, h_eq_integral_divisor, hIf, h_smooth_perturbation⟩ := disjoint_dependent_group_action h h_weight_bounded_3 divisibility_prop hIJ hyf hff h_alg_set
  have hy' := is_rat_invariant_under_group h hy g
  have hf' := is_rat_invariant_under_group h hf g
  have h_linear_bound_5 := is_rat_invariant_under_group h hS₁ g'
  obtain ⟨y₁, shifted_vector_descent_approximation_framework, h_eval_norm_lower, successor_x, my, approx_error_bound, one_point_to_pair_snd, vanishing_on_invertible_R_matrices, -, h_vanishing_result⟩ := approximation_with_controlled_error h hL (I₀ := J) hy' h_eq_integral_divisor hδ hδ1 hR
  obtain ⟨f₁, congruence_vanishing_with_moment_data, h_fin_family, d_dx2, coeff_lift_surjective, approximation_result, pf, relation_monotone_zero_level, htf, -⟩ := approximation_with_controlled_error h hL (I₀ := J) hf' hIf hδ hδ1 hR
  obtain ⟨S₀, s_zero_exists, h_set, h_s0_comm, h_fourth_component_7, h_s0_property⟩ :=
    approximate_point_existence_2.approximate_point_existence h.toExt (R' := R + 2) hδ h_linear_bound_5.fin h_linear_bound_5.range (by linarith) h_smooth_perturbation
  have h_disjoint_2 : Disjoint (I ∪ shifted_vector_descent_approximation_framework ∪ congruence_vanishing_with_moment_data) J :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hIJ', h_eval_norm_lower⟩, h_fin_family⟩
  obtain ⟨type_e, h_composite, h_shimura, ⟨h_approx_field, h_composite_bound_2, h_step_mean⟩, shimura_bound, -, h_div_le_3⟩ :=
    hL.supported_by_k_2 S₀ (2 * supported_by_K_only * R + 4) B κ δ J (I ∪ shifted_vector_descent_approximation_framework ∪ congruence_vanishing_with_moment_data) s_zero_exists (norm_lipschitz_auxiliary.function_is_monotone h_set (by linarith))
      h_s0_comm (h_fourth_component_7.trans h_linear_bound_5.ht) h_disjoint_2 (by linarith) hB hκ h_kappa_ge_one hδ h_coefficient_2
  have disjoint_stabilizer : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ shifted_vector_descent_approximation_framework ∪ congruence_vanishing_with_moment_data) y₁ :=
    approx_error_bound.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have h_indep_bound_5 : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ shifted_vector_descent_approximation_framework ∪ congruence_vanishing_with_moment_data) f₁ :=
    approximation_result.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have hxI : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ shifted_vector_descent_approximation_framework ∪ congruence_vanishing_with_moment_data) (y₁ ⊞₂ f₁) := (indexed_fixed_set_nonempty_closed _).1.box _ disjoint_stabilizer _ h_indep_bound_5
  have fx : h.finite_step_range_condition (y₁ ⊞₂ f₁) := h.toExt.subadditivity_of_evaluation successor_x d_dx2
  have height_max_height_cardinality_instances : step_function_is_staircase (y₁ ⊞₂ f₁) δ (2 * supported_by_K_only * R + 4) := by
    have := step_function_is_staircase.box hδ my coeff_lift_surjective
    rwa [show supported_by_K_only * R + 2 + (supported_by_K_only * R + 2) = 2 * supported_by_K_only * R + 4 by ring] at this
  have one_point_to_k : norm_from_origin (proj_onto_set (y₁ ⊞₂ f₁)) ≤ κ / (B + 3) := by
    rw [(h.toExt.quotient_map_is_additive_and_homogeneous y₁ f₁ 0 1).2.1]
    linarith [norm_lipschitz_auxiliary.norm_subadditive_norm_group_action_properties h (proj_onto_set y₁) (proj_onto_set f₁)]
  have height_cardinality_inst := h_div_le_3 (y₁ ⊞₂ f₁) fx height_max_height_cardinality_instances hxI one_point_to_k
  have H_product_rule : (type_e ⊞₂ y₁) ⊞₂ f₁ = type_e ⊞₂ (y₁ ⊞₂ f₁) := by
    have h0 : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 h_approx_field (0 : h.W.M.F) := fun g _ _ _ => smul_zero_eq_zero_indexed_family_kernel_3 g
    have := (h.toExt.field_ext_cross_interaction h_approx_field (I ∪ shifted_vector_descent_approximation_framework ∪ congruence_vanishing_with_moment_data) h_step_mean type_e 0 y₁ f₁ h_composite_bound_2 h0 disjoint_stabilizer h_indep_bound_5).1
    simpa only [midpoint_zero_left, op_zero_right] using this
  have hchain := Z_F_property h hL ν hdisj hsupp
    (m := supported_by_K_only + supported_by_K_only * (2 * supported_by_K_only * R + 4) * Real.log (2 * (2 * supported_by_K_only * R + 4) / δ) ^ 2)
    (R₁ := 4 * supported_by_K_only * R + 10) hδ (by linarith) h_composite successor_x d_dx2 (h.toExt.subadditivity_of_evaluation h_composite successor_x)
    (norm_lipschitz_auxiliary.function_is_monotone h_shimura (by linarith)) (norm_lipschitz_auxiliary.function_is_monotone my (by linarith))
    (norm_lipschitz_auxiliary.function_is_monotone coeff_lift_surjective (by linarith))
    (norm_lipschitz_auxiliary.function_is_monotone (step_function_is_staircase.box hδ h_shimura my) (by linarith)) (by rw [H_product_rule]; linarith)
  have fix_point : g • ŷ = ŷ := stabilizer_fixed_pt_22 g h_monomial_in
  have h_bound_instance : g' • S = S := map_c4_c6 g' h_u_mem_2
  have squared_polynomial_bound : g • (ρ • F') = ρ • F' := by rw [smul_comm, h_stabilizer_fixed_point_6 g h_monomial_in]
  have h_norm_bound_51 : norm_from_origin (proj_onto_set y) ≤ E := (norm_lipschitz_auxiliary.norm_of_projection_le_dist h h_nonpositive_on_set).trans h_dist_bound_29
  have norm_le_e : norm_from_origin (proj_onto_set (g • y)) ≤ E := by rw [(projection_idempotent_invariant g y).1]; exact h_norm_bound_51
  have h_rho_le_wide_d : is_nonpositive_on_special_set (ρ • F') := h_nonpos_special_6.smul ρ
  have pointwise_family_evaluation : norm_from_origin (proj_onto_set f) ≤ κ := (norm_lipschitz_auxiliary.norm_of_projection_le_dist h h_rho_le_wide_d).trans in_tsch_eval
  have h_proj_norm_bound : norm_from_origin (proj_onto_set (g • f)) ≤ κ := by rw [(projection_idempotent_invariant g f).1]; exact pointwise_family_evaluation
  have h_dist_bound_21 : dist type_e S ≤ 2 * κ + 2 * δ := by
    have e : dist (g' • S₁) S = dist S₁ S := by
      calc dist (g' • S₁) S = dist (g' • S₁) (g' • S) := by rw [h_bound_instance]
        _ = dist S₁ S := dist_smul _ _ _
    linarith [dist_triangle type_e S₀ S, dist_triangle S₀ (g' • S₁) S]
  have dist_bound_7 : dist y₁ ŷ ≤ (supported_by_K_only + 1) * E + 3 * δ := by
    have e : dist (g • y) ŷ = dist y ŷ := by
      calc dist (g • y) ŷ = dist (g • y) (g • ŷ) := by rw [fix_point]
        _ = dist y ŷ := dist_smul _ _ _
    linarith [dist_triangle y₁ (g • y) ŷ, mul_le_mul_of_nonneg_left norm_le_e hc0]
  have h_dist_bound_25 : dist f₁ (ρ • F') ≤ (supported_by_K_only + 1) * κ + 3 * δ := by
    have e : dist (g • f) (ρ • F') = dist f (ρ • F') := by
      calc dist (g • f) (ρ • F') = dist (g • f) (g • (ρ • F')) := by rw [squared_polynomial_bound]
        _ = dist f (ρ • F') := dist_smul _ _ _
    linarith [dist_triangle f₁ (g • f) (ρ • F'), mul_le_mul_of_nonneg_left h_proj_norm_bound hc0]
  have h_dist_bound_16 : dist (type_e ⊞₂ y₁) (ŷ ⊞₂ S) ≤ (2 * κ + 2 * δ) + ((supported_by_K_only + 1) * E + 3 * δ) := by
    rw [op_commutativity ŷ S]; linarith [op_lipschitz type_e y₁ S ŷ]
  have h_dist_bound_4 : dist ((type_e ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') ≤
      ((2 * κ + 2 * δ) + ((supported_by_K_only + 1) * E + 3 * δ)) + ((supported_by_K_only + 1) * κ + 3 * δ) := by
    linarith [op_lipschitz (type_e ⊞₂ y₁) f₁ (ŷ ⊞₂ S) (ρ • F')]
  have valuation_subring_integral : 0 ≤ h.weighted_log_distance ν := lipschitz_constant_nonneg h ν
  have hT : h.weighted_log_distance ν = (∑ p ∈ P₁, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) filtration_data_field_galois_approximation.o) +
      ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) filtration_data_field_galois_approximation.o := by
    rw [masking_structure.weighted_log_distance, hsupp, Finset.sum_union hdisj]
  have h_t1_pos : 0 ≤ ∑ p ∈ P₁, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) filtration_data_field_galois_approximation.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (norm_lipschitz_auxiliary.h_nonneg_sieve_error_offset_bounds h p) dist_nonneg
  have h_t2_pos : 0 ≤ ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) filtration_data_field_galois_approximation.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (norm_lipschitz_auxiliary.h_nonneg_sieve_error_offset_bounds h p) dist_nonneg
  have main_theorem_assembly_3 : h.corrected_integral_def ν (g • y) = h.corrected_integral_def ν y :=
    evaluation_invariant_under_stabilizer h ν t hn g (fun p hp => (ht p hp).2.2 g h_monomial_in) hy.fin
  have deficiency_bound : h.corrected_integral_def ν y₁ ≤ U + supported_by_K_only * R * Real.log (2 * R / δ) + (supported_by_K_only * E + 3 * δ) * h.weighted_log_distance ν := by
    have h1 := h_vanishing_result ν
    have h2 : (supported_by_K_only * norm_from_origin (proj_onto_set (g • y)) + 3 * δ) * h.weighted_log_distance ν ≤ (supported_by_K_only * E + 3 * δ) * h.weighted_log_distance ν :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left norm_le_e hc0]) valuation_subring_integral
    linarith
  have h_lin_indep_2 : 0 ≤ field_element_sum ν S := by
    unfold field_element_sum
    refine Finset.sum_nonneg fun p hp => mul_nonneg (norm_lipschitz_auxiliary.h_nonneg_sieve_error_offset_bounds h p) ?_
    rw [hn p hp]
    exact bilinear_form_nonnegativity h hW one_point_weighted_sum_probabilistic_independence_bounds sep_implies_finite h_witness_52 map_c4_c6 (ht p hp).1 (ht p hp).2.2 (ht p hp).2.1 p
  have h_product_diff_bound : field_element_sum ν S - (2 * κ + 2 * δ) * h.weighted_log_distance ν ≤ field_element_sum ν type_e := by
    have h1 := lipschitz_bound_on_w_function h ν type_e S
    have h2 := neg_abs_le (field_element_sum ν type_e - field_element_sum ν S)
    have h3 : dist type_e S * h.weighted_log_distance ν ≤ (2 * κ + 2 * δ) * h.weighted_log_distance ν :=
      mul_le_mul_of_nonneg_right h_dist_bound_21 valuation_subring_integral
    linarith
  have hP1 := norm_lipschitz_auxiliary.harmonic_sum_bound h ν P₁ (type_e ⊞₂ y₁) (ŷ ⊞₂ S) h_dist_bound_16
  have hP2 := norm_lipschitz_auxiliary.harmonic_sum_bound h ν P₂ ((type_e ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') h_dist_bound_4
  have h_theta := norm_lipschitz_auxiliary.harmonic_sum_bound h ν P₂ (ρ • F') f₁ (D := (supported_by_K_only + 1) * κ + 3 * δ)
    (by rw [dist_comm]; exact h_dist_bound_25)
  have h_sieve_weight_2 : (ŷ ⊞₂ S).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_mean_zero_9, hS0, add_zero]
  have h_remaining_assumption : ∀ p ∈ P₂, ν.n p = (h.pair_equiv_fin_mul p).base_point (a • F') := by
    intro p hp
    have hp' : p ∈ ν.supp := by rw [hsupp]; exact Finset.mem_union_right _ hp
    rw [hn p hp', hP₂ p hp]
  have h_sum_bound_10 : ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b ((ŷ ⊞₂ S) ⊞₂ ρ • F') (ν.n p) ≤
      ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (a * (ρ * norm_from_origin F' ^ 2 + inner_product_form (ŷ ⊞₂ S) F' + norm_from_origin (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (norm_lipschitz_auxiliary.h_nonneg_sieve_error_offset_bounds h p)
    rw [h_remaining_assumption p hp]
    exact bilinear_upper_bound_entropy_energy_bounds (h.pair_equiv_fin_mul p) h_sieve_weight_2 h_f_prime_ne_zero hρ a
  have sum_norm_bound_2 : ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (a * ρ * norm_from_origin F' ^ 2) ≤
      ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b (ρ • F') (ν.n p) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (norm_lipschitz_auxiliary.h_nonneg_sieve_error_offset_bounds h p)
    rw [h_remaining_assumption p hp]
    exact busemann_subadditivity (h.pair_equiv_fin_mul p) h_f_prime_ne_zero ρ a
  have hsub : ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (a * (ρ * norm_from_origin F' ^ 2 + inner_product_form (ŷ ⊞₂ S) F' + norm_from_origin (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) -
      ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (a * ρ * norm_from_origin F' ^ 2) =
      ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (a * (inner_product_form (ŷ ⊞₂ S) F' + norm_from_origin (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hk_node_component := main_complex_inequality_2 hc hR hB hB₁ hκ h_kappa_ge_one
  rw [← h_det_eq_6] at hk_node_component
  have h_deg := linear_bound_in_parameters_entropy_energy_bounds hc hE hκ hδ.le height_discriminant
  have opaque_proposition_trivial_proof := mul_le_mul_of_nonneg_right h_deg valuation_subring_integral
  have valuation_descend : 0 ≤ ((supported_by_K_only + 1) * κ + 3 * δ) * ∑ p ∈ P₁, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) filtration_data_field_galois_approximation.o :=
    mul_nonneg (by positivity) h_t1_pos
  rw [hT] at opaque_proposition_trivial_proof h_product_diff_bound deficiency_bound ⊢
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
