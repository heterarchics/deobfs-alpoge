module
public import Proofs.field_element_sum_def
public import Proofs.field_isometry_surjection
public import Proofs.galois_ideal_short_vector
public import Proofs.convex_cone_partial_sums
public import Proofs.independent_uniform_measure
public import Proofs.entropy_step_convolution
public import Proofs.entropy_energy_bilinear
public import Proofs.group_action_invariance_5
public import Proofs.controlled_rational_approximation
public import Proofs.lipschitz_bilinear_nonnegativity
public import Proofs.energy_decomposition_entropy
public import Proofs.entropy_energy_bounds
public import Proofs.field_ext_coprime
public import Proofs.approximate_point_existence
public import Proofs.vojta_integral_functional
public import Proofs.convex_projection_geometry_2
public import Proofs.normed_cone_structure
public import Proofs.step_function_integration_2
public import Proofs.entropy_step_convolution_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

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

theorem nonnegativity_of_h_function (p : transcendental_witness L) : 0 ≤ h.normalized_log_norm_field_ext_galois_submodule p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem norm_of_projection_le_dist {u v : h.W.M.F} (boolean_component_weight : is_nonpositive_on_special_set v) : p_adic_norm_formula (proj_onto_set u) ≤ dist u v := by
  have hl := (katet_metric_space.proj_is_lipschitz_one ((special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).1.closed_convex_cone_implies_closed_convex_nonempty (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).2)).dist_le_mul u v
  have h0 : proj_onto_set v = 0 := (zero_iff_projection_zero v).mp boolean_component_weight
  unfold p_adic_norm_formula
  rw [← h0]
  simpa [proj_onto_set] using hl

theorem add_subadditive_norm (x y : h.W.M.F) : p_adic_norm_formula (x ⊞₂ y) ≤ p_adic_norm_formula x + p_adic_norm_formula y := by
  have := shift_preserves_distance_orthogonal_shift_algebra x y (0 : h.W.M.F) 0
  simpa only [p_adic_norm_formula, op_zero_right] using this

open Classical in
theorem B_eisenstein_bound (ν : h.geometric_data) (s : Finset (transcendental_witness L)) (u u' : h.W.M.F) {D : ℝ} (hD : dist u u' ≤ D) :
    ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b u (ν.n p) ≤
      ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b u' (ν.n p) + D * ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) chain_of_boxes.o := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 := le_abs_self ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b u (ν.n p) - (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b u' (ν.n p))
  have h2 := bilipschitz_bilinear_form h p u u' (ν.atom_2 p)
  have h3 : dist u u' * dist (ν.n p) chain_of_boxes.o ≤ D * dist (ν.n p) chain_of_boxes.o :=
    mul_le_mul_of_nonneg_right hD dist_nonneg
  have h4 : (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b u (ν.n p) ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b u' (ν.n p) + D * dist (ν.n p) chain_of_boxes.o := by linarith
  calc h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b u (ν.n p)
      ≤ h.normalized_log_norm_field_ext_galois_submodule p * ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b u' (ν.n p) + D * dist (ν.n p) chain_of_boxes.o) :=
        mul_le_mul_of_nonneg_left h4 (nonnegativity_of_h_function h p)
    _ = h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b u' (ν.n p) + D * (h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) chain_of_boxes.o) := by ring

end norm_lipschitz_auxiliary

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

set_option maxHeartbeats 800000 in
open Classical in
theorem main_lower_bound_theorem_entropy_energy_bounds {supported_by_K_only : ℝ} {m0 : ℕ} (hL : entropy_admissibility h supported_by_K_only m0) {Γ Δ : Type} {W₀ : saturation_set → Γ} {Z : saturation_set → Δ}
    (hW : Loc W₀) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (sep_implies_finite : Indep W₀ Z) {I₀ J₀ : Finset pair_index_type_entropy_decomposition_determinant}
    (h_weight_bounded_2 : DependsOn W₀ (I₀ : Set pair_index_type_entropy_decomposition_determinant)) (divisibility_prop : DependsOn Z (J₀ : Set pair_index_type_entropy_decomposition_determinant)) (hIJ : Disjoint I₀ J₀) (ν : h.geometric_data) {P₁ P₂ : Finset (transcendental_witness L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) (t : transcendental_witness L → h.W.M.F)
    (hn : ∀ p ∈ ν.supp, ν.n p = (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (t p))
    (ht : ∀ p ∈ ν.supp, is_nonpositive_on_special_set (t p) ∧ field_surj_onto h (t p) ∧ stabilizer_of_coloring W₀ (t p))
    {F' : h.W.M.F} {a ρ : ℝ≥0} (hP₂ : ∀ p ∈ P₂, t p = a • F') (h_f_prime_ne_zero : F'.step_mean = 0) (h_nonpos_special_3 : is_nonpositive_on_special_set F')
    (h_stabilizer_fixed_point_4 : stabilizer_of_coloring W₀ F') {Λ : ℝ} (hΛ : p_adic_norm_formula F' ≤ Λ)
    {y ŷ S : h.W.M.F} {R B B₁ E U κ : ℝ} (hy : h.IsRat y R B) (hyf : exists_renaming_stabilizer_probabilistic_independence_bounds_3 y) (h_dist_bound_21 : dist y ŷ ≤ E)
    (h_nonpositive_on_set_2 : is_nonpositive_on_special_set ŷ) (step_mean_zero_4 : ŷ.step_mean = 0) (stabilizer_fixed_pt_3 : stabilizer_of_coloring W₀ ŷ) (hU : h.corrected_integral_def ν y ≤ U)
    (h_witness_62 : is_nonpositive_on_special_set S) (hS0 : S.step_mean = 0) (map_c4_c6 : stabilizer_of_coloring Z S)
    (h_pair_7 : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 S₁ ∧ dist S₁ S ≤ κ)
    (hFa : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 f ∧ dist f (ρ • F') ≤ κ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E) (hκ : 0 < κ) (h_kappa_ge_one : κ ≤ 1) (hρ : 0 < ρ) :
    0 ≤ U + B₁ + ∑ p ∈ P₁, h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (ŷ ⊞₂ S) (ν.n p) +
      ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (a * (fin_sum_inclusion (ŷ ⊞₂ S) F' + p_adic_norm_formula (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) +
      100 * supported_by_K_only ^ 3 * R * Real.log (100 * supported_by_K_only * R * (B + B₁ + 3) / κ) ^ 2 +
      10 * supported_by_K_only * (E + κ) * h.weighted_log_distance ν := by
  obtain ⟨S₁, hS₁, h_alg_set, h_s1_le_s⟩ := h_pair_7
  obtain ⟨f, hf, hff, in_tsch_eval⟩ := hFa
  have hc : 100 ≤ supported_by_K_only := hL.hundred
  have hc0 : 0 ≤ supported_by_K_only := by linarith
  obtain ⟨δ, h_det_eq_11⟩ : ∃ δ : ℝ, δ = κ / (10 * (B + B₁ + 3)) := ⟨_, rfl⟩
  have hX : 0 < 10 * (B + B₁ + 3) := by linarith
  have hδ : 0 < δ := h_det_eq_11 ▸ div_pos hκ hX
  have h_delta_multiplicative : δ * (10 * (B + B₁ + 3)) = κ := by rw [h_det_eq_11]; field_simp
  have height_discriminant : 30 * δ ≤ κ := by nlinarith
  have hδ1 : δ ≤ 1 := by linarith
  have h_coefficient_2 : δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have six_div_delta_mem : 6 * δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hcR : R ≤ supported_by_K_only * R := by nlinarith
  obtain ⟨g, g', I, J, hIJ', h_monomial_in, h_u_mem_2, h_eq_integral_divisor, hIf, h_smooth_perturbation⟩ := disjoint_dependent_group_action h h_weight_bounded_2 divisibility_prop hIJ hyf hff h_alg_set
  have hy' := is_rat_invariant_under_group h hy g
  have hf' := is_rat_invariant_under_group h hf g
  have h_linear_bound_4 := is_rat_invariant_under_group h hS₁ g'
  obtain ⟨y₁, shifted_vector_descent_approximation_framework, h_eval_norm_lower, successor_x, my, approx_error_bound, one_point_to_pair_snd, vanishing_on_invertible_R_matrices, -, h_vanishing_result⟩ := approximation_with_controlled_error h hL (I₀ := J) hy' h_eq_integral_divisor hδ hδ1 hR
  obtain ⟨f₁, congruence_vanishing_with_moment_data, h_fin_family, d_dx2, auxiliary_complex_matrix_G_result, approximation_result, pf, relation_monotone_zero_level, htf, -⟩ := approximation_with_controlled_error h hL (I₀ := J) hf' hIf hδ hδ1 hR
  obtain ⟨S₀, s_zero_exists, h_set_2, h_s0_comm, h_fourth_component_8, h_s0_property⟩ :=
    approximate_point_existence_2.approximate_point_existence h.toExt (R' := R + 2) hδ h_linear_bound_4.fin h_linear_bound_4.range (by linarith) h_smooth_perturbation
  have h_disjoint_2 : Disjoint (I ∪ shifted_vector_descent_approximation_framework ∪ congruence_vanishing_with_moment_data) J :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hIJ', h_eval_norm_lower⟩, h_fin_family⟩
  obtain ⟨pure_shimura_bounds_composite_structure, h_composite, h_shimura, ⟨h_approx_field, h_composite_bound_2, h_step_mean⟩, shimura_bound, -, h_div_le_2⟩ :=
    hL.supported_by_k_2 S₀ (2 * supported_by_K_only * R + 4) B κ δ J (I ∪ shifted_vector_descent_approximation_framework ∪ congruence_vanishing_with_moment_data) s_zero_exists (norm_lipschitz_auxiliary.function_is_monotone h_set_2 (by linarith))
      h_s0_comm (h_fourth_component_8.trans h_linear_bound_4.ht) h_disjoint_2 (by linarith) hB hκ h_kappa_ge_one hδ h_coefficient_2
  have disjoint_stabilizer : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ shifted_vector_descent_approximation_framework ∪ congruence_vanishing_with_moment_data) y₁ :=
    approx_error_bound.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have h_indep_bound_2 : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ shifted_vector_descent_approximation_framework ∪ congruence_vanishing_with_moment_data) f₁ :=
    approximation_result.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have hxI : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ shifted_vector_descent_approximation_framework ∪ congruence_vanishing_with_moment_data) (y₁ ⊞₂ f₁) := (indexed_fixed_set_nonempty_closed _).1.box _ disjoint_stabilizer _ h_indep_bound_2
  have fx : h.finite_step_range_condition (y₁ ⊞₂ f₁) := h.toExt.subadditivity_of_evaluation successor_x d_dx2
  have max_bound_bounded_arithmetic_instances_3_2 : step_function_is_staircase (y₁ ⊞₂ f₁) δ (2 * supported_by_K_only * R + 4) := by
    have := step_function_is_staircase.box hδ my auxiliary_complex_matrix_G_result
    rwa [show supported_by_K_only * R + 2 + (supported_by_K_only * R + 2) = 2 * supported_by_K_only * R + 4 by ring] at this
  have one_point_to_k : p_adic_norm_formula (proj_onto_set (y₁ ⊞₂ f₁)) ≤ κ / (B + 3) := by
    rw [(h.toExt.quotient_map_is_additive_and_homogeneous y₁ f₁ 0 1).2.1]
    linarith [norm_lipschitz_auxiliary.add_subadditive_norm h (proj_onto_set y₁) (proj_onto_set f₁)]
  have height_cardinality_inst := h_div_le_2 (y₁ ⊞₂ f₁) fx max_bound_bounded_arithmetic_instances_3_2 hxI one_point_to_k
  have H_product_rule : (pure_shimura_bounds_composite_structure ⊞₂ y₁) ⊞₂ f₁ = pure_shimura_bounds_composite_structure ⊞₂ (y₁ ⊞₂ f₁) := by
    have h0 : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 h_approx_field (0 : h.W.M.F) := fun g _ _ _ => smul_zero_eq_zero_indexed_family_kernel_3 g
    have := (h.toExt.field_ext_cross_interaction h_approx_field (I ∪ shifted_vector_descent_approximation_framework ∪ congruence_vanishing_with_moment_data) h_step_mean pure_shimura_bounds_composite_structure 0 y₁ f₁ h_composite_bound_2 h0 disjoint_stabilizer h_indep_bound_2).1
    simpa only [midpoint_zero_left, op_zero_right] using this
  have hchain := error_bound_for_injective_evaluation h hL ν hdisj hsupp
    (m := supported_by_K_only + supported_by_K_only * (2 * supported_by_K_only * R + 4) * Real.log (2 * (2 * supported_by_K_only * R + 4) / δ) ^ 2)
    (R₁ := 4 * supported_by_K_only * R + 10) hδ (by linarith) h_composite successor_x d_dx2 (h.toExt.subadditivity_of_evaluation h_composite successor_x)
    (norm_lipschitz_auxiliary.function_is_monotone h_shimura (by linarith)) (norm_lipschitz_auxiliary.function_is_monotone my (by linarith))
    (norm_lipschitz_auxiliary.function_is_monotone auxiliary_complex_matrix_G_result (by linarith))
    (norm_lipschitz_auxiliary.function_is_monotone (step_function_is_staircase.box hδ h_shimura my) (by linarith)) (by rw [H_product_rule]; linarith)
  have fix_point : g • ŷ = ŷ := stabilizer_fixed_pt_3 g h_monomial_in
  have h_bound_instance : g' • S = S := map_c4_c6 g' h_u_mem_2
  have squared_polynomial_bound : g • (ρ • F') = ρ • F' := by rw [smul_comm, h_stabilizer_fixed_point_4 g h_monomial_in]
  have h_norm_bound_40 : p_adic_norm_formula (proj_onto_set y) ≤ E := (norm_lipschitz_auxiliary.norm_of_projection_le_dist h h_nonpositive_on_set_2).trans h_dist_bound_21
  have norm_le_e : p_adic_norm_formula (proj_onto_set (g • y)) ≤ E := by rw [(projection_idempotent_invariant g y).1]; exact h_norm_bound_40
  have h_rho_le_wide_d : is_nonpositive_on_special_set (ρ • F') := h_nonpos_special_3.smul ρ
  have schmidt_subspace_bound_quadratic_form_packing_bounds : p_adic_norm_formula (proj_onto_set f) ≤ κ := (norm_lipschitz_auxiliary.norm_of_projection_le_dist h h_rho_le_wide_d).trans in_tsch_eval
  have h_proj_norm_bound : p_adic_norm_formula (proj_onto_set (g • f)) ≤ κ := by rw [(projection_idempotent_invariant g f).1]; exact schmidt_subspace_bound_quadratic_form_packing_bounds
  have h_dist_bound_12 : dist pure_shimura_bounds_composite_structure S ≤ 2 * κ + 2 * δ := by
    have e : dist (g' • S₁) S = dist S₁ S := by
      calc dist (g' • S₁) S = dist (g' • S₁) (g' • S) := by rw [h_bound_instance]
        _ = dist S₁ S := dist_smul _ _ _
    linarith [dist_triangle pure_shimura_bounds_composite_structure S₀ S, dist_triangle S₀ (g' • S₁) S]
  have dist_bound_8 : dist y₁ ŷ ≤ (supported_by_K_only + 1) * E + 3 * δ := by
    have e : dist (g • y) ŷ = dist y ŷ := by
      calc dist (g • y) ŷ = dist (g • y) (g • ŷ) := by rw [fix_point]
        _ = dist y ŷ := dist_smul _ _ _
    linarith [dist_triangle y₁ (g • y) ŷ, mul_le_mul_of_nonneg_left norm_le_e hc0]
  have h_dist_bound_18 : dist f₁ (ρ • F') ≤ (supported_by_K_only + 1) * κ + 3 * δ := by
    have e : dist (g • f) (ρ • F') = dist f (ρ • F') := by
      calc dist (g • f) (ρ • F') = dist (g • f) (g • (ρ • F')) := by rw [squared_polynomial_bound]
        _ = dist f (ρ • F') := dist_smul _ _ _
    linarith [dist_triangle f₁ (g • f) (ρ • F'), mul_le_mul_of_nonneg_left h_proj_norm_bound hc0]
  have h_dist_bound_9 : dist (pure_shimura_bounds_composite_structure ⊞₂ y₁) (ŷ ⊞₂ S) ≤ (2 * κ + 2 * δ) + ((supported_by_K_only + 1) * E + 3 * δ) := by
    rw [op_commutativity ŷ S]; linarith [shift_preserves_distance_orthogonal_shift_algebra pure_shimura_bounds_composite_structure y₁ S ŷ]
  have h_dist_bound_2 : dist ((pure_shimura_bounds_composite_structure ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') ≤
      ((2 * κ + 2 * δ) + ((supported_by_K_only + 1) * E + 3 * δ)) + ((supported_by_K_only + 1) * κ + 3 * δ) := by
    linarith [shift_preserves_distance_orthogonal_shift_algebra (pure_shimura_bounds_composite_structure ⊞₂ y₁) f₁ (ŷ ⊞₂ S) (ρ • F')]
  have valuation_subring_integral : 0 ≤ h.weighted_log_distance ν := lipschitz_constant_nonneg h ν
  have hT : h.weighted_log_distance ν = (∑ p ∈ P₁, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) chain_of_boxes.o) +
      ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) chain_of_boxes.o := by
    rw [masking_structure.weighted_log_distance, hsupp, Finset.sum_union hdisj]
  have h_t1_pos_2 : 0 ≤ ∑ p ∈ P₁, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) chain_of_boxes.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (norm_lipschitz_auxiliary.nonnegativity_of_h_function h p) dist_nonneg
  have h_t2_pos : 0 ≤ ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) chain_of_boxes.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (norm_lipschitz_auxiliary.nonnegativity_of_h_function h p) dist_nonneg
  have eigenvalue_equation_for_P_e : h.corrected_integral_def ν (g • y) = h.corrected_integral_def ν y :=
    evaluation_invariant_under_stabilizer h ν t hn g (fun p hp => (ht p hp).2.2 g h_monomial_in) hy.fin
  have deficiency_bound : h.corrected_integral_def ν y₁ ≤ U + supported_by_K_only * R * Real.log (2 * R / δ) + (supported_by_K_only * E + 3 * δ) * h.weighted_log_distance ν := by
    have h1 := h_vanishing_result ν
    have h2 : (supported_by_K_only * p_adic_norm_formula (proj_onto_set (g • y)) + 3 * δ) * h.weighted_log_distance ν ≤ (supported_by_K_only * E + 3 * δ) * h.weighted_log_distance ν :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left norm_le_e hc0]) valuation_subring_integral
    linarith
  have h_lin_indep_5 : 0 ≤ combine_integrals ν S := by
    unfold combine_integrals
    refine Finset.sum_nonneg fun p hp => mul_nonneg (norm_lipschitz_auxiliary.nonnegativity_of_h_function h p) ?_
    rw [hn p hp]
    exact bilinear_form_nonnegativity h hW one_point_weighted_sum_probabilistic_independence_bounds sep_implies_finite h_witness_62 map_c4_c6 (ht p hp).1 (ht p hp).2.2 (ht p hp).2.1 p
  have h_product_diff_bound : combine_integrals ν S - (2 * κ + 2 * δ) * h.weighted_log_distance ν ≤ combine_integrals ν pure_shimura_bounds_composite_structure := by
    have h1 := lipschitz_bound_on_w_function h ν pure_shimura_bounds_composite_structure S
    have h2 := neg_abs_le (combine_integrals ν pure_shimura_bounds_composite_structure - combine_integrals ν S)
    have h3 : dist pure_shimura_bounds_composite_structure S * h.weighted_log_distance ν ≤ (2 * κ + 2 * δ) * h.weighted_log_distance ν :=
      mul_le_mul_of_nonneg_right h_dist_bound_12 valuation_subring_integral
    linarith
  have hP1 := norm_lipschitz_auxiliary.B_eisenstein_bound h ν P₁ (pure_shimura_bounds_composite_structure ⊞₂ y₁) (ŷ ⊞₂ S) h_dist_bound_9
  have hP2 := norm_lipschitz_auxiliary.B_eisenstein_bound h ν P₂ ((pure_shimura_bounds_composite_structure ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') h_dist_bound_2
  have h_theta_2 := norm_lipschitz_auxiliary.B_eisenstein_bound h ν P₂ (ρ • F') f₁ (D := (supported_by_K_only + 1) * κ + 3 * δ)
    (by rw [dist_comm]; exact h_dist_bound_18)
  have h_sieve_weight_2 : (ŷ ⊞₂ S).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_mean_zero_4, hS0, add_zero]
  have h_remaining_assumption : ∀ p ∈ P₂, ν.n p = (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (a • F') := by
    intro p hp
    have hp' : p ∈ ν.supp := by rw [hsupp]; exact Finset.mem_union_right _ hp
    rw [hn p hp', hP₂ p hp]
  have h_sum_bound_9 : ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b ((ŷ ⊞₂ S) ⊞₂ ρ • F') (ν.n p) ≤
      ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (a * (ρ * p_adic_norm_formula F' ^ 2 + fin_sum_inclusion (ŷ ⊞₂ S) F' + p_adic_norm_formula (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (norm_lipschitz_auxiliary.nonnegativity_of_h_function h p)
    rw [h_remaining_assumption p hp]
    exact bilinear_upper_bound_entropy_energy_bounds (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) h_sieve_weight_2 h_f_prime_ne_zero hρ a
  have sum_norm_bound_2 : ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (a * ρ * p_adic_norm_formula F' ^ 2) ≤
      ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (ρ • F') (ν.n p) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (norm_lipschitz_auxiliary.nonnegativity_of_h_function h p)
    rw [h_remaining_assumption p hp]
    exact bilinear_lower_bound_entropy_energy_bounds (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) h_f_prime_ne_zero ρ a
  have hsub : ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (a * (ρ * p_adic_norm_formula F' ^ 2 + fin_sum_inclusion (ŷ ⊞₂ S) F' + p_adic_norm_formula (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) -
      ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (a * ρ * p_adic_norm_formula F' ^ 2) =
      ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (a * (fin_sum_inclusion (ŷ ⊞₂ S) F' + p_adic_norm_formula (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hk_node_component := main_complex_inequality_2 hc hR hB hB₁ hκ h_kappa_ge_one
  rw [← h_det_eq_11] at hk_node_component
  have h_deg := linear_bound_in_parameters_entropy_energy_bounds hc hE hκ hδ.le height_discriminant
  have opaque_proposition_trivial_proof_2 := mul_le_mul_of_nonneg_right h_deg valuation_subring_integral
  have valuation_descend : 0 ≤ ((supported_by_K_only + 1) * κ + 3 * δ) * ∑ p ∈ P₁, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) chain_of_boxes.o :=
    mul_nonneg (by positivity) h_t1_pos_2
  rw [hT] at opaque_proposition_trivial_proof_2 h_product_diff_bound deficiency_bound ⊢
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
