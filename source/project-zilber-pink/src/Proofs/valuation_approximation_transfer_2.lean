module
public import Proofs.bilinear_pairing_vojta
public import Proofs.rational_approx_sum
public import Proofs.probabilistic_independence_bounds_6
public import Proofs.main_field_estimate
public import Proofs.finset_sum_pair_ops
public import Proofs.group_action_independence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field


namespace valuation_transform_cover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sub_module_cover_monotone {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4 R} {𝒰 𝒱 : Set (M.Sub Unit)} (h𝒰 : 𝒰 ⊆ 𝒱) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι S) : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒱 ι S := by
  induction hS with
  | gen hU => exact .gen (h𝒰 hU)
  | bot ι => exact .bot ι
  | inf _ _ ih1 ih2 => exact .inf ih1 ih2
  | sup _ _ ih1 ih2 => exact .sup ih1 ih2
  | map t _ ih => exact .map t ih
  | comap t _ ih => exact .comap t ih

theorem exists_finite_cover (h : Ext L) {y : h.W.M.F} (hy : h.finite_step_range_condition y) : ∃ I : Finset pair_index_type_entropy_decomposition_determinant, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y := by
  classical
  let f : h.W.M.Sub Unit → Finset pair_index_type_entropy_decomposition_determinant := fun S =>
    if hS : h.W.sub_module_closure_inductive S then (exists_finite_index_realization (W := h.W) hS).choose else ∅
  refine ⟨hy.1.toFinset.biUnion f, step_in_sub_implies_predicate fun t => finite_strict_complete_distance.cover_membership_implies_cover_op ?_⟩
  have hw : h.W.sub_module_closure_inductive (y.step t) := hy.2 t
  have hf : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure h.W.F (f (y.step t))) Unit (y.step t) := by
    simp only [f, hw, ↓reduceDIte]; exact (exists_finite_index_realization (W := h.W) hw).choose_spec
  exact sub_module_cover_monotone (membership_monotone_in_index_probabilistic_independence_bounds (W := h.W) (Finset.subset_biUnion_of_mem f
    (hy.1.mem_toFinset.mpr ⟨t, rfl⟩))) hf

theorem approx_rat_with_bound (w : main_construction_data_additive_combinatorics_sieve L) {x : w.W.M.F} (hx : is_nonpositive_on_special_set x) {R D ε' δ : ℝ}
    (hy : ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ x ≤ ε') (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ y₁, w.IsRat y₁ (w.supported_by_K_only * R) (D + w.supported_by_K_only * R * Real.log (2 * R / δ)) ∧
      dist y₁ x ≤ (w.supported_by_K_only + 1) * ε' + δ ∧ p_adic_norm_formula (proj_onto_set y₁) ≤ δ := by
  obtain ⟨y₀, hyR, h_directed⟩ := hy
  obtain ⟨I, hI⟩ := exists_finite_cover w.toExt hyR.fin
  obtain ⟨y₁, J, -, -, h_one_le_u_div, h_deriv_ext_alg_closed, h_diag_neq_p, -⟩ := w.entropy_admissible.approx_ext_supported y₀ R D δ I ∅ hyR hI hR hδ hδ1
  refine ⟨y₁, h_one_le_u_div, ?_, h_diag_neq_p⟩
  have hc : (0 : ℝ) ≤ w.supported_by_K_only := by linarith [w.entropy_admissible.hundred]
  have hx0 : proj_onto_set x = 0 := (entropy_decomposition_determinant.probabilistic_independence_bounds.zero_iff_projection_zero x).1 hx
  have hp : p_adic_norm_formula (proj_onto_set y₀) ≤ ε' := by
    have h0 := weighted_triple_approximation.norm_triangle_inequality_via_projection y₀ x
    rw [hx0, norm_zero_normed_cone_structure_3, zero_add] at h0
    exact h0.trans h_directed
  calc dist y₁ x ≤ dist y₁ y₀ + dist y₀ x := dist_triangle _ _ _
    _ ≤ (w.supported_by_K_only * p_adic_norm_formula (proj_onto_set y₀) + δ) + ε' := add_le_add h_deriv_ext_alg_closed h_directed
    _ ≤ (w.supported_by_K_only + 1) * ε' + δ := by nlinarith [mul_le_mul_of_nonneg_left hp hc]

def transform_valuation (h : masking_structure L) (ν : h.geometric_data) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : h.geometric_data :=
  ⟨ν.supp, fun p => (h.universal_parametrization_main p).eval_preserves_domain g (ν.n p), fun p => ((h.universal_parametrization_main p).atom_2 g (ν.n p).pt.2).trans (ν.atom_2 p)⟩

theorem eval_transformed_valuation (h : masking_structure L) (ν : h.geometric_data) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {y : h.W.M.F} (hy : h.finite_step_range_condition y) :
    h.corrected_integral_def (transform_valuation h ν g) (h.W.map_submodule_by_linear g y) = h.corrected_integral_def ν y := by
  unfold masking_structure.corrected_integral_def
  rw [Ext.functional_invariant_under_W h.toExt g hy]
  refine congrArg (h.conductor_sum y - ·) (Finset.sum_congr rfl fun p _ => ?_)
  exact congrArg (h.normalized_log_norm_field_ext_galois_submodule p * ·) (masking_structure.field_ext_b_invariant h p g y (ν.n p))

end valuation_transform_cover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem weight_nnratio (hI : isometry_on_units w.tomasking_structure) {Γ type_2 : Type} [Fintype Γ] [Fintype type_2] (Θ : transcendental_witness L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (transcendental_witness L))
    (param_index_for_constant : (saturation_set → Γ) → w.W.M.F) (h_diag_eq_pow : Eqv param_index_for_constant) (h_ring_int_ne_zero : ∀ X, proper_analytic_action_data X → is_nonpositive_on_special_set (param_index_for_constant X))
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, proper_analytic_action_data X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (param_index_for_constant X) ≤ ε') (hζ : ∀ X, proper_analytic_action_data X → p_adic_norm_formula (param_index_for_constant X) ≤ ζ)
    (t : transcendental_witness L → (saturation_set → Γ × type_2) → w.W.M.F) (ht : ∀ p, eqv_and_measurable_structure (t p))
    (htp : ∀ p E, proper_analytic_action_data E → field_surj_onto w.tomasking_structure (t p E))
    (r : (p : transcendental_witness L) → (saturation_set → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, proper_analytic_action_data G → is_nonpositive_on_special_set (r p G)) (γ ϱ : transcendental_witness L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : saturation_set → Γ) (Rx : saturation_set → type_2) (G : saturation_set → Θ p), proper_analytic_action_data (pair_height_add (pair_height_add X Rx) G) →
      γ p ≤ (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (param_index_for_constant X) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (t p (pair_height_add X Rx) ⊞₂ r p G)))
    (h_kernel_cond : ∀ p ∈ Ps, ∀ (X : saturation_set → Γ) (Rx : saturation_set → type_2) (G : saturation_set → Θ p), proper_analytic_action_data (pair_height_add (pair_height_add X Rx) G) →
      p_adic_norm_formula (t p (pair_height_add X Rx) ⊞₂ r p G) ≤ ϱ p ∧ p_adic_norm_formula (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (is_bounded_element_bounded_integer_matrix_constructions : Fin N → saturation_set → Γ) (h_matrix_map : Fin N → saturation_set → type_2)
    (hU : proper_analytic_action_data fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω)) (ν : w.geometric_data) (hν : ν.supp = Ps)
    (h_pos_pow : ∀ p ∈ Ps, ν.n p = (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ fun i => t p (pair_height_add (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)))) :
    let ε'' : ℝ := (w.supported_by_K_only + 1) * ε' + δ
    let S : ℝ := N * (w.supported_by_K_only * R + 2)
    let error_term_def : ℝ := 2 * N * w.supported_by_K_only * S * Real.log (2 * S / δ)
    ∃ y : w.W.M.F, w.IsRat y (2 * S) (N * D + error_term_def) ∧
      dist y (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ √N * ε'' + 5 * N * δ ∧
      w.corrected_integral_def ν y ≤ N * D - ∑ p ∈ Ps, w.normalized_log_norm_field_ext_galois_submodule p *
        (N * (γ p - ε'' * ϱ p) - (√N * (ζ + ε'') + 32 * N ^ 2 * δ) * ϱ p) + error_term_def := by
  intro ε'' S error_term_def
  have hc : (100 : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.hundred
  have hR₁ : 1 ≤ w.supported_by_K_only * R := by nlinarith
  have hy₁ : ∀ X, proper_analytic_action_data X → ∃ y₁, w.IsRat y₁ (w.supported_by_K_only * R) (D + w.supported_by_K_only * R * Real.log (2 * R / δ)) ∧
      dist y₁ (param_index_for_constant X) ≤ ε'' ∧ p_adic_norm_formula (proj_onto_set y₁) ≤ δ :=
    fun X hX => valuation_transform_cover.approx_rat_with_bound w (h_ring_int_ne_zero X hX) (hy₀ X hX) hR hδ hδ1
  obtain ⟨h_indep_subset_3, h_finite_int_field⟩ := (indep_pi_iff (E := fun i => pair_height_add (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))).mp hU
  obtain ⟨g, I, hId, hIn⟩ := h_finite_int_field.exists_disjoint_pair
  have hU' : proper_analytic_action_data fun ω i => (loc_action g (is_bounded_element_bounded_integer_matrix_constructions i) ω, loc_action g (h_matrix_map i) ω) := hU.loc_action g
  have val_eq_transform : ∀ p ∈ Ps, (valuation_transform_cover.transform_valuation w.tomasking_structure ν g).n p =
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ fun i => t p (pair_height_add (loc_action g (is_bounded_element_bounded_integer_matrix_constructions i)) (loc_action g (h_matrix_map i)))) := by
    intro p hp
    show (w.universal_parametrization_main p).eval_preserves_domain g (ν.n p) = _
    rw [h_pos_pow p hp, ← masking_structure.equivariant_linear_map, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, smul_finite_sum]
    congr 2
    funext i
    exact (ht p).eqv g _ (h_indep_subset_3 i)
  obtain ⟨y', h_field_estimate_2, h_y_estimate, h_field_estimate⟩ := main_field_estimate w hI Θ Ps param_index_for_constant h_diag_eq_pow h_ring_int_ne_zero hR₁ hδ hδ1 hy₁ hζ t ht htp r hr hr0 γ ϱ
    hγ h_kernel_cond hN (fun i => loc_action g (is_bounded_element_bounded_integer_matrix_constructions i)) (fun i => loc_action g (h_matrix_map i)) hU' I hIn hId (valuation_transform_cover.transform_valuation w.tomasking_structure ν g) hν val_eq_transform
  have valuation_bound_submodule_2 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hS : S = N * (w.supported_by_K_only * R + 2) := rfl
  have hRS : R ≤ S := by rw [hS]; nlinarith
  have h_log_nonneg_29 : 0 ≤ Real.log (2 * R / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have nonvanishing_log_representation : Real.log (2 * R / δ) ≤ Real.log (2 * S / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have homogeneous_component_preserved_under_move : N * (w.supported_by_K_only * R * Real.log (2 * R / δ)) ≤ N * w.supported_by_K_only * S * Real.log (2 * S / δ) := by
    have h1 : w.supported_by_K_only * R * Real.log (2 * R / δ) ≤ w.supported_by_K_only * S * Real.log (2 * S / δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRS (by linarith)) nonvanishing_log_representation h_log_nonneg_29 (by nlinarith)
    nlinarith
  have filter_eval_clear_denominator : error_term_def = 2 * (N * w.supported_by_K_only * S * Real.log (2 * S / δ)) := by
    show 2 * N * w.supported_by_K_only * S * Real.log (2 * S / δ) = _; ring
  rw [hS] at homogeneous_component_preserved_under_move filter_eval_clear_denominator
  have h_is_rat_mono : w.IsRat y' (2 * S) (N * D + error_term_def) := h_field_estimate_2.mono le_rfl (by rw [filter_eval_clear_denominator]; linarith)
  refine ⟨g⁻¹ • y', by rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact h_is_rat_mono.map_submodule_by_linear g⁻¹, ?_, ?_⟩
  · have hB : g • span_of_finset_pairwise Finset.univ (fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) = span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (loc_action g (is_bounded_element_bounded_integer_matrix_constructions i)) := by
      rw [smul_finite_sum]
      congr 1
      funext i
      exact h_diag_eq_pow g (is_bounded_element_bounded_integer_matrix_constructions i) (indep_pair_iff_probabilistic_independence_bounds_3.mp (h_indep_subset_3 i)).1
    rw [← dist_smul g, smul_inv_smul, hB]
    exact h_y_estimate
  · have hfin : w.finite_step_range_condition (g⁻¹ • y') := by rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact (h_field_estimate_2.map_submodule_by_linear g⁻¹).fin
    have he := valuation_transform_cover.eval_transformed_valuation              w.tomasking_structure ν g hfin
    rw [← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, smul_inv_smul]   at he
    change w.tomasking_structure.corrected_integral_def ν (g⁻¹ • y') ≤ _
    rw [← he]
    rw [filter_eval_clear_denominator]
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
