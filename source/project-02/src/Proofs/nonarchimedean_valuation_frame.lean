import Proofs.trilinear_frame_bounds
import Proofs.matrix_norm_valuation_transfer
import Proofs.valuation_ring_hom_props_3
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results.pairing_pattern_structure

open Module reduced_basis_valuation binary_tree ultraproduct_transfer_framework matrix_step_function_data_structure special_subvariety_dynamical_conjectures Filter

variable {g s M N : ℕ}

theorem matrix_system_data.map_filter_convergence (cartan_element_bracket_action : binary_tree.entropy_admissibility) (norm_ratio_bound_special : algebraic_integrality_boundedness) {K : Type} [Field K] (z : matrix_system_data K g s M) :
    is_log_ratio_of_suprema ⊤ (fun τ => (z.map τ.φ).neg_log_V1_weight τ.v) ∧ is_log_ratio_of_suprema ⊤ (fun τ => (z.map τ.φ).neg_log_V2_weight τ.v) ∧
      is_log_ratio_of_suprema ⊤ fun τ => (z.map τ.φ).top_index τ.v := by
  have al := cartan_element_bracket_action.alg K ⊤
  have deg_lex_monomial_order := cartan_element_bracket_action.mon K ⊤
  have tr := cartan_element_bracket_action.trop K ⊤
  have hw (w) := (norm_ratio_bound_special K ⊤).1 s M w z.b z.ξ (fun _ => trivial) fun _ => trivial
  have hc {r : ℕ} (A A' : Matrix (Fin r) (Fin M) K) (x j) : polynomial_data_structure ⊤ fun τ => submatrix_update_col_det (A.map τ.φ) (A'.map τ.φ) x j :=
    al.det _ _ (matrix_update_col_instances.matrix_update_col_preserves_property _ _ _ (fun _ _ => al.atom _ trivial) fun _ => al.atom _ trivial)
  have hu {r : ℕ} (A : Matrix (Fin r) (Fin M) K) (w x) :
      grid_index_type ⊤ fun τ => inverse_weighted_sup τ.v (A.map τ.φ) (wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ w) x :=
    deg_lex_monomial_order.inv _ (deg_lex_monomial_order.sup _ _ fun j => deg_lex_monomial_order.mul _ _ (deg_lex_monomial_order.atom _ (hc A A x j)) (hw w j))
  exact ⟨tr.neg _ (tr.log _ (cartan_element_bracket_action.mat K _ ⊤ _ (fun τ => z.V₁.map τ.φ) _ (fun _ _ => al.atom _ trivial) (hw 1)).1),
    tr.neg _ (tr.log _ (cartan_element_bracket_action.mat K _ ⊤ _ (fun τ => z.V₂.map τ.φ) _ (fun _ _ => al.atom _ trivial) (hw 2)).1),
    tr.max _ _ tr.zero (tr.neg _ (tr.log _ (deg_lex_monomial_order.sup _ _ fun a => deg_lex_monomial_order.mul _ _
      (cartan_element_bracket_action.mat K _ ⊤ _ (fun τ => (z.map τ.φ).row.submatrix a id) _ (fun _ _ => al.mul _ _ (al.sub _ _
        (al.mul _ _ (hc _ _ _ _) (hc _ _ _ _)) (al.mul _ _ (hc _ _ _ _) (hc _ _ _ _))) (hc _ _ _ _)) (hw 32)).1
      (deg_lex_monomial_order.prod _ _ _ fun _ _ => deg_lex_monomial_order.mul _ _ (deg_lex_monomial_order.mul _ _ (hu _ _ _) (hu _ _ _)) (hu _ _ _)))))⟩

section Base

variable (k : main_prop_structure) (h_proj_omega : norm_compatibility_property) (cartan_element_bracket_action : binary_tree.entropy_admissibility) (sp : ultraproduct_transfer_framework.entropy_admissibility) (re : analytic_extension_into_cone) (proj_omega_action : injective_nonzero_galois_stable) (scaled_chain_ratio_function : index_type_resolution_approximation_system)
  {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω} (hB : transcendental_extension_setup L t)
  {D : frame_data_structure_frame_volume_and_valuation_bounds Ω F g s M} (h : D.frame_data_conditions N)
include k h_proj_omega cartan_element_bracket_action sp re proj_omega_action scaled_chain_ratio_function hB h

theorem valuation_degree_bound_frame_volume_and_valuation_bounds (β : ring_hom_data L t) : D.local_factor_poly.top_index (valuation_to_absolute_value_valuation_norm_height_bounds β.1) ≤ delta L D.X β.1 := by
  have hg : 2 ≤ genus_2 Ω F := h.genus_2 ▸ h.two
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  refine max_le (Real.sInf_nonneg ?_) (le_of_forall_pos_le_add fun η hη => ?_)
  · rintro _ ⟨S, M', hm, -, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun γ hγ =>
      ((k.model.coord L Ω F t hB D.X β S M' hm.pre γ).2.2.2 hγ).1.le) zero_le_two
  have := hB.char
  have hu : valuation_to_absolute_value_valuation_norm_height_bounds β.1 (N.factorial : Ω) = 1 := by
    have := β.2.1 (N.factorial : L) (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
    rw [map_natCast] at this
    simp [valuation_to_absolute_value_coeq, this]
  have galois_topology_filter {w r : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (f : Fin r → F) (hf : ∀ i, f i ∈ D.X.R w 0) (a : Fin r → Ω) :
      norm_from_origin (valuation_to_absolute_value_valuation_norm_height_bounds β.1) (exponential_weight_set D.Q f) (wt (valuation_to_absolute_value_valuation_norm_height_bounds β.1) D.local_factor_poly.b D.local_factor_poly.ξ w) a = frame_sup_norm_reduced_basis_valuation D.X w β.1 (∑ i, a i • f i) :=
    (((proj_omega_action Ω F D.X s D.b h.branch N w M D.Q r f h0 (h.submodule_family_from_aux.mono h1) h.clamped_quantized_step hf).2.2 (valuation_to_absolute_value_valuation_norm_height_bounds β.1)).2 (valuation_to_absolute_value_nonarchimedean _) hu a).symm.trans
      (h_proj_omega L Ω F t hB D.X β hg s D.b h.branch w h0 _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)))
  obtain ⟨r, e, he, hon⟩ := (k.flatten_triple_indexed_function L Ω F t hB hg C 32 (by omega)).1.1 β
  obtain rfl : r = dim g 32 := by
    rw [← has_orthogonal_basis.finrank_eq_span_dim hon he, ← h.genus_2, hC]
    exact (sp.dim Ω F D.X 32 hg).2.2 (by omega)
  obtain ⟨γ, h0, h1, h2⟩ := scaled_chain_ratio_function L Ω F t hB hg C β _ e η hη he hon
  rw [derivation_interpolation_data.ν] at hon
  rw [hC] at he hon h1 h2
  have hmem (i) : e i ∈ D.X.R (32 : ℕ) 0 := he.le (Submodule.subset_span ⟨i, rfl⟩)
  have h3 : top_determinant_sup (valuation_to_absolute_value_valuation_norm_height_bounds β.1) (exponential_weight_set D.Q e) (wt (valuation_to_absolute_value_valuation_norm_height_bounds β.1) D.local_factor_poly.b D.local_factor_poly.ξ 32) = 1 := by
    refine ((cartan_element_bracket_action.negative_inner_sum Ω _ _ (valuation_to_absolute_value_valuation_norm_height_bounds β.1) _ _ (valuation_to_absolute_value_nonarchimedean _) fun j =>
      (h.weight_function_nonzero_frame_weight_bounds_and_trilinear_estimates _ proj_omega_action (by omega) le_rfl j).imp fun _ h => h.2).2 fun a => ?_).1
    rw [galois_topology_filter (by omega) le_rfl e hmem]
    exact (congrArg _ (hon a)).trans (by rw [Finset.sup_univ_eq_ciSup, NNReal.coe_iSup]; rfl)
  have h4 := h.local_bound_preserved_under_span (valuation_to_absolute_value_valuation_norm_height_bounds β.1) k.def_X re proj_omega_action cartan_element_bracket_action.row_at_label (valuation_to_absolute_value_nonarchimedean _) (fun i => ∑ j, γ i j • e j) fun i => by
    obtain ⟨n, c, q, h5, reduction_coordinate_height_dichotomy⟩ := h2 i
    refine ⟨n, c, q, fun l => ⟨?_, (h5 l).2⟩, reduction_coordinate_height_dichotomy⟩
    obtain ⟨_, ⟨a, ha, a', ha', rfl⟩, c, hc, e⟩ := (h5 l).1
    obtain ⟨a, rfl⟩ := radius_zero_surjection_from_spanning h.p ha.1
    obtain ⟨a', rfl⟩ := radius_zero_surjection_from_spanning h.p ha'.1
    obtain ⟨c, rfl⟩ := radius_zero_surjection_from_spanning h.q hc.1
    exact ⟨a, a', c, (galois_topology_filter (by omega) (by omega) _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h.p) a).trans_le ha.2,
      (galois_topology_filter (by omega) (by omega) _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h.p) a').trans_le ha'.2,
      (galois_topology_filter (by omega) (by omega) _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h.q) c).trans_le hc.2, e⟩
  rw [((proj_omega_action Ω F D.X s D.b h.branch N 32 M D.Q _ e (by omega) h.submodule_family_from_aux h.clamped_quantized_step hmem).2.1 _ γ).1,
    ((cartan_element_bracket_action.row_at_label Ω _ _ (exponential_weight_set D.Q e)).2 (valuation_to_absolute_value_valuation_norm_height_bounds β.1) _ fun j => (h.weight_function_positive_frame_weight_bounds_and_trilinear_estimates _ proj_omega_action (by omega) le_rfl j).le).1, h3, mul_one] at h4
  exact (neg_le_neg (Real.log_le_log ((valuation_to_absolute_value_valuation_norm_height_bounds β.1).pos h0) h4)).trans h1

theorem linear_combination_nonnegativity (no : coordinate_jacobian_bound) (algebraic_dependence_scaling_algebraic_dependence_bounds : valuation_dimension_and_covering_bounds) (frobenius_twist_def : height_degree_inequality) (hs : finite_dg_structure fun β : ring_hom_data L t => D.local_factor_poly.top_index (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) :
    0 ≤ (4 - 5 * g : ℤ) * step_mean (fun β : ring_hom_data L t => D.local_factor_poly.neg_log_V1_weight (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) +
      (g : ℤ) * step_mean (fun β : ring_hom_data L t => D.local_factor_poly.neg_log_V2_weight (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) +
      (0 : ℤ) * step_mean (fun β : ring_hom_data L t => D.local_factor_poly.top_index (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) ∧
    0 ≤ (-(2 * g + 1) : ℤ) * step_mean (fun β : ring_hom_data L t => D.local_factor_poly.neg_log_V1_weight (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) +
      (2 * g + 1 : ℤ) * step_mean (fun β : ring_hom_data L t => D.local_factor_poly.neg_log_V2_weight (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) +
      (1 - g : ℤ) * step_mean (fun β : ring_hom_data L t => D.local_factor_poly.top_index (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) := by
  have hg : 2 ≤ genus_2 Ω F := h.genus_2 ▸ h.two
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  have convolution_shift_identity_witt_vector_measure := k.combined_axioms.mean L Ω t hB
  have neg (ψ : ring_hom_data L t → ℝ) (hψ : finite_dg_structure ψ) : step_mean (fun β => -ψ β) = -step_mean ψ :=
    show step_mean (-ψ) = _ by simpa using convolution_shift_identity_witt_vector_measure.integral_axioms_2.smul (-1) ψ hψ
  obtain ⟨n1, shift_two_2, -⟩ := no L Ω F t hB hg C
  obtain ⟨m1, -, double_poly_map⟩ := k.delta_lacunary_formula L Ω F t hB hg C
  obtain ⟨v1, v2⟩ := algebraic_dependence_scaling_algebraic_dependence_bounds L Ω F t hB hg C s N 1 M _ D.b D.Q D.f₁ (hC ▸ h.branch) one_pos (hC ▸ h.submodule_family_from_aux.mono (by omega))
    (hC ▸ h.clamped_quantized_step) (hC ▸ h.one) n1 _ fun _ => rfl
  obtain ⟨period_matrix_col0, between_points_inequality⟩ := algebraic_dependence_scaling_algebraic_dependence_bounds L Ω F t hB hg C s N 2 M _ D.b D.Q D.f₂ (hC ▸ h.branch) two_pos (hC ▸ h.submodule_family_from_aux.mono (by omega))
    (hC ▸ h.clamped_quantized_step) (hC ▸ h.quadratic_poly_def) (k.flatten_triple_indexed_function L Ω F t hB hg C 2 le_rfl).1 _ fun _ => rfl
  have e1 : step_mean (fun β : ring_hom_data L t => D.local_factor_poly.neg_log_V1_weight (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) = C.la := by
    have := neg _ v1
    rw [v2, neg_neg, Nat.cast_one, shift_two_2, hC] at this
    exact this
  have e2 : step_mean (fun β : ring_hom_data L t => D.local_factor_poly.neg_log_V2_weight (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) = C.la + C.scaled_la_minus_delta := by
    have := neg _ period_matrix_col0
    rw [between_points_inequality, neg_neg, Nat.cast_ofNat, double_poly_map 2 le_rfl, hC] at this
    exact this.trans (by push_cast; ring)
  have eval_one_neg_three_sum_twelve : step_mean (fun β : ring_hom_data L t => D.local_factor_poly.top_index (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) ≤ C.ultrametric_delta_infimum := by
    have s1 : finite_dg_structure fun β : ring_hom_data L t => -D.local_factor_poly.top_index (valuation_to_absolute_value_valuation_norm_height_bounds β.1) := convolution_shift_identity_witt_vector_measure.map₂ (fun a _ => -a) _ _ (by simp) hs hs
    have := convolution_shift_identity_witt_vector_measure.integral_axioms_2.nonneg _ (convolution_shift_identity_witt_vector_measure.map₂ (fun a b => a + b) _ _ (by simp) m1 s1) fun β => by
      have := valuation_degree_bound_frame_volume_and_valuation_bounds k h_proj_omega cartan_element_bracket_action sp re proj_omega_action scaled_chain_ratio_function hB h β
      rw [← hC] at this
      exact sub_nonneg.mpr this
    have h2 := convolution_shift_identity_witt_vector_measure.integral_axioms_2.add _ _ m1 s1
    rw [neg _ hs] at h2
    exact sub_nonneg.mp (this.trans_eq h2)
  have x := frobenius_twist_def L Ω F t hB hg C
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast h.two
  have hk : C.ultrametric_delta_infimum = 12 * C.la - C.scaled_la_minus_delta := by rw [derivation_interpolation_data.scaled_la_minus_delta]; ring
  simp only [h.genus_2] at x
  rw [hk] at eval_one_neg_three_sum_twelve
  rw [e1, e2]
  push_cast
  exact ⟨by linarith, by nlinarith⟩

end Base

theorem nonarchimedean_valuation_bound_frame_volume_and_valuation_bounds (cl : conjecture_bundle_reduced_basis_valuation) (re : analytic_extension_into_cone) (proj_omega_action : injective_nonzero_galois_stable) (first_coord_increases : sigma_type_of_fin_pairs) (scaled_lift_vector_extended_scheme_cofinal_bounds : evaluation_identity_condition) (sp : ultraproduct_transfer_framework.entropy_admissibility) (torsion_implies_linear_action : frame_span_condition)
    {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] {D : frame_data_structure_frame_volume_and_valuation_bounds dual_algebraic_closure_Q K g s M} (h : D.frame_data_conditions N)
    (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (frame_derivative_formula : IsNonarchimedean v) {y : ℝ} (hy : thin_condition g v D.X D.b N y) : y ≤ D.local_factor_poly.top_index v := by
  have pt {w r : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) {f : Fin r → K} (hf : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 D.X w f) (x : eventually_in_submodule r M) : ∃ c,
      inverse_weighted_sup v (exponential_weight_set D.Q f) (wt v D.local_factor_poly.b D.local_factor_poly.ξ w) x = v c ∧ ∑ i, (c • submatrix_adjugate_row (exponential_weight_set D.Q f) x) i • f i ∈ D.X.R w 0 ∧
        diophantine_approximation_main_3.tree_truncation_data v D.X D.b N w (∑ i, (c • submatrix_adjugate_row (exponential_weight_set D.Q f) x) i • f i) := by
    obtain ⟨c, c1, c2⟩ := valuation_scaling_existence_frame_volume_and_valuation_bounds v (exponential_weight_set D.Q f) (h.weight_function_nonzero_frame_weight_bounds_and_trilinear_estimates v proj_omega_action h0 h1) x
    refine ⟨c, c1, span_implies_in_radius hf _, fun Q hQ => ?_⟩
    by_cases hb : Q.val D.X.x ∈ Set.range D.b
    · obtain ⟨l, hl⟩ := hb
      have : ⨅ l, v (Q.val D.X.x - D.b l) = 0 := le_antisymm
        ((ciInf_le (Set.finite_range _).bddBelow l).trans (by simp [hl])) (Real.iInf_nonneg fun _ => v.nonneg _)
      simp [this, h0.ne']
    · obtain ⟨j, rfl⟩ : Q ∈ Set.range D.Q := h.clamped_quantized_step ▸ ⟨hQ.1, hb, hQ.2⟩
      rw [(h.derivative_compatibility_with_evaluation cl re hf _ j).1.2]
      exact c2 j
  choose c c1 c2 using pt (by omega) (by omega) h.p
  choose c' matrix_divisibility_implies_subspace_preservation four_element_fin_vector using pt (by omega) (by omega) h.q
  have h1 : D.local_factor_poly.sigma_tendsto_at_top v ≤ (Real.exp y)⁻¹ := by
    refine Real.iSup_le (fun a => ?_) (by positivity)
    have h2 := hy (fun i => (_, _, _)) fun i => ⟨c2 (a i).1, c2 (a i).2.1, four_element_fin_vector (a i).2.2⟩
    have h3 : (exponential_weight_set D.Q fun i => D.bracket_expression (c (a i).1 • submatrix_adjugate_row D.local_factor_poly.B (a i).1) (c (a i).2.1 • submatrix_adjugate_row D.local_factor_poly.B (a i).2.1)
        (c' (a i).2.2 • submatrix_adjugate_row D.local_factor_poly.C (a i).2.2)) =
        Matrix.diagonal (fun i => c (a i).1 * c (a i).2.1 * c' (a i).2.2) * D.local_factor_poly.row.submatrix a id := by
      ext i j
      rw [Matrix.diagonal_mul, exponential_weight_set, Matrix.of_apply, frame_data_structure_frame_volume_and_valuation_bounds.trilinear_form_scalar_triple]
      exact ((h.evaluation_on_generators cl re (a i) j).smul cl _).2
    have h4 := scaled_lift_vector_extended_scheme_cofinal_bounds dual_algebraic_closure_Q K D.X s D.b h.branch N 32 M D.Q _ _ (by omega) h.submodule_family_from_aux h.clamped_quantized_step (fun i => h.derivation_commutator_span re
      (c (a i).1 • submatrix_adjugate_row D.local_factor_poly.B (a i).1) (c (a i).2.1 • submatrix_adjugate_row D.local_factor_poly.B (a i).2.1) (c' (a i).2.2 • submatrix_adjugate_row D.local_factor_poly.C (a i).2.2)) v
    rw [h3] at h4
    replace h4 := h4.trans (((first_coord_increases dual_algebraic_closure_Q _ _ _).2 v _ fun j => (h.weight_function_positive_frame_weight_bounds_and_trilinear_estimates v proj_omega_action (by omega) le_rfl j).le).1 _)
    rw [← one_div, le_div_iff₀' (Real.exp_pos y)]
    refine le_of_eq_of_le (congrArg _ (Eq.trans ?_ h4.symm)) h2
    rw [Matrix.det_diagonal, map_prod, mul_comm]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    rw [map_mul, map_mul, ← c1, ← c1, ← matrix_divisibility_implies_subspace_preservation]
    rfl
  have h5 := Real.log_le_log (h.global_max_positive v cl re proj_omega_action first_coord_increases sp torsion_implies_linear_action frame_derivative_formula) h1
  rw [Real.log_inv, Real.log_exp] at h5
  exact le_max_of_le_right (by linarith)

end bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results.pairing_pattern_structure
