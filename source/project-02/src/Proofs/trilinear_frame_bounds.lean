import Proofs.valuation_frame_volume_bounds
import Proofs.valuation_reduction_props_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results.pairing_pattern_structure

open Module reduced_basis_valuation binary_tree ultraproduct_transfer_framework matrix_step_function_data_structure

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g s M N : ℕ} {D : frame_data_structure_frame_volume_and_valuation_bounds k K g s M}

theorem double_sum_swap_scalar {I : Type} [Fintype I] {r : ℕ} (x : I → k) (α : I → Fin r → k) (p : Fin r → K) :
    ∑ l, (∑ i, x i • α i) l • p l = ∑ i, x i • ∑ l, α i l • p l := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem frame_data_structure_frame_volume_and_valuation_bounds.trilinear_form_sum_expansion {I J : Type} [Fintype I] [Fintype J] (x y : I → k) (z : J → k) (α α' : I → Fin (dim g 7) → k)
    (γ : J → Fin (dim g 17) → k) : D.bracket_expression (∑ i, x i • α i) (∑ i, y i • α' i) (∑ i, z i • γ i) =
      ∑ t : I × I × J, (x t.1 * y t.2.1 * z t.2.2) • D.bracket_expression (α t.1) (α' t.2.1) (γ t.2.2) := by
  have h1 (a' c) : D.bracket_expression (∑ i, x i • α i) a' c = ∑ i, x i • D.bracket_expression (α i) a' c := by
    rw [bracket_expression, double_sum_swap_scalar, map_sum D.X.D (fun i => x i • _), Finset.sum_mul, Finset.mul_sum _ _ (∑ i, a' i • D.p i),
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [bracket_expression, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
  have h2 (a c) : D.bracket_expression a (∑ i, y i • α' i) c = ∑ i, y i • D.bracket_expression a (α' i) c := by
    rw [bracket_expression, double_sum_swap_scalar, map_sum D.X.D (fun i => y i • _), Finset.mul_sum _ _ (∑ i, a i • D.p i),
      Finset.sum_mul _ _ (D.X.D _), ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [bracket_expression, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
  have h3 (a a') : D.bracket_expression a a' (∑ i, z i • γ i) = ∑ i, z i • D.bracket_expression a a' (γ i) := by
    rw [bracket_expression, double_sum_swap_scalar, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [bracket_expression, mul_smul_comm]
  rw [h1]
  simp only [h2]
  simp only [h3, Fintype.sum_prod_type, Finset.smul_sum, smul_smul, mul_assoc]

theorem frame_data_structure_frame_volume_and_valuation_bounds.trilinear_form_scalar_triple (x y z : k) (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) :
    D.bracket_expression (x • a) (y • a') (z • c) = (x * y * z) • D.bracket_expression a a' c := by
  simpa using D.trilinear_form_sum_expansion (fun _ : Unit => x) (fun _ => y) (fun _ : Unit => z) (fun _ => a) (fun _ => a') fun _ => c

theorem span_implies_in_radius {X : Frame k K} {w r : ℕ} {f : Fin r → K} (h : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w f) (a : Fin r → k) :
    ∑ i, a i • f i ∈ X.R w 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h i)

theorem radius_zero_surjection_from_spanning {X : Frame k K} {w r : ℕ} {f : Fin r → K} (h : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w f) {φ : K} (hφ : φ ∈ X.R w 0) :
    ∃ a : Fin r → k, ∑ i, a i • f i = φ := (Submodule.mem_span_range_iff_exists_fun k).mp (h.2 ▸ hφ)

variable [alg_closed_char_zero_with_transcendental_ext k K] (h : D.frame_data_conditions N) (v : AbsoluteValue k ℝ)
include h

namespace frame_data_structure_frame_volume_and_valuation_bounds.frame_data_conditions

theorem weight_function_nonzero_frame_weight_bounds_and_trilinear_estimates (proj_omega_action : injective_nonzero_galois_stable) {w : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (j : Fin M) :
    ∃ c, c ≠ 0 ∧ wt v D.local_factor_poly.b D.local_factor_poly.ξ w j = v c :=
  ((proj_omega_action k K D.X s D.b h.branch N w M D.Q 0 Fin.elim0 h0 (h.submodule_family_from_aux.mono h1) h.clamped_quantized_step fun i => i.elim0).2.2 v).1 j

theorem weight_function_positive_frame_weight_bounds_and_trilinear_estimates (proj_omega_action : injective_nonzero_galois_stable) {w : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (j : Fin M) : 0 < wt v D.local_factor_poly.b D.local_factor_poly.ξ w j := by
  obtain ⟨c, h2, h3⟩ := h.weight_function_nonzero_frame_weight_bounds_and_trilinear_estimates v proj_omega_action h0 h1 j
  exact h3 ▸ v.pos h2

theorem derivation_commutator_span (re : analytic_extension_into_cone) (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) : D.bracket_expression a a' c ∈ D.X.R (32 : ℕ) 0 :=
  (re k K D.X s D.b h.branch (2 * 7 + 1) _
    ((re k K D.X s D.b h.branch 7 _ (span_implies_in_radius h.p a)).2.1 _ (span_implies_in_radius h.p a'))).1 17 _ (span_implies_in_radius h.q c)

theorem derivative_compatibility_with_evaluation (cl : conjecture_bundle_reduced_basis_valuation) (re : analytic_extension_into_cone) {w r : ℕ} {f : Fin r → K} (hf : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 D.X w f) (a : Fin r → k)
    (j : Fin M) : compatibility_condition_extension_data_boundedness (D.Q j) (∑ i, a i • f i) (∑ i, a i * exponential_weight_set D.Q f i j) ∧
      compatibility_condition_extension_data_boundedness (D.Q j) (D.X.D (∑ i, a i • f i)) (∑ i, a i * exponential_weight_set D.Q (fun i => D.X.D (f i)) i j) := by
  have hj : D.Q j ∈ ultraproduct_transfer_framework.clamped_quantized_step D.X D.b N := h.clamped_quantized_step ▸ ⟨j, rfl⟩
  have h1 (i) := (re k K D.X s D.b h.branch w _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 hf i)).2.2.2 _ hj.1 hj.2.1
  simp only [map_sum, Derivation.map_smul]
  exact ⟨compatibility_condition_extension_data_boundedness.growth_bound_finset_sum cl _ fun i _ => compatibility_condition_extension_data_boundedness.smul cl ⟨(h1 i).1, rfl⟩ _, compatibility_condition_extension_data_boundedness.growth_bound_finset_sum cl _ fun i _ => compatibility_condition_extension_data_boundedness.smul cl ⟨(h1 i).2, rfl⟩ _⟩

theorem evaluation_on_generators (cl : conjecture_bundle_reduced_basis_valuation) (re : analytic_extension_into_cone) (t : derivation_on_polynomial_ring g M) (j : Fin M) : compatibility_condition_extension_data_boundedness (D.Q j) (D.gen t) (D.local_factor_poly.row t j) := by
  simp only [matrix_system_data.row, Matrix.of_apply, matrix_vector_product_expansion_frame_volume_and_valuation_bounds]
  exact (((h.derivative_compatibility_with_evaluation cl re h.p _ j).1.mul cl (h.derivative_compatibility_with_evaluation cl re h.p _ j).2).sub_2 cl
    ((h.derivative_compatibility_with_evaluation cl re h.p _ j).1.mul cl (h.derivative_compatibility_with_evaluation cl re h.p _ j).2)).mul cl (h.derivative_compatibility_with_evaluation cl re h.q _ j).1

theorem log_base_ratio_nonneg (proj_omega_action : injective_nonzero_galois_stable) (t : derivation_on_polynomial_ring g M) : 0 ≤ D.local_factor_poly.log_base_ratio v t := by
  obtain ⟨_, h1, -⟩ := valuation_scaling_existence_frame_volume_and_valuation_bounds v D.local_factor_poly.B (h.weight_function_nonzero_frame_weight_bounds_and_trilinear_estimates v proj_omega_action (w := 7) (by omega) (by omega)) t.1
  obtain ⟨_, h2, -⟩ := valuation_scaling_existence_frame_volume_and_valuation_bounds v D.local_factor_poly.B (h.weight_function_nonzero_frame_weight_bounds_and_trilinear_estimates v proj_omega_action (w := 7) (by omega) (by omega)) t.2.1
  obtain ⟨_, h3, -⟩ := valuation_scaling_existence_frame_volume_and_valuation_bounds v D.local_factor_poly.C (h.weight_function_nonzero_frame_weight_bounds_and_trilinear_estimates v proj_omega_action (w := 17) (by omega) (by omega)) t.2.2
  rw [matrix_system_data.log_base_ratio, h1, h2, h3]
  positivity

theorem global_weight_bound_nonneg (proj_omega_action : injective_nonzero_galois_stable) : 0 ≤ D.local_factor_poly.sigma_tendsto_at_top v :=
  Real.iSup_nonneg fun _ => mul_nonneg (Real.iSup_nonneg fun _ => mul_nonneg (v.nonneg _)
    (Finset.prod_nonneg fun _ _ => (h.weight_function_positive_frame_weight_bounds_and_trilinear_estimates v proj_omega_action (by omega) le_rfl _).le))
    (Finset.prod_nonneg fun _ _ => h.log_base_ratio_nonneg v proj_omega_action _)

variable (cl : conjecture_bundle_reduced_basis_valuation) (re : analytic_extension_into_cone) (proj_omega_action : injective_nonzero_galois_stable) (first_coord_increases : sigma_type_of_fin_pairs)
include cl re proj_omega_action

theorem lower_bound_on_limit (frame_derivative_formula : IsNonarchimedean v) {T : Type} [Fintype T] (ι : T → derivation_on_polynomial_ring g M) (c : Fin (dim g 32) → T → k) {t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ i a, v (c i a) ≤ t * D.local_factor_poly.log_base_ratio v (ι a)) :
    top_determinant_sup v (exponential_weight_set D.Q fun i => ∑ a, c i a • D.gen (ι a)) (wt v D.local_factor_poly.b D.local_factor_poly.ξ 32) ≤ t ^ dim g 32 * D.local_factor_poly.sigma_tendsto_at_top v := by
  have e : (exponential_weight_set D.Q fun i => ∑ a, c i a • D.gen (ι a)) = Matrix.of c * D.local_factor_poly.row.submatrix ι id := by
    ext i j
    exact (compatibility_condition_extension_data_boundedness.growth_bound_finset_sum cl _ fun a _ => (h.evaluation_on_generators cl re (ι a) j).smul cl _).2
  rw [e]
  exact nonarchimedean_determinant_bound_frame_volume_and_valuation_bounds v frame_derivative_formula (h.weight_function_positive_frame_weight_bounds_and_trilinear_estimates v proj_omega_action (by omega) le_rfl) _ _ (fun a => D.local_factor_poly.log_base_ratio v (ι a)) ht (h.global_weight_bound_nonneg v proj_omega_action) hc
    fun a => le_ciSup (f := fun a : Fin (dim g 32) → derivation_on_polynomial_ring g M => top_determinant_sup v (D.local_factor_poly.row.submatrix a id)
      (wt v D.local_factor_poly.b D.local_factor_poly.ξ 32) * ∏ i, D.local_factor_poly.log_base_ratio v (a i)) (Set.finite_range _).bddAbove fun i => ι (a i)

include first_coord_increases

omit cl re in
theorem rational_function : ∃ ι : Fin (dim g 7) × Fin (dim g 7) × Fin (dim g 17) → derivation_on_polynomial_ring g M, (∀ t, 0 < D.local_factor_poly.log_base_ratio v (ι t)) ∧
    ∀ a a' c, ∃ x : _ → k, D.bracket_expression a a' c = ∑ t, x t • D.gen (ι t) ∧ (norm_from_origin v D.local_factor_poly.B (wt v D.local_factor_poly.b D.local_factor_poly.ξ 7) a ≤ 1 →
      norm_from_origin v D.local_factor_poly.B (wt v D.local_factor_poly.b D.local_factor_poly.ξ 7) a' ≤ 1 → norm_from_origin v D.local_factor_poly.C (wt v D.local_factor_poly.b D.local_factor_poly.ξ 17) c ≤ 1 →
        ∀ t, v (x t) ≤ D.local_factor_poly.log_base_ratio v (ι t)) := by
  obtain ⟨σ, p1, p2⟩ := divisor_equiv_exists v D.local_factor_poly.B first_coord_increases (h.weight_function_positive_frame_weight_bounds_and_trilinear_estimates v proj_omega_action (w := 7) (by omega) (by omega))
    ((proj_omega_action k K D.X s D.b h.branch N 7 M D.Q _ D.p (by omega) (h.submodule_family_from_aux.mono (by omega)) h.clamped_quantized_step (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h.p)).1 h.p.1)
  obtain ⟨σ', q_bracket_bound, pm_identity⟩ := divisor_equiv_exists v D.local_factor_poly.C first_coord_increases (h.weight_function_positive_frame_weight_bounds_and_trilinear_estimates v proj_omega_action (w := 17) (by omega) (by omega))
    ((proj_omega_action k K D.X s D.b h.branch N 17 M D.Q _ D.q (by omega) (h.submodule_family_from_aux.mono (by omega)) h.clamped_quantized_step (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h.q)).1 h.q.1)
  refine ⟨fun t => ((σ, t.1), (σ, t.2.1), (σ', t.2.2)), fun t => mul_pos (mul_pos (p1 _) (p1 _)) (q_bracket_bound _),
    fun a a' c => ?_⟩
  obtain ⟨x, x1, C0prime_lower_bound⟩ := p2 a
  obtain ⟨y, parameter_y_at_least_one, y2⟩ := p2 a'
  obtain ⟨z, derivation_pair_in_closure, total_scale⟩ := pm_identity c
  refine ⟨fun t => x t.1 * y t.2.1 * z t.2.2, ?_, fun h1 h2 h3 t => ?_⟩
  · rw [x1, parameter_y_at_least_one, derivation_pair_in_closure, trilinear_form_sum_expansion]
    rfl
  · rw [map_mul, map_mul]
    exact mul_le_mul (mul_le_mul (C0prime_lower_bound h1 _) (y2 h2 _) (v.nonneg _) (p1 _).le) (total_scale h3 _) (v.nonneg _)
      (mul_pos (p1 _) (p1 _)).le

theorem local_bound_preserved_under_span (frame_derivative_formula : IsNonarchimedean v) (φ : Fin (dim g 32) → K) (hφ : ∀ i, φ i ∈ bounded_hull v {ψ | ∃ a a' c,
    norm_from_origin v D.local_factor_poly.B (wt v D.local_factor_poly.b D.local_factor_poly.ξ 7) a ≤ 1 ∧ norm_from_origin v D.local_factor_poly.B (wt v D.local_factor_poly.b D.local_factor_poly.ξ 7) a' ≤ 1 ∧
      norm_from_origin v D.local_factor_poly.C (wt v D.local_factor_poly.b D.local_factor_poly.ξ 17) c ≤ 1 ∧ ψ = D.bracket_expression a a' c}) :
    top_determinant_sup v (exponential_weight_set D.Q φ) (wt v D.local_factor_poly.b D.local_factor_poly.ξ 32) ≤ D.local_factor_poly.sigma_tendsto_at_top v := by
  obtain ⟨ι, h1, h2⟩ := h.rational_function v proj_omega_action first_coord_increases
  have key (i) : ∃ c : _ → k, (∀ a, v (c a) ≤ 1 * D.local_factor_poly.log_base_ratio v (ι a)) ∧ φ i = ∑ a, c a • D.gen (ι a) := by
    obtain ⟨n, c, q, h3, h4⟩ := hφ i
    choose a a' c' n1 shift_two_2 degree_triple e using fun l => (h3 l).1
    choose x x1 C0prime_lower_bound using fun l => h2 (a l) (a' l) (c' l)
    refine ⟨fun t => ∑ l, c l * x l t, fun t => nonarchimedean_det_bound_and_submatrix_update.norm_sum_le_sup frame_derivative_formula _ _ (by simpa using (h1 t).le) fun l _ => ?_, ?_⟩
    · rw [map_mul]
      exact mul_le_mul (h3 l).2 (C0prime_lower_bound l (n1 l) (shift_two_2 l) (degree_triple l) t) (v.nonneg _) zero_le_one
    · simp only [h4, e, x1, Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
  choose c c1 c2 using key
  simpa [← c2] using h.lower_bound_on_limit v cl re proj_omega_action frame_derivative_formula ι c zero_le_one c1

theorem global_max_positive (sp : ultraproduct_transfer_framework.entropy_admissibility) (torsion_implies_linear_action : frame_span_condition) (frame_derivative_formula : IsNonarchimedean v) : 0 < D.local_factor_poly.sigma_tendsto_at_top v := by
  obtain ⟨ι, h1, h2⟩ := h.rational_function v proj_omega_action first_coord_increases
  obtain ⟨e, he⟩ := (exists_power_basis sp D.X h.genus_2 h.two).2 32 (by omega)
  have key (i) : ∃ c : _ → k, ∑ a, c a • D.gen (ι a) = e i := by
    refine (Submodule.mem_span_range_iff_exists_fun k).mp (Submodule.span_le.mpr ?_
      (torsion_implies_linear_action k K D.X (h.genus_2 ▸ h.two) (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 he i)))
    rintro _ ⟨a, ha, a', ha', c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := radius_zero_surjection_from_spanning h.p ha
    obtain ⟨a', rfl⟩ := radius_zero_surjection_from_spanning h.p ha'
    obtain ⟨c, rfl⟩ := radius_zero_surjection_from_spanning h.q hc
    obtain ⟨x, hx, -⟩ := h2 a a' c
    exact (Submodule.mem_span_range_iff_exists_fun k).mpr ⟨x, hx.symm⟩
  choose c hc using key
  obtain ⟨t, ht⟩ := (Set.finite_range fun x : _ × _ => v (c x.1 x.2) / D.local_factor_poly.log_base_ratio v (ι x.2)).bddAbove
  have h3 := h.lower_bound_on_limit v cl re proj_omega_action frame_derivative_formula ι c (le_max_left 0 t) fun i a =>
    (div_le_iff₀ (h1 a)).mp ((ht ⟨(i, a), rfl⟩).trans (le_max_right _ _))
  simp only [hc] at h3
  have h4 := ((first_coord_increases k _ _ (exponential_weight_set D.Q e)).2 v _ fun j => (h.weight_function_positive_frame_weight_bounds_and_trilinear_estimates v proj_omega_action (by omega) le_rfl j).le).2.2.2.2
    ((proj_omega_action k K D.X s D.b h.branch N 32 M D.Q _ e (by omega) h.submodule_family_from_aux h.clamped_quantized_step (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 he)).1 he.1)
    (h.weight_function_positive_frame_weight_bounds_and_trilinear_estimates v proj_omega_action (by omega) le_rfl)
  exact pos_of_mul_pos_right (h4.trans_le h3) (by positivity)

end frame_data_structure_frame_volume_and_valuation_bounds.frame_data_conditions

end bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results.pairing_pattern_structure
