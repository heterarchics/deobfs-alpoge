module
public import Proofs.zmod_tuple_bijections
public import Proofs.additive_combinatorics_sieve_11

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_decomposition_distance

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem scalar_preserves_norm (g : equiv_relabeling_as_monodromy_matrix) (x : W.M.F) : norm_from_origin (g • x) = norm_from_origin x := by
  unfold norm_from_origin
  conv_lhs => rw [← smul_zero_eq_zero_indexed_family_kernel_3 (X := W.M.F) g]
  exact dist_smul g x 0

theorem filter_decomposition_existence {A : product_finite_type → Γ} {A₀ : product_finite_type → Δ} (hu : uniform_random_variable (shifted_pair A A₀)) :
    ∃ N : W.M.F, kernel_quotient_path_construction W A = kernel_quotient_path_construction W (shifted_pair A A₀) ⊞₂ N ∧ norm_from_origin N = norm_from_origin (kernel_quotient_path_construction W A₀) := by
  obtain ⟨B, hB⟩ := uniform_random_variable.exists_basis_x hu
  obtain ⟨B₁, B₂, hS, h1, h2⟩ := partition_block.decompose_finsupp_low_high hB hu
  obtain ⟨g, I₁, I₂, hd, v1, _c1, v2, c2, v, _c⟩ := hS
  have e1 : kernel_quotient_path_construction W A = g • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₁) := by
    rw [← h1.top, ← partition_block.top_eq_g_smul (W := W) (⟨g, I₁⟩ : partition_block)]
    unfold partition_block.top; rw [v1]
  have e2 : kernel_quotient_path_construction W A₀ = g • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₂) := by
    rw [← h2.top, ← partition_block.top_eq_g_smul (W := W) (⟨g, I₂⟩ : partition_block)]
    unfold partition_block.top; rw [v2]
  have e : kernel_quotient_path_construction W (shifted_pair A A₀) = g • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (I₁ ∪ I₂)) := by
    rw [← hB.top, ← partition_block.top_eq_g_smul (W := W) (⟨g, I₁ ∪ I₂⟩ : partition_block)]
    unfold partition_block.top; rw [v]
  refine ⟨g • indexed_module_construction W I₂, ?_, ?_⟩
  · rw [e1, e, ← smul_add_distributive, ← top_eq_g_smul hd]
  · rw [scalar_preserves_norm, e2, scalar_preserves_norm]
    have h1 := (satisfies_with_energy (W := W) I₂).2
    have h2 := norm_sq_W_eq_H (W := W) (reindex_is_local I₂)
    exact (sq_eq_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)).1 (h1.trans h2.symm)

theorem filter_distance_bound {A : product_finite_type → Γ} {A₀ : product_finite_type → Δ} (hu : uniform_random_variable (shifted_pair A A₀)) (G : W.M.F) {ρ : ℝ≥0}
    (hρ : 0 < ρ) :
    dist (preserves_truncation A (G ⊞₂ ρ • kernel_quotient_path_construction W A₀)) (kernel_quotient_path_construction W A) ^ 2 ≤
      norm_from_origin G ^ 2 + norm_from_origin (kernel_quotient_path_construction W A) ^ 2 - 2 * (inner_product_form G (kernel_quotient_path_construction W (shifted_pair A A₀)) - inner_product_form G (kernel_quotient_path_construction W A₀)) + norm_from_origin G ^ 2 / ρ := by
  obtain ⟨hA, hA₀, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  have hl : Loc A := hA.1
  have hl₀ : Loc A₀ := hA₀.1
  obtain ⟨N, hN, h_n_inl⟩ := filter_decomposition_existence (W := W) hu
  obtain ⟨hP, hP0⟩ := indep_pair_map_add_and_orthogonal (W := W) hi
  set F₀ := kernel_quotient_path_construction W A₀ with hF₀
  set z := G ⊞₂ ρ • F₀ with hz
  have hc := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) A
  have hcc := convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty hc.1 hc.2
  have hpr : ∀ u, preserves_truncation A u = proj {y : W.M.F | stabilizer_of_coloring A y} u := fun u => rfl
  have hfix : stabilizer_of_coloring A₀ (ρ • F₀) := fun g hg => by
    rw [scalar_mul_commute_probabilistic_independence_bounds, W_Z_satisfies_predicate hl₀ g hg]
  have h0 : preserves_truncation A (0 ⊞₂ ρ • F₀) = 0 := by
    rw [midpoint_zero_left, independent_averaging_eq_base hi hfix]
    exact (zero_iff_projection_zero _).1 (is_nonpositive_on_special_set.smul (loc_implies_of_construction hl₀) ρ)
  have hy : norm_from_origin (preserves_truncation A z) ≤ norm_from_origin G := by
    have h1 := (proj_is_lipschitz_one hcc).dist_le_mul z (0 ⊞₂ ρ • F₀)
    rw [← hpr, ← hpr, h0] at h1
    have h2 := op_lipschitz G (ρ • F₀) 0 (ρ • F₀)
    rw [dist_self, add_zero] at h2
    unfold norm_from_origin
    simp only [NNReal.coe_one, one_mul] at h1
    exact h1.trans h2
  have h_intro_var_26 : inner_product_form (kernel_quotient_path_construction W (shifted_pair A A₀)) F₀ = norm_from_origin F₀ ^ 2 := by
    have h3 : inner_product_form F₀ (kernel_quotient_path_construction W A) = 0 := by rw [inner_symm_normed_cone_structure]; exact hP0
    rw [hP, inner_symm_normed_cone_structure, op_commutativity, show inner_product_form F₀ (F₀ ⊞₂ kernel_quotient_path_construction W A) = (norm_from_origin F₀ ^ 2 + norm_from_origin (F₀ ⊞₂ kernel_quotient_path_construction W A) ^ 2 -
      dist F₀ (F₀ ⊞₂ kernel_quotient_path_construction W A) ^ 2) / 2 from rfl, norm_sq_expansion, h3, dist_op_right]
    ring
  have element_in_b : inner_product_form G (kernel_quotient_path_construction W (shifted_pair A A₀)) + ρ * norm_from_origin F₀ ^ 2 ≤ inner_product_form z (kernel_quotient_path_construction W (shifted_pair A A₀)) := by
    have h := additive_pairing (kernel_quotient_path_construction W (shifted_pair A A₀)) G (ρ • F₀)
    rw [inner_smul_right_normed_cone_structure, h_intro_var_26] at h
    rw [inner_symm_normed_cone_structure z, inner_symm_normed_cone_structure G]; exact h
  set g := norm_from_origin G with hg
  set s := norm_from_origin F₀ with hs
  set i := inner_product_form G F₀ with hi'
  have hg0 : 0 ≤ g := norm_nonneg_normed_cone_structure_3 _
  have hs0 : 0 ≤ s := norm_nonneg_normed_cone_structure_3 _
  have h_delta_bound_3 : (0 : ℝ) < ρ := hρ
  have hig : |i| ≤ g * s := inner_le_norm_mul_norm_normed_cone_structure_3 _ _
  have hz2 : norm_from_origin z ^ 2 = g ^ 2 + ρ ^ 2 * s ^ 2 + 2 * ρ * i := by
    rw [hz, norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure]; ring
  set t := g ^ 2 / (2 * ρ) with ht
  have height_of_pair_u_one : t * (2 * ρ) = g ^ 2 := by rw [ht]; field_simp
  have height_of_finite_family_nonneg : 0 ≤ t := by positivity
  have r_nonneg : 0 ≤ ρ * s ^ 2 + i + t := by
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : -(g * s) ≤ i := (abs_le.1 hig).1
    nlinarith [sq_nonneg ((ρ : ℝ) * s - g), mul_pos h_delta_bound_3 h_delta_bound_3]
  have hzs : norm_from_origin z * s ≤ ρ * s ^ 2 + i + t := by
    have hsq : (norm_from_origin z * s) ^ 2 ≤ (ρ * s ^ 2 + i + t) ^ 2 := by
      have : (ρ * s ^ 2 + i + t) ^ 2 - (norm_from_origin z * s) ^ 2 = (i + t) ^ 2 := by
        rw [mul_pow, hz2]; nlinarith [height_of_pair_u_one]
      nlinarith [sq_nonneg (i + t)]
    nlinarith [norm_nonneg_normed_cone_structure_3 z, sq_nonneg (norm_from_origin z * s - (ρ * s ^ 2 + i + t)), mul_nonneg (norm_nonneg_normed_cone_structure_3 z) hs0]
  have h_kappa_in_set : -(ρ * s ^ 2 + i + t) ≤ inner_product_form z N := by
    have h := inner_le_norm_mul_norm_normed_cone_structure_3 z N
    rw [h_n_inl] at h
    linarith [(abs_le.1 h).1]
  have h_z_in_analytic : inner_product_form G (kernel_quotient_path_construction W (shifted_pair A A₀)) - i - t ≤ inner_product_form z (kernel_quotient_path_construction W A) := by
    have h := additive_pairing z (kernel_quotient_path_construction W (shifted_pair A A₀)) N
    rw [← hN] at h
    linarith
  have hpc := (projection_properties_probabilistic_independence_bounds_3 hc.1 hc.2 z).2.2.2.2 (kernel_quotient_path_construction W A) (W_Z_satisfies_predicate hl)
  rw [← hpr, dist_comm] at hpc
  have hy2 : norm_from_origin (preserves_truncation A z) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) hy 2
  have h_norm_sq_nonneg : g ^ 2 / ρ = 2 * t := by rw [ht]; field_simp
  rw [h_norm_sq_nonneg]
  nlinarith [hpc, hy2, h_z_in_analytic]

end spectral_character_approximation.Filter.filter_decomposition_distance
