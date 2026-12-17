module

public import Proofs.module_cover_distance

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace spectral_character_approximation.prime_sum_bounded_measurable.rational_approximation_error_bounds
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem dependent_rational_approximation {β : Type} [Fintype β] [DecidableEq β] {Γ : β → Type} [∀ b, Fintype (Γ b)]
    (param_index_for_constant : ∀ b, (product_finite_type → Γ b) → w.W.M.F) (h_diag_eq_pow : ∀ b, Eqv (param_index_for_constant b)) (h_ring_int_ne_zero : ∀ b X, uniform_random_variable X → is_nonpositive_on_special_set (param_index_for_constant b X))
    {R δ : ℝ} (D e : β → ℝ) (is_bounded_element_bounded_integer_matrix_constructions : ∀ b, product_finite_type → Γ b) (h_det_unit : ∀ b, uniform_random_variable (is_bounded_element_bounded_integer_matrix_constructions b))
    (hy₀ : ∀ b, ∃ y₀, w.IsRat y₀ R (D b) ∧ dist y₀ (param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b)) ≤ e b ∧ norm_from_origin (proj_onto_set y₀) ≤ δ)
    (I : β → Finset pair_index_type_entropy_decomposition_determinant) (h_deriv_continuous : ∀ b, DependsOn (is_bounded_element_bounded_integer_matrix_constructions b) (I b : Set pair_index_type_entropy_decomposition_determinant))
    (hId : Pairwise fun a c => Disjoint (I a) (I c)) :
    ∃ y : β → w.W.M.F, (∀ b, w.IsRat (y b) R (D b)) ∧
      dist (span_of_finset_pairwise Finset.univ y) (span_of_finset_pairwise Finset.univ fun b => param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b)) ≤
        √(∑ b, e b ^ 2) + Fintype.card β * δ := by
  classical
  choose residual_vector h_residual h_residual_prop h_residual_vector using hy₀
  choose K hK using fun b => module_cover_support_distance.exists_finite_support_decomposition w.toExt (h_residual b).fin
  obtain ⟨g, J, gj_nonneg, h_period_domain_exists⟩ := disjoint_extension_existence Finset.univ (fun b => K b \ I b) (Finset.univ.biUnion I)
  have h_ideal_power_bound : ∀ b, I b ⊆ Finset.univ.biUnion I := fun b =>
    Finset.subset_biUnion_of_mem I (Finset.mem_univ b)
  have hJI : ∀ a c, Disjoint (J a) (I c) := fun a c =>
    ((Finset.disjoint_union_right.mp (gj_nonneg a (Finset.mem_univ a)).2).2).mono_right (h_ideal_power_bound c)
  have h_nonneg_product_37 : ∀ b, Disjoint (K b \ I b ∪ J b) (I b) := fun b =>
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hJI b b⟩
  have h_aeval_eq_5 : ∀ b, Renaming (g b).1 (K b \ I b ∪ J b) := fun b =>
    (gj_nonneg b (Finset.mem_univ b)).1.renaming.1
  have h_reindex_fixes : ∀ b, loc_action (g b) (is_bounded_element_bounded_integer_matrix_constructions b) = is_bounded_element_bounded_integer_matrix_constructions b := fun b => Renaming.renaming_fixes_independent_probabilistic_independence_bounds (h_aeval_eq_5 b) (h_nonneg_product_37 b) (h_deriv_continuous b)
  have hBg : ∀ b, g b • param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b) = param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b) := fun b => by
    rw [h_diag_eq_pow b (g b) (is_bounded_element_bounded_integer_matrix_constructions b) (h_det_unit b), h_reindex_fixes b]
  have hyL : ∀ b, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I b ∪ J b) (g b • residual_vector b) := fun b =>
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.H_property ((hK b).mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right))
      (gj_nonneg b (Finset.mem_univ b)).1 (h_nonneg_product_37 b).symm
  have h_alg_indep_basis : ∀ b, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I b ∪ J b) (param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b)) := fun b =>
    ((h_diag_eq_pow b).span_implies (h_det_unit b)).indep_implies_determined ((h_deriv_continuous b).mono (by exact_mod_cast Finset.subset_union_left))
  have h_reg_cond : Pairwise fun a c => Disjoint (I a ∪ J a) (I c ∪ J c) := fun a c hac =>
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hId hac, (hJI c a).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hJI a c, h_period_domain_exists a (Finset.mem_univ a) c (Finset.mem_univ c) hac⟩⟩
  have h_directed : ∀ b, dist (g b • residual_vector b) (param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b)) ≤ e b := fun b => by
    rw [← hBg b, _root_.dist_smul]; exact h_residual_prop b
  have hyp : ∀ b, proj_onto_set (g b • residual_vector b) = proj_onto_set (residual_vector b) := fun b => (projection_idempotent_invariant (g b) (residual_vector b)).1
  have hB0 : ∀ b, is_nonpositive_on_special_set (param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b)) := fun b => h_ring_int_ne_zero b _ (h_det_unit b)
  have log_sum_eq : ∀ f : β → ℝ, ((Finset.univ.toList).map f).sum = ∑ b, f b := fun f =>
    Finset.sum_map_toList _ _
  refine ⟨fun b => g b • residual_vector b, fun b => main_construction_data_additive_combinatorics_sieve.IsRat.g w (h_residual b) (g b), ?_⟩
  have h1 : dist (span_of_finset_pairwise Finset.univ fun b => g b • residual_vector b) (span_of_finset_pairwise Finset.univ fun b => w.frobenius_power_apply (g b • residual_vector b)) ≤
      Fintype.card β * δ := by
    refine (module_cover_support_distance.foldr_distance_triangle_inequality_distance_triangle_fiberwise_injectivity _ _ _).trans ?_
    rw [log_sum_eq]
    have : ∀ b, dist (g b • residual_vector b) (w.frobenius_power_apply (g b • residual_vector b)) ≤ δ := fun b => by
      rw [dist_comm, (w.orthogonal_decomposition_properties_field_ext_galois_submodule (g b • residual_vector b)).2.2, hyp b]; exact h_residual_vector b
    calc ∑ b, dist (g b • residual_vector b) (w.frobenius_power_apply (g b • residual_vector b)) ≤ ∑ _b : β, δ := Finset.sum_le_sum fun b _ => this b
      _ = Fintype.card β * δ := by simp
  have hsq := pairwise_disjoint_foldr_pythagorean (h := w.tomasking_structure) (fun b => I b ∪ J b) (fun b => w.frobenius_power_apply (g b • residual_vector b))
    (fun b => param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b)) (fun b => (w.projection_preserves_membership (g b • residual_vector b) (I b ∪ J b) (is_bounded_element_bounded_integer_matrix_constructions b)).1 (hyL b)) h_alg_indep_basis
    (fun b => (w.orthogonal_decomposition_properties_field_ext_galois_submodule (g b • residual_vector b)).1) hB0 Finset.univ.toList
    ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => h_reg_cond hac)
  have hrd : ∀ b, dist (w.frobenius_power_apply (g b • residual_vector b)) (param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b)) ≤ e b := fun b => by
    calc dist (w.frobenius_power_apply (g b • residual_vector b)) (param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b)) = dist (w.frobenius_power_apply (g b • residual_vector b)) (w.frobenius_power_apply (param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b))) := by
          rw [w.projection_fixes_nilpotent _ (hB0 b)]
      _ ≤ dist (g b • residual_vector b) (param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b)) := w.projection_contractive_field_ext_galois_submodule _ _
      _ ≤ e b := h_directed b
  have hs : ∑ b, dist (w.frobenius_power_apply (g b • residual_vector b)) (param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b)) ^ 2 ≤ ∑ b, e b ^ 2 :=
    Finset.sum_le_sum fun b _ => pow_le_pow_left₀ dist_nonneg (hrd b) 2
  have dist_sq_le_bound : dist (span_of_finset_pairwise Finset.univ fun b => w.frobenius_power_apply (g b • residual_vector b)) (span_of_finset_pairwise Finset.univ fun b => param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b)) ^ 2 ≤
      ∑ b, e b ^ 2 := by
    have e1 : dist (span_of_finset_pairwise Finset.univ fun b => w.frobenius_power_apply (g b • residual_vector b)) (span_of_finset_pairwise Finset.univ fun b => param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b)) ^ 2 =
        ∑ b, dist (w.frobenius_power_apply (g b • residual_vector b)) (param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b)) ^ 2 := by
      rw [← log_sum_eq]; exact hsq
    rw [e1]; exact hs
  have h2 : dist (span_of_finset_pairwise Finset.univ fun b => w.frobenius_power_apply (g b • residual_vector b)) (span_of_finset_pairwise Finset.univ fun b => param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b)) ≤
      √(∑ b, e b ^ 2) := by
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt dist_sq_le_bound
  linarith [dist_triangle (span_of_finset_pairwise Finset.univ fun b => g b • residual_vector b)
    (span_of_finset_pairwise Finset.univ fun b => w.frobenius_power_apply (g b • residual_vector b)) (span_of_finset_pairwise Finset.univ fun b => param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b))]

end spectral_character_approximation.prime_sum_bounded_measurable.rational_approximation_error_bounds
