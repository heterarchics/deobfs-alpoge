module

public import Proofs.entropy_step_convolution
public import Proofs.convex_cone_partial_sums
public import Proofs.entropy_degree_bounds
public import Proofs.height_sublattice_bounds
public import Proofs.int_to_rat_matrix_map_2
public import Proofs.submodule_coloring_predicate
public import Proofs.matrix_vector_submodule_actions

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

section Elements
variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem submodule_map_preimage_composition {S : A.M.Sub ι} {B : A.M.Sub κ} (G : Matrix κ ι ℚ) (hB : B ≤ S.map G) :
    (S.sum_submodule B).map (Matrix.fromCols G 1) = S.map G := by
  apply le_antisymm
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro x hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup] at hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matrix_vec_mul_fromCols, gl_rep_one]
    refine Submodule.add_mem _ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨_, hx.1, rfl⟩) ?_
    exact (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 hB) hx.2
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro a ha
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x]
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨Sum.elim a 0, ?_, ?_⟩
    · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup]
      exact ⟨ha, Submodule.zero_mem _⟩
    · rw [matrix_vec_mul_fromCols, gl_rep_one]
      ext k
      simp

theorem preimage_kernel_intersection_trivial (S : A.M.Sub ι) (B : A.M.Sub κ) (G : Matrix κ ι ℚ) :
    S.sum_submodule B ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.fromCols G 1) ⊥ ⊓
        matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) ⊥ = ⊥ := by
  ext x
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, Submodule.mem_bot,
    matrix_vec_mul_fromCols, gl_rep_one, graded_map_preserves_zero, add_zero]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    rw [h2, map_zero, zero_add] at h1
    funext j
    cases j with
    | inl i => exact congrFun h2 i
    | inr k => exact congrFun h1 k
  · rintro rfl
    refine ⟨⟨Submodule.zero_mem _, ?_⟩, rfl⟩
    show multiplicative_action_instance A.M.W G 0 + 0 = 0
    simp

theorem submodule_decomposition_bound {S S' : A.M.Sub ι} (hle : S' ≤ S) (G : Matrix κ ι ℚ) :
    S' ≤ (S.sum_submodule (S'.map G) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.fromCols G 1) ⊥).map
      (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro a ha
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨Sum.elim a (-(multiplicative_action_instance A.M.W G a)), ?_, ?_⟩
  · simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe,
      Submodule.mem_bot, matrix_vec_mul_fromCols, gl_rep_one]
    refine ⟨⟨(matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 hle) ha, ?_⟩, ?_⟩
    · exact Submodule.neg_mem _ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨a, ha, rfl⟩)
    · funext k
      simp
  · rw [matrix_vec_mul_fromCols, gl_rep_one, graded_map_preserves_zero]
    simp

end Elements

theorem degree_difference_under_injective_map {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {S S' : A.M.Sub ι} (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') (hle : S' ≤ S) (g : Matrix κ ι ℤ)
    (hg : Function.Injective g.mulVec) {N : ℕ} (hN : 1 ≤ N) (h_g_le_n : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ g) N) :
    d.deg S - d.deg S' - (finite_strict_complete_distance.theta_log_map S - finite_strict_complete_distance.theta_log_map S') * Real.log N -
        3 * entropy_bound_m (Fintype.card ι + 2 * Fintype.card κ) ≤
      d.deg (matroid_structure_entropy_decomposition_determinant_3.g_S_bound g S) - d.deg (matroid_structure_entropy_decomposition_determinant_3.g_S_bound g S') := by
  classical
  set G : Matrix κ ι ℚ := matrix_map_int_to_ring ℚ g with h_zero_2
  set B : A.M.Sub κ := matroid_structure_entropy_decomposition_determinant_3.g_S_bound g S' with b_def
  set X : A.M.Sub (ι ⊕ κ) := matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O S B with h_ratio_quantity_eq
  have hB : A.sub_module_closure_inductive B := matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map _ hS'
  have hX : A.sub_module_closure_inductive X := matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type hS hB
  have b_le_g_sub_u : B ≤ S.map G := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ hle
  have log_cubed_bound_eq : finite_strict_complete_distance.theta_log_map B = finite_strict_complete_distance.theta_log_map S' := matrix_word_quotient_entropy.height_preimage_invariant hg S'
  have h_log_bound_nonneg : finite_strict_complete_distance.theta_log_map (matroid_structure_entropy_decomposition_determinant_3.g_S_bound g S) = finite_strict_complete_distance.theta_log_map S := matrix_word_quotient_entropy.height_preimage_invariant hg S
  have valuation_bound_submodule_2 : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have key := d.height_column_scaling_identity hS hB G (1 : Matrix κ κ ℚ) valuation_bound_submodule_2
  set eta_T_extended : Matrix κ (ι ⊕ κ) ℚ := Matrix.fromCols G ((N : ℚ) • (1 : Matrix κ κ ℚ)) with applied_result
  have hnorm : matrix_bounded_by_entropy_decomposition_determinant eta_T_extended N := by
    intro k j
    cases j with
    | inl i => simpa [applied_result] using h_g_le_n k i
    | inr k' =>
      by_cases hk : k = k'
      · subst hk; simp [applied_result]
      · simp [applied_result, Matrix.one_apply_ne hk]
  have h_eval_bound_6 : X.map eta_T_extended ≤ S.map G := by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro x hx
    rw [h_ratio_quantity_eq, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup] at hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, applied_result, matrix_vec_mul_fromCols, matrix_vec_mul_smul, gl_rep_one]
    refine Submodule.add_mem _ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨_, hx.1, rfl⟩) (Submodule.smul_mem _ _ ?_)
    exact (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 b_le_g_sub_u) hx.2
  have log_cubed_eq : finite_strict_complete_distance.theta_log_map (X.map eta_T_extended) ≤ finite_strict_complete_distance.theta_log_map S := (finite_strict_complete_distance.rank_monotone_in_naturals h_eval_bound_6).trans_eq h_log_bound_nonneg
  have bN := d.height_upper_bound_height_and_prime_bounds hX h_pos_n hnorm
  have witt_frobenius_correction_poly := d.rank_bound_identity_cols (X := X ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 eta_T_extended ⊥)
    (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_meet hX (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_preimage _ matroid_structure_entropy_decomposition_determinant_3.bottom_submodule_is_good))
  set t1 : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g 1 with main_hypothesis_bundle_instance
  set pr : Matrix ι (ι ⊕ κ) ℤ := Matrix.fromCols 1 0 with hpr
  have h_map_eq_cols : matrix_map_int_to_ring ℚ t1 = Matrix.fromCols G 1 := by rw [main_hypothesis_bundle_instance, integer_matrix_height_bounds.map_from_cols, integer_matrix_height_bounds.int_matrix_map_one_gaussian_theta_transformations]
  have matrix_map_eq : matrix_map_int_to_ring ℚ pr = Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ) := by
    rw [hpr, integer_matrix_height_bounds.map_from_cols, integer_matrix_height_bounds.int_matrix_map_one_gaussian_theta_transformations, integer_matrix_height_bounds.map_int_matrix_zero]
  set K : A.M.Sub (ι ⊕ κ) := X ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.fromCols G 1) ⊥ with h_k_def_2
  have hK : A.sub_module_closure_inductive K := matroid_structure_entropy_decomposition_determinant_3.good_closed_under_meet hX (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_preimage _ matroid_structure_entropy_decomposition_determinant_3.bottom_submodule_is_good)
  have v1 : d.entropy_adjusted_by_matrix X (Matrix.fromCols G 1) = d.atom_2 X t1 := by rw [← h_map_eq_cols, d.height_coe_integer_matrix hX]
  have v2 : d.entropy_adjusted_by_matrix K (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) = d.atom_2 K pr := by
    rw [← matrix_map_eq, d.height_coe_integer_matrix hK]
  have h_mapped_sub : matroid_structure_entropy_decomposition_determinant_3.g_S_bound t1 X = matroid_structure_entropy_decomposition_determinant_3.g_S_bound g S := by
    show X.map (matrix_map_int_to_ring ℚ t1) = S.map G
    rw [h_map_eq_cols]; exact submodule_map_preimage_composition G b_le_g_sub_u
  have h_gen_generic_preserve : matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff t1 X = K := by
    show X ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ t1) ⊥ = K
    rw [h_map_eq_cols]
  have h_psi_bot_comap : matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff pr K = ⊥ := by
    show K ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ pr) ⊥ = ⊥
    rw [matrix_map_eq]; exact preimage_kernel_intersection_trivial S B G
  have h_log_cubed_eq_4 : finite_strict_complete_distance.theta_log_map K = finite_strict_complete_distance.theta_log_map S' := by
    have h1 := finite_strict_complete_distance.rank_map_decomposition (Matrix.fromCols G 1) X
    rw [submodule_map_preimage_composition G b_le_g_sub_u] at h1
    have h2 : finite_strict_complete_distance.theta_log_map X = finite_strict_complete_distance.theta_log_map S + finite_strict_complete_distance.theta_log_map B := finite_strict_complete_distance.rank_direct_sum_additive S B
    have h3 : finite_strict_complete_distance.theta_log_map (S.map G) = finite_strict_complete_distance.theta_log_map S := h_log_bound_nonneg
    rw [h_k_def_2]; linarith
  have mapped_sub_eq : matroid_structure_entropy_decomposition_determinant_3.g_S_bound pr K = S' := by
    have hle' : S' ≤ matroid_structure_entropy_decomposition_determinant_3.g_S_bound pr K := by
      show S' ≤ K.map (matrix_map_int_to_ring ℚ pr)
      rw [matrix_map_eq]; exact submodule_decomposition_bound hle G
    have h_le_seventh_iterate : finite_strict_complete_distance.theta_log_map (matroid_structure_entropy_decomposition_determinant_3.g_S_bound pr K) ≤ finite_strict_complete_distance.theta_log_map S' := by
      have h1 := finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring ℚ pr) K
      have h2 : K ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ pr) ⊥ = ⊥ := h_psi_bot_comap
      rw [h2, finite_strict_complete_distance.rank_bot_zero] at h1
      show finite_strict_complete_distance.theta_log_map (K.map (matrix_map_int_to_ring ℚ pr)) ≤ finite_strict_complete_distance.theta_log_map S'
      linarith
    exact (finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 hle' h_le_seventh_iterate).symm
  have nat_degree_pow : d.deg X = d.deg S + d.deg B := d.sum_submodule S B hS hB
  have hτ1 := matrix_word_quotient_entropy.matrix_form_nonneg t1 hX
  have hτ2 := matrix_word_quotient_entropy.matrix_form_nonneg pr hK
  have e1 : d.atom_2 X t1 = d.deg S + d.deg B - d.deg K - d.deg (matroid_structure_entropy_decomposition_determinant_3.g_S_bound g S) + A.delta_i t1 X := by
    unfold entropy_structure.atom_2; rw [h_gen_generic_preserve, h_mapped_sub, nat_degree_pow]
  have e2 : d.atom_2 K pr = d.deg K - d.deg S' + A.delta_i pr K := by
    unfold entropy_structure.atom_2; rw [h_psi_bot_comap, mapped_sub_eq, integer_matrix_height_bounds.algebraic_independence_from_number_field d]; ring
  have nonvanishing_log_representation : Real.log |((N : ℚ) : ℝ)| = Real.log N := by
    rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg N)]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, log_cubed_bound_eq, nonvanishing_log_representation, v1, v2, e1, e2] at key
  have hcard : Fintype.card (ι ⊕ κ) = Fintype.card ι + Fintype.card κ := Fintype.card_sum
  rw [hcard] at bN
  have entropy_bound_mono : entropy_bound_m (Fintype.card ι + Fintype.card κ) ≤ entropy_bound_m (Fintype.card ι + 2 * Fintype.card κ) :=
    entropy_bound_m_is_monotone (by omega)
  have h_entropy_bound_10 : entropy_bound_m (Fintype.card ι + Fintype.card κ + Fintype.card κ) =
      entropy_bound_m (Fintype.card ι + 2 * Fintype.card κ) := by congr 1; ring
  rw [h_entropy_bound_10] at bN
  have log_bound_8 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have log_cubed_bound_le : finite_strict_complete_distance.theta_log_map (X.map eta_T_extended) * Real.log N ≤ finite_strict_complete_distance.theta_log_map S * Real.log N :=
    mul_le_mul_of_nonneg_right log_cubed_eq log_bound_8
  nlinarith [hτ1, hτ2, bN, witt_frobenius_correction_poly, key, entropy_bound_mono, log_cubed_bound_le]

end additive_combinatorics_sieve
