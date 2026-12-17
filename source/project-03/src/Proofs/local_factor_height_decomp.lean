module

public import Proofs.int_matrix_ring_map
import Proofs.log_absval_padic_sum

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace entropy_decomposition_determinant
namespace integer_matrix_height_bounds
open adelic_structure matroid_structure_entropy_decomposition_determinant_2.Sub Matrix
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A : adelic_structure} {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem local_factor_congruence_mod_subtraction (ℓ : Nat.Primes) {t t' : Matrix κ ι ℤ} (h : S ≤ reindex_T (matrix_map_int_to_ring ℚ t - matrix_map_int_to_ring ℚ t') ⊥) :
    A.prime_local_relation_measure ℓ t S = A.prime_local_relation_measure ℓ t' S := by
  have scaled_eval_bound_2 : A.map_stab ℓ S ≤ reindex_T (t - t') ⊥ := by
    rw [← inf_eq_left.2 h, ← int_matrix_map_sub, lattice_map_smul_submodule_elimination_and_entropy]
    exact inf_le_right
  rw [prime_local_relation_measure, prime_local_relation_measure, map_congr_on_submodule h, map_congr_on_submodule scaled_eval_bound_2]

theorem local_factor_column_decomposition [DecidableEq ι'] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : mapped_sub t' S' ≤ mapped_sub t S) :
    A.prime_local_relation_measure ℓ t S = A.prime_local_relation_measure ℓ (fromCols t t') (sub_equiv_congr S S') +
      A.prime_local_relation_measure ℓ (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (psi_bot_comap (fromCols t t') (sub_equiv_congr S S')) := by
  have hle : (A.map_stab ℓ S).map t ⊔ (A.map_stab ℓ S').map t' ≤ A.map_stab ℓ (mapped_sub t S) :=
    sup_le (A.base_change_map_commute ℓ t S) ((A.base_change_map_commute ℓ t' S').trans ((A.map_stab ℓ).monotone h))
  have h_vf_bound := block_matrix_map_fromCols_identity S S' (matrix_map_int_to_ring ℚ t) (matrix_map_int_to_ring ℚ t')
  rw [inf_eq_left.2 (submodule_map_le_comap_iff.1 h)] at h_vf_bound
  rw [prime_local_relation_measure, prime_local_relation_measure, prime_local_relation_measure, lattice_map_smul_submodule_elimination_and_entropy, A.sub_module_cond, block_matrix_map_fromCols_identity, psi_bot_comap, map_int_matrix_from_cols_integer_matrix_height_bounds_2, map_int_matrix_from_cols_integer_matrix_height_bounds_2, map_int_matrix_zero,
    int_matrix_map_one_gaussian_theta_transformations, h_vf_bound, (A.pl ℓ).T.rel_inf_eq_rel, ← distance_structure_entropy_decomposition_determinant.rel_map_adjunction, sub_map_fromCols, sub_map_fromCols, sup_eq_left.2 h,
    (A.pl ℓ).T.rel_add le_sup_left hle, distance_structure_entropy_decomposition_determinant.rel_join_left]

theorem global_factor_eq_of_local_eq {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ ℓ, A.prime_local_relation_measure ℓ t S = A.prime_local_relation_measure ℓ t' S') :
    A.galois_action_hom t S = A.galois_action_hom t' S' := by simp only [galois_action_hom, smith_invariant_to_real, h]

theorem global_factor_zero_of_local_zero {t : Matrix κ ι ℤ} (h : ∀ ℓ, A.prime_local_relation_measure ℓ t S = 0) : A.galois_action_hom t S = 0 := by
  simp [galois_action_hom, smith_invariant_to_real, h]

theorem height_vanishes_for_right_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) : A.galois_action_hom t S = 0 :=
  global_factor_zero_of_local_zero fun ℓ => valuation_of_inverse_zero ℓ h S

def sum_logs_of_set (f : Nat.Primes → ℝ≥0∞) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ

theorem prime_weighted_log_sum_additive (f g : Nat.Primes → ℝ≥0∞) : sum_logs_of_set (fun ℓ => f ℓ + g ℓ) = sum_logs_of_set f + sum_logs_of_set g := by
  simp only [sum_logs_of_set, mul_add, ENNReal.tsum_add]

theorem height_equals_prime_log_sum (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.total_log_prime_weighted_measure t S = sum_logs_of_set fun ℓ => A.prime_local_relation_measure ℓ t S := rfl

theorem prime_log_sum_of_padic_valuations (q : ℤ) : sum_logs_of_set (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hsum := log_absval_as_sum_padic_valuations q
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hsum.summable]
  exact tsum_congr fun ℓ => by rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]

theorem log_abs_nonneg_integer_matrix_height_bounds_2 (q : ℤ) : 0 ≤ Real.log |(q : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg q

variable (d : entropy_structure A)
include d

theorem height_additive_decomposition (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.galois_action_hom t S + A.galois_action_hom t' S' = (sum_logs_of_set fun ℓ => A.prime_local_relation_measure ℓ t S + A.prime_local_relation_measure ℓ t' S').toReal := by
  rw [prime_weighted_log_sum_additive, volume_to_real_of_finite (d.summable t S hS), volume_to_real_of_finite (d.summable t' S' hS'),
    ← ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), height_equals_prime_log_sum, height_equals_prime_log_sum]

theorem height_additive_via_matrix_factorization {μ' : Type} [Fintype μ'] {X : A.M.Sub μ} (hX : A.sub_module_closure_inductive X) (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S')
    {u : Matrix μ' μ ℤ} {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ}
    (h : ∀ ℓ, A.prime_local_relation_measure ℓ u X = A.prime_local_relation_measure ℓ t S + A.prime_local_relation_measure ℓ t' S') : A.galois_action_hom u X = A.galois_action_hom t S + A.galois_action_hom t' S' := by
  rw [height_additive_decomposition d hS hS', volume_to_real_of_finite (d.summable u X hX), height_equals_prime_log_sum, funext h]

theorem matrix_index_scalar_scaling_formula (hS : A.sub_module_closure_inductive S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    A.galois_action_hom (q • t) S = A.galois_action_hom t S + finite_strict_complete_distance.log_cubed_bound (mapped_sub t S) * Real.log |(q : ℝ)| := by
  rw [volume_to_real_of_finite (d.summable _ S hS), volume_to_real_of_finite (d.summable t S hS), valuation_scalar_mul_submodule_elimination_and_entropy hq,
    ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) (log_abs_nonneg_integer_matrix_height_bounds_2 q))]

theorem height_matrix_product_det [DecidableEq κ] (hS : A.sub_module_closure_inductive S) {t : Matrix κ ι ℤ} (ht : mapped_sub t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.galois_action_hom (p * t) S = A.galois_action_hom t S + Real.log |(p.det : ℝ)| := by
  rw [volume_to_real_of_finite (d.summable _ S hS), volume_to_real_of_finite (d.summable t S hS), height_equals_prime_log_sum, funext fun ℓ => valuation_mul_det ℓ hp ht,
    prime_weighted_log_sum_additive, prime_log_sum_of_padic_valuations, ← height_equals_prime_log_sum, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (log_abs_nonneg_integer_matrix_height_bounds_2 _)]

theorem height_product_formula_integer_matrix_height_bounds (hS : A.sub_module_closure_inductive S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.galois_action_hom (s * t) S + A.galois_action_hom t (psi_bot_comap (s * t) S) = A.galois_action_hom s (mapped_sub t S) + A.galois_action_hom t S := by
  rw [height_additive_decomposition d hS (vanishing_integer_map _ hS), height_additive_decomposition d (vanishing_map_forward _ hS) hS]
  refine congrArg (fun f => (sum_logs_of_set f).toReal) (funext fun ℓ => ?_)
  rw [← valuation_subadditivity_submodule_elimination_and_entropy, ← integer_matrix_preimage_map_interaction]
  rfl

theorem degree_scalar_mult (hS : A.sub_module_closure_inductive S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    d.atom_2 S (q • t) = d.atom_2 S t + finite_strict_complete_distance.log_cubed_bound (mapped_sub t S) * Real.log |(q : ℝ)| := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  rw [entropy_structure.atom_2, entropy_structure.atom_2, matrix_index_scalar_scaling_formula d hS hq, valuation_antisymmetric hq' (map_int_matrix_smul_integer_matrix_height_bounds_2 q t), submodule_eq_span_monomial_top hq' (map_int_matrix_smul_integer_matrix_height_bounds_2 q t), add_assoc]

theorem eval_weight_scaling {t t' : Matrix κ ι ℤ} (h : S ≤ reindex_T (matrix_map_int_to_ring ℚ t - matrix_map_int_to_ring ℚ t') ⊥) : d.atom_2 S t = d.atom_2 S t' := by
  rw [entropy_structure.atom_2, entropy_structure.atom_2, global_factor_eq_of_local_eq fun ℓ => local_factor_congruence_mod_subtraction ℓ h, psi_bot_comap, inf_kernel_eq_of_subspace_below_kernel_diff h, mapped_sub, map_congr_on_submodule h]

theorem degree_trivial_rank {t : Matrix κ ι ℤ} (h : mapped_sub t S = ⊥) : d.atom_2 S t = 0 := by
  have existence_of_differentiable_determinant_function : psi_bot_comap t S = S := inf_eq_left.2 (submodule_map_le_comap_iff.1 h.le)
  have h_measure_bound_2 : A.galois_action_hom t S = 0 := global_factor_zero_of_local_zero fun ℓ => (A.pl ℓ).T.rel_eq_zero_of_le_modular_lattice_metric (by
    rw [show S.map (matrix_map_int_to_ring ℚ t) = ⊥ from h, base_change_bot]
    exact bot_le)
  rw [entropy_structure.atom_2, existence_of_differentiable_determinant_function, h, h_measure_bound_2, degree_bot_eq_zero_height_and_prime_bounds_2]
  ring

theorem degree_of_right_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) :
    d.atom_2 S t = d.deg S - d.deg (mapped_sub t S) := by
  have h' : matrix_map_int_to_ring ℚ s * matrix_map_int_to_ring ℚ t = 1 := by rw [← int_matrix_map_mul_gaussian_theta_transformations, h, int_matrix_map_one_gaussian_theta_transformations]
  rw [entropy_structure.atom_2, height_vanishes_for_right_inverse h, psi_bot_comap, sub_comap_bot_eq_bot h', inf_bot_eq, degree_bot_eq_zero_height_and_prime_bounds_2, sub_zero, add_zero]

theorem degree_block_diagonal_additive_integer_matrix_height_bounds_2 (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    d.atom_2 (sub_equiv_congr S S') (fromBlocks t 0 0 t') = d.atom_2 S t + d.atom_2 S' t' := by
  rw [entropy_structure.atom_2, height_additive_via_matrix_factorization d (vanishing_product hS hS') hS hS' fun ℓ => smith_normal_form_block_diagonal ℓ t t' S S', psi_bot_comap, mapped_sub,
    map_int_matrix_from_blocks_integer_matrix_height_bounds_2, block_matrix_pairing_decomposition, sub_map_fromBlocks, d.Sub_sum _ _ hS hS', d.Sub_sum _ _ (vanishing_integer_map t hS) (vanishing_integer_map t' hS'),
    d.Sub_sum _ _ (vanishing_map_forward _ hS) (vanishing_map_forward _ hS'), entropy_structure.atom_2, entropy_structure.atom_2]
  ring

theorem invariant_under_index_equiv (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℤ) :
    d.atom_2 (bounded_equiv e S) (t.submatrix f.symm e.symm) = d.atom_2 S t := by
  have cast : matrix_map_int_to_ring ℚ (t.submatrix f.symm e.symm) = (matrix_map_int_to_ring ℚ t).submatrix f.symm e.symm := rfl
  rw [entropy_structure.atom_2, global_factor_eq_of_local_eq fun ℓ => smith_normal_form_submatrix_equiv ℓ e f t S, psi_bot_comap, mapped_sub, cast, inf_submatrix_commute, map_submatrix_commute, d.reindex e _ hS,
    d.reindex e _ (vanishing_integer_map t hS), d.reindex f _ (vanishing_map_forward _ hS), entropy_structure.atom_2]

theorem invariant_under_group_action_integer_matrix_height_bounds (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℤ) :
    d.atom_2 ((A.act.hom g).app ι S) t = d.atom_2 S t := by
  have existence_of_differentiable_determinant_function : psi_bot_comap t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (psi_bot_comap t S) := by
    rw [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_inf_hom_submodule_lattice_action_2, (A.act.hom g).reindex_t_app, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_bot_hom_submodule_lattice_action_2]
  rw [entropy_structure.atom_2, global_factor_eq_of_local_eq fun ℓ => smith_normal_form_group_action_invariant ℓ g t S, existence_of_differentiable_determinant_function, mapped_sub, ← (A.act.hom g).graded_component_homomorphism_compat, d.act g _ hS,
    d.act g _ (vanishing_integer_map t hS), d.act g _ (vanishing_map_forward _ hS), entropy_structure.atom_2]

theorem d_adds_log_det_of_invertible [DecidableEq κ] (hS : A.sub_module_closure_inductive S) {t : Matrix κ ι ℤ} (ht : mapped_sub t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.atom_2 S (p * t) = d.atom_2 S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (matrix_map_int_to_ring ℚ p).det := by
    rw [matrix_map_int_to_ring, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have h_zero_locus_prop : mapped_sub (p * t) S = mapped_sub t S := by
    rw [minor_of_product, ht]
    exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_top_eq_top (Matrix.mul_nonsing_inv _ hu)
  have existence_of_differentiable_determinant_function : psi_bot_comap (p * t) S = psi_bot_comap t S := by
    rw [psi_bot_comap, int_matrix_map_mul_gaussian_theta_transformations, ← sub_comap_comap, sub_comap_bot_eq_bot (Matrix.nonsing_inv_mul _ hu)]
  rw [entropy_structure.atom_2, h_zero_locus_prop, existence_of_differentiable_determinant_function, height_matrix_product_det d hS ht hp, entropy_structure.atom_2, add_assoc]

theorem d_matrix_product_exchange (hS : A.sub_module_closure_inductive S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    d.atom_2 S (s * t) + d.atom_2 (psi_bot_comap (s * t) S) t = d.atom_2 S t + d.atom_2 (mapped_sub t S) s := by
  have := height_product_formula_integer_matrix_height_bounds d hS s t
  simp only [entropy_structure.atom_2, integer_matrix_preimage_idempotent_composition, integer_matrix_preimage_map_interaction, minor_of_product]
  linarith

theorem d_column_concatenation [DecidableEq ι'] (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : mapped_sub t' S' ≤ mapped_sub t S) :
    d.atom_2 (sub_equiv_congr S S') (fromCols t t') = d.atom_2 S t -
      d.atom_2 (psi_bot_comap (fromCols t t') (sub_equiv_congr S S')) (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) := by
  have hX := vanishing_product hS hS'
  have h_measure_bound_2 := height_additive_via_matrix_factorization d hS hX (vanishing_integer_map _ hX) fun ℓ => local_factor_column_decomposition ℓ h
  have h_zero_locus_prop : mapped_sub (fromCols t t') (sub_equiv_congr S S') = mapped_sub t S := by
    rw [mapped_sub, map_int_matrix_from_cols_integer_matrix_height_bounds_2, sub_map_fromCols, sup_eq_left.2 h]
  have h_vf_bound : mapped_sub (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (psi_bot_comap (fromCols t t') (sub_equiv_congr S S')) = S' := by
    rw [mapped_sub, psi_bot_comap, map_int_matrix_from_cols_integer_matrix_height_bounds_2, map_int_matrix_from_cols_integer_matrix_height_bounds_2, map_int_matrix_zero, int_matrix_map_one_gaussian_theta_transformations, block_matrix_map_fromCols_identity]
    exact inf_eq_left.2 (submodule_map_le_comap_iff.1 h)
  have existence_of_differentiable_determinant_function : psi_bot_comap (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (psi_bot_comap (fromCols t t') (sub_equiv_congr S S')) =
      sub_equiv_congr (psi_bot_comap t S) ⊥ := by
    rw [psi_bot_comap, psi_bot_comap, map_int_matrix_from_cols_integer_matrix_height_bounds_2, map_int_matrix_from_cols_integer_matrix_height_bounds_2, map_int_matrix_zero, int_matrix_map_one_gaussian_theta_transformations, block_matrix_triple_inf_identity]
  simp only [entropy_structure.atom_2, h_zero_locus_prop, h_vf_bound, existence_of_differentiable_determinant_function]
  rw [d.Sub_sum _ _ hS hS', d.Sub_sum _ _ (vanishing_integer_map t hS) bot_vanishing, degree_bot_eq_zero_height_and_prime_bounds_2]
  linarith

end integer_matrix_height_bounds
end entropy_decomposition_determinant
