module
public import Proofs.int_to_rat_matrix_map_2
import Proofs.padic_val_log_sum

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace entropy_decomposition_determinant
namespace integer_matrix_height_bounds
open matroid_structure_entropy_decomposition_determinant_3 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A : matroid_structure_entropy_decomposition_determinant_3} {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem local_factor_invariant_mod_submodule (ℓ : Nat.Primes) {t t' : Matrix κ ι ℤ} (h : S ≤ preimage_2 (matrix_map_int_to_ring ℚ t - matrix_map_int_to_ring ℚ t') ⊥) :
    A.local_relation_at_prime ℓ t S = A.local_relation_at_prime ℓ t' S := by
  have e := A.eq_inf_x ℓ (t - t') S
  rw [show equiv_extension_pointwise_iff (t - t') S = S from inf_eq_left.2 (by rwa [int_matrix_map_sub])] at e
  simp only [matroid_structure_entropy_decomposition_determinant_3.local_relation_at_prime]
  rw [map_congr_on_fg h, map_congr_on_fg (inf_eq_left.1 e.symm)]

private theorem rank_from_cols_preserved {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ} (h : g_S_bound t' S' ≤ g_S_bound t S) :
    g_S_bound (fromCols t t') (finsum_is_O_of_each_is_O S S') = g_S_bound t S := by
  simp only [matroid_structure_entropy_decomposition_determinant_3.g_S_bound, map_from_cols, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup]
  exact sup_eq_left.2 h

private theorem complement_rank_is_S_prime [DecidableEq ι'] {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ} (h : g_S_bound t' S' ≤ g_S_bound t S) :
    g_S_bound (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (equiv_extension_pointwise_iff (fromCols t t') (finsum_is_O_of_each_is_O S S')) = S' := by
  simp only [matroid_structure_entropy_decomposition_determinant_3.g_S_bound, matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff, map_from_cols, map_int_matrix_zero, int_matrix_map_one_gaussian_theta_transformations, prod_map_fromCols_eq_inf_map]
  exact inf_eq_left.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff.1 h)

theorem local_factor_additive_decomposition [DecidableEq ι'] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : g_S_bound t' S' ≤ g_S_bound t S) :
    A.local_relation_at_prime ℓ t S = A.local_relation_at_prime ℓ (fromCols t t') (finsum_is_O_of_each_is_O S S') +
      A.local_relation_at_prime ℓ (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (equiv_extension_pointwise_iff (fromCols t t') (finsum_is_O_of_each_is_O S S')) := by
  simp only [matroid_structure_entropy_decomposition_determinant_3.local_relation_at_prime, rank_from_cols_preserved h, complement_rank_is_S_prime h]
  rw [A.eq_inf_x, A.sub_module_cond, prod_map_fromCols_eq_inf_map, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, (A.pl ℓ).T.rel_inf_eq_rel]
  have hle : matroid_structure_entropy_decomposition_determinant_4.Sub.map t (A.conjugate_tau ℓ S) ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.map t' (A.conjugate_tau ℓ S') ≤ A.conjugate_tau ℓ (g_S_bound t S) :=
    sup_le (A.op_commutes_with ℓ t S) ((A.op_commutes_with ℓ t' S').trans ((A.conjugate_tau ℓ).monotone h))
  rw [(A.pl ℓ).T.rel_add le_sup_left hle, sup_comm, (A.pl ℓ).T.rel_map]

theorem global_factor_determined_by_locals {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ ℓ, A.local_relation_at_prime ℓ t S = A.local_relation_at_prime ℓ t' S') :
    A.delta_i t S = A.delta_i t' S' := by simp only [matroid_structure_entropy_decomposition_determinant_3.delta_i, eq_measure_toReal, h]

theorem global_factor_zero_if_locals_zero {t : Matrix κ ι ℤ} (h : ∀ ℓ, A.local_relation_at_prime ℓ t S = 0) : A.delta_i t S = 0 := by
  simp [matroid_structure_entropy_decomposition_determinant_3.delta_i, eq_measure_toReal, h]

theorem height_vanishes_for_right_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) : A.delta_i t S = 0 :=
  global_factor_zero_if_locals_zero fun ℓ => measure_right_inverse_eq_zero ℓ h S

def prime_weighted_log_sum (f : Nat.Primes → ℝ≥0∞) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ

theorem prime_weighted_log_sum_additive (f g : Nat.Primes → ℝ≥0∞) : prime_weighted_log_sum (fun ℓ => f ℓ + g ℓ) = prime_weighted_log_sum f + prime_weighted_log_sum g := by
  simp only [prime_weighted_log_sum, mul_add, ENNReal.tsum_add]

theorem height_equals_prime_log_sum (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.global_relation_ennreal t S = prime_weighted_log_sum fun ℓ => A.local_relation_at_prime ℓ t S := rfl

theorem sum_padic_valuations_equals_log_abs (q : ℤ) : prime_weighted_log_sum (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hs := has_sum_log_padic_val_int q
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    hs.summable]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]

theorem log_abs_nonneg_integer_matrix_height_bounds_3 (q : ℤ) : 0 ≤ Real.log |(q : ℝ)| :=
  Real.log_abs (q : ℝ) ▸ Real.log_intCast_nonneg q

variable (d : entropy_structure A)
include d

theorem diagonal_torus_mul (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.delta_i t S + A.delta_i t' S' = (prime_weighted_log_sum fun ℓ => A.local_relation_at_prime ℓ t S + A.local_relation_at_prime ℓ t' S').toReal := by
  have e : (prime_weighted_log_sum fun ℓ => A.local_relation_at_prime ℓ t S + A.local_relation_at_prime ℓ t' S') = A.global_relation_ennreal t S + A.global_relation_ennreal t' S' :=
    prime_weighted_log_sum_additive _ _
  rw [e, ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), eq_toReal (d.summable t S hS),
    eq_toReal (d.summable t' S' hS')]

theorem global_factor_additive_via_locals {μ' : Type} [Fintype μ'] {X : A.M.Sub μ} (hX : A.sub_module_closure_inductive X) (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S')
    {u : Matrix μ' μ ℤ} {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ}
    (h : ∀ ℓ, A.local_relation_at_prime ℓ u X = A.local_relation_at_prime ℓ t S + A.local_relation_at_prime ℓ t' S') : A.delta_i u X = A.delta_i t S + A.delta_i t' S' := by
  rw [diagonal_torus_mul d hS hS', eq_toReal (d.summable u X hX), height_equals_prime_log_sum]
  simp only [h]

theorem height_scalar_mul_add_log (hS : A.sub_module_closure_inductive S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    A.delta_i (q • t) S = A.delta_i t S + finite_strict_complete_distance.theta_log_map (g_S_bound t S) * Real.log |(q : ℝ)| := by
  have hlg : 0 ≤ finite_strict_complete_distance.theta_log_map (g_S_bound t S) * Real.log |(q : ℝ)| := mul_nonneg ENNReal.toReal_nonneg (log_abs_nonneg_integer_matrix_height_bounds_3 q)
  rw [eq_toReal (d.summable (q • t) S hS), smul_eq_add_log hq, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hlg, eq_toReal (d.summable t S hS)]

theorem height_matrix_mul_add_log_det [DecidableEq κ] (hS : A.sub_module_closure_inductive S) {t : Matrix κ ι ℤ} (ht : g_S_bound t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.delta_i (p * t) S = A.delta_i t S + Real.log |(p.det : ℝ)| := by
  have e : (prime_weighted_log_sum fun ℓ => A.local_relation_at_prime ℓ (p * t) S) = A.global_relation_ennreal t S + ENNReal.ofReal (Real.log |(p.det : ℝ)|) := by
    rw [height_equals_prime_log_sum, ← sum_padic_valuations_equals_log_abs, ← prime_weighted_log_sum_additive]
    exact congrArg prime_weighted_log_sum (funext fun ℓ => measure_mul_add_det_padic_val ℓ hp ht)
  rw [eq_toReal (d.summable (p * t) S hS), height_equals_prime_log_sum, e, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (log_abs_nonneg_integer_matrix_height_bounds_3 _), eq_toReal (d.summable t S hS)]

theorem kronecker_product_multiplicative (hS : A.sub_module_closure_inductive S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.delta_i (s * t) S + A.delta_i t (equiv_extension_pointwise_iff (s * t) S) = A.delta_i s (g_S_bound t S) + A.delta_i t S := by
  have loc : ∀ ℓ, A.local_relation_at_prime ℓ (s * t) S + A.local_relation_at_prime ℓ t (equiv_extension_pointwise_iff (s * t) S) =
      A.local_relation_at_prime ℓ s (g_S_bound t S) + A.local_relation_at_prime ℓ t S := fun ℓ => by
    rw [← measure_mul_eq_add ℓ s t S, ← action_t_mul_eq_action]
    rfl
  rw [diagonal_torus_mul d hS (good_closed_under_integer_matrix _ hS), diagonal_torus_mul d (good_closed_under_matrix_map _ hS) hS]
  simp only [loc]

theorem degree_scalar_mul_add_log (hS : A.sub_module_closure_inductive S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    d.atom_2 S (q • t) = d.atom_2 S t + finite_strict_complete_distance.theta_log_map (g_S_bound t S) * Real.log |(q : ℝ)| := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  unfold entropy_structure.atom_2
  rw [val_eq_under_mutual_morphism hq' (map_int_matrix_smul_integer_matrix_height_bounds_3 q t) S, target_equals_span_mu_top hq' (map_int_matrix_smul_integer_matrix_height_bounds_3 q t) S, height_scalar_mul_add_log d hS hq t]
  ring

theorem strong_word_scaling_relation {t t' : Matrix κ ι ℤ} (h : S ≤ preimage_2 (matrix_map_int_to_ring ℚ t - matrix_map_int_to_ring ℚ t') ⊥) : d.atom_2 S t = d.atom_2 S t' := by
  unfold entropy_structure.atom_2
  rw [show equiv_extension_pointwise_iff t S = equiv_extension_pointwise_iff t' S from inf_span_eq_of_le_span_diff_bot h, show g_S_bound t S = g_S_bound t' S from map_congr_on_fg h,
    global_factor_determined_by_locals fun ℓ => local_factor_invariant_mod_submodule ℓ h]

theorem degree_trivial_column_space {t : Matrix κ ι ℤ} (h : g_S_bound t S = ⊥) : d.atom_2 S t = 0 := by
  have hk : equiv_extension_pointwise_iff t S = S := inf_eq_left.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff.1 h.le)
  have ht : A.delta_i t S = 0 := global_factor_zero_if_locals_zero fun ℓ =>
    (A.pl ℓ).T.rel_zero_of_le (((congrArg (A.conjugate_tau ℓ) h).trans (lattice_map_bot_is_bot ℓ)).le.trans bot_le)
  unfold entropy_structure.atom_2
  rw [hk, h, ht, algebraic_independence_from_number_field d]
  ring

theorem degree_right_inverse_formula [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) :
    d.atom_2 S t = d.deg S - d.deg (g_S_bound t S) := by
  have hk : equiv_extension_pointwise_iff t S = ⊥ := by
    simp only [matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_bot_preimage_eq_bot (s := matrix_map_int_to_ring ℚ s) (by rw [← int_matrix_map_mul_gaussian_theta_transformations, h, int_matrix_map_one_gaussian_theta_transformations]), inf_bot_eq]
  unfold entropy_structure.atom_2
  rw [hk, algebraic_independence_from_number_field d, height_vanishes_for_right_inverse h]
  ring

theorem degree_block_diagonal_additive_integer_matrix_height_bounds_3 (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    d.atom_2 (finsum_is_O_of_each_is_O S S') (fromBlocks t 0 0 t') = d.atom_2 S t + d.atom_2 S' t' := by
  unfold entropy_structure.atom_2
  simp only [matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff, matroid_structure_entropy_decomposition_determinant_3.g_S_bound, map_from_blocks, prod_inf_fromBlocks_eq_prod_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromBlocks_eq_prod]
  rw [d.sum_submodule _ _ hS hS', d.sum_submodule _ _ (good_closed_under_integer_matrix _ hS) (good_closed_under_integer_matrix _ hS'),
    d.sum_submodule _ _ (good_closed_under_matrix_map _ hS) (good_closed_under_matrix_map _ hS'),
    global_factor_additive_via_locals d (good_closed_under_sum_type hS hS') hS hS' fun ℓ => measure_block_diag_add ℓ t t' S S']
  ring

theorem degree_submatrix_reindexing_invariance (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℤ) :
    d.atom_2 (perm_2 e S) (t.submatrix f.symm e.symm) = d.atom_2 S t := by
  unfold entropy_structure.atom_2
  rw [show equiv_extension_pointwise_iff (t.submatrix f.symm e.symm) (perm_2 e S) = perm_2 e (equiv_extension_pointwise_iff t S) from equiv_inf_submatrix_distributes e f (matrix_map_int_to_ring ℚ t) S,
    show g_S_bound (t.submatrix f.symm e.symm) (perm_2 e S) = perm_2 f (g_S_bound t S) from equiv_map_submatrix_commute e f (matrix_map_int_to_ring ℚ t) S,
    d.reindex e S hS, d.reindex e _ (good_closed_under_integer_matrix t hS), d.reindex f _ (good_closed_under_matrix_map _ hS),
    global_factor_determined_by_locals fun ℓ => measure_submatrix_equiv_invariant ℓ e f t S]

theorem degree_group_action_invariance (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℤ) :
    d.atom_2 ((A.act.hom g).app ι S) t = d.atom_2 S t := by
  have hk : equiv_extension_pointwise_iff t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (equiv_extension_pointwise_iff t S) := by
    simp only [matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_inf_hom_submodule_lattice_action_3, matroid_structure_entropy_decomposition_determinant_4.Hom.reindex_t_app, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_bot_hom_submodule_lattice_action_3]
  have hi : g_S_bound t ((A.act.hom g).app ι S) = (A.act.hom g).app κ (g_S_bound t S) :=
    ((A.act.hom g).eval_map_commutes_group_action_estimates _ S).symm
  unfold entropy_structure.atom_2
  rw [hk, hi, d.act g S hS, d.act g _ (good_closed_under_integer_matrix t hS), d.act g _ (good_closed_under_matrix_map _ hS),
    global_factor_determined_by_locals fun ℓ => measure_group_action_invariant ℓ g t S]

theorem degree_matrix_mul_add_log_det [DecidableEq κ] (hS : A.sub_module_closure_inductive S) {t : Matrix κ ι ℤ} (ht : g_S_bound t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.atom_2 S (p * t) = d.atom_2 S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (matrix_map_int_to_ring ℚ p).det := by
    rw [show (matrix_map_int_to_ring ℚ p).det = (p.det : ℚ) from ((Int.castRingHom ℚ).map_det p).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hp)
  have hk : equiv_extension_pointwise_iff (p * t) S = equiv_extension_pointwise_iff t S := by
    simp only [matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff, int_matrix_map_mul_gaussian_theta_transformations, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_bot_preimage_eq_bot (Matrix.nonsing_inv_mul _ hu)]
  have hi : g_S_bound (p * t) S = g_S_bound t S := by
    rw [action_image_mul, ht]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_top_map_eq_top (Matrix.mul_nonsing_inv _ hu)
  unfold entropy_structure.atom_2
  rw [hk, hi, height_matrix_mul_add_log_det d hS ht hp]
  ring

theorem degree_product_identity (hS : A.sub_module_closure_inductive S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    d.atom_2 S (s * t) + d.atom_2 (equiv_extension_pointwise_iff (s * t) S) t = d.atom_2 S t + d.atom_2 (g_S_bound t S) s := by
  unfold entropy_structure.atom_2
  rw [idempotent_composition, action_t_mul_eq_action, action_image_mul]
  linarith [kronecker_product_multiplicative d hS s t]

theorem degree_column_concatenation_formula [DecidableEq ι'] (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : g_S_bound t' S' ≤ g_S_bound t S) :
    d.atom_2 (finsum_is_O_of_each_is_O S S') (fromCols t t') = d.atom_2 S t -
      d.atom_2 (equiv_extension_pointwise_iff (fromCols t t') (finsum_is_O_of_each_is_O S S')) (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) := by
  have degree_le_x : equiv_extension_pointwise_iff (fromCols (0 : Matrix ι' ι ℤ) 1) (equiv_extension_pointwise_iff (fromCols t t') (finsum_is_O_of_each_is_O S S')) = finsum_is_O_of_each_is_O (equiv_extension_pointwise_iff t S) ⊥ := by
    simp only [matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff, map_from_cols, map_int_matrix_zero, int_matrix_map_one_gaussian_theta_transformations, prod_inf_fromCols_eq_prod_inf_map]
  have e := global_factor_additive_via_locals d hS (good_closed_under_sum_type hS hS') (good_closed_under_integer_matrix _ (good_closed_under_sum_type hS hS')) fun ℓ => local_factor_additive_decomposition ℓ h
  unfold entropy_structure.atom_2
  rw [degree_le_x, rank_from_cols_preserved h, complement_rank_is_S_prime h, d.sum_submodule _ _ hS hS', d.sum_submodule _ _ (good_closed_under_integer_matrix t hS) (bottom_submodule_is_good), algebraic_independence_from_number_field d]
  linarith

end integer_matrix_height_bounds
end entropy_decomposition_determinant
